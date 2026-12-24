// A runtime for hand-lowered Wave tasks, small enough to try the design and no more: one thread, one queue, one
// libratev driver. PLAN.md says what it is meant to show and what the real one needs besides.
//
// A function that waits is `step f(task *, frame *)`. It is called again until it is not PAUSED, and all that it needs
// across a pause lies in its frame, which never moves. GONE means that the task was cancelled and that the function has
// already run its `defer`s and freed what it owned, so its caller does the same and hands GONE on.
#include "ratev.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// A bug to put in, so that the sanitizers can show that they would see it.
#ifndef PLANT
#define PLANT 0
#endif

typedef enum { PAUSED, DONE, GONE } step;
typedef struct task task;
typedef struct pausing pausing;
typedef struct exec exec;

#define CHECK(c) ((c) ? (void)0 : (fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c), abort()))

// What must be back at zero when a program ends, and what the tests want to have seen.
static _Atomic long live_blocks, live_fds, in_flight_cancelled, landed_anyway;

static void *get(size_t n) {
  void *p = calloc(1, n ? n : 1);
  CHECK(p);
  live_blocks++;
  return p;
}
static void put(void *p) {
  if (p) live_blocks--;
  free(p);
}

// ---- scopes: a nursery, or a shield around cleanup

typedef struct scope {
  struct scope *up, *inner, *next, **link; // the scope around it, and those directly inside it
  task *owner, *children;
  bool shield, cancelled;
} scope;

struct task {
  exec *x;
  step (*run)(task *, void *);
  scope *scope;               // the innermost scope it stands in
  struct nursery *in;
  task *sibling, **link;
  task *after;                // in the run queue
  bool queued;
  _Alignas(16) char frame[]; // of `run`
};

// What a task waits for. It lies in the frame of the call that waits.
typedef enum { NEW, FLYING, CALLED_BACK, LANDED } flight;
struct pausing {
  task *who;
  flight state;
  uint64_t user;
  int32_t result;
  uint8_t *into; // where the driver's bytes go
  size_t room;
  uint64_t due;  // of a timer
  int at;        // in the heap, from 1
  struct nursery *ends; // set on the deadline of a nursery
};

struct exec {
  int64_t driver;
  task *head, **tail;
  pausing **slots;
  uint32_t *gens, *free_slots, nslots, nfree;
  pausing **heap;
  int ntimers, room;
  long flying, resumes;
  // Blocking calls that helper threads have finished.
  pthread_mutex_t lock;
  struct job *finished;
  int helping;
};

static bool cancelled(const task *t) {
  for (scope *s = t->scope; s && !s->shield; s = s->up)
    if (s->cancelled) return true;
  return false;
}

static void ready(task *t) {
  if (t->queued) return;
  t->queued = true;
  t->after = NULL;
  *t->x->tail = t;
  t->x->tail = &t->after;
}

static void enter(task *t, scope *s, bool shield) {
  *s = (scope){.up = t->scope, .owner = t, .shield = shield};
  if (s->up) {
    s->next = s->up->inner;
    if (s->next) s->next->link = &s->next;
    s->up->inner = s;
    s->link = &s->up->inner;
  }
  t->scope = s;
}
static void leave(task *t, scope *s) {
  if (s->link) {
    *s->link = s->next;
    if (s->next) s->next->link = s->link;
  }
  t->scope = s->up;
}

// Everything under `s` is asked to end, except what is shielded. Whoever is paused wakes and sees it.
static void wake_under(scope *s) {
  if (s->shield) return;
  ready(s->owner);
  for (task *c = s->children; c; c = c->sibling) ready(c);
  for (scope *i = s->inner; i; i = i->next) wake_under(i);
}
static void cancel(scope *s) {
  if (s->cancelled) return;
  s->cancelled = true;
  wake_under(s);
}

// ---- timers

// The simulated runtime: a clock that jumps to the next timer when nothing else can happen, no driver, and a seed that
// picks which of the ready tasks goes on. 0 keeps them in order.
static bool simulated;
static uint64_t virtual_ns;
static uint32_t schedule;

static uint64_t now(void) { return simulated ? virtual_ns : ratev_clock_ns(); }

static void place(exec *x, int i, pausing *w) { x->heap[i] = w, w->at = i; }
static void settle(exec *x, int i, pausing *w) {
  for (; i > 1 && w->due < x->heap[i / 2]->due; i /= 2) place(x, i, x->heap[i / 2]);
  for (int c; (c = 2 * i) <= x->ntimers; i = c) {
    if (c < x->ntimers && x->heap[c + 1]->due < x->heap[c]->due) c++;
    if (x->heap[c]->due >= w->due) break;
    place(x, i, x->heap[c]);
  }
  place(x, i, w);
}
static void set_timer(exec *x, pausing *w, uint64_t due) {
  if (x->ntimers + 2 > x->room) x->heap = realloc(x->heap, (size_t)(x->room = x->room * 2 + 16) * sizeof *x->heap);
  w->due = due;
  settle(x, ++x->ntimers, w);
}
static void unset_timer(exec *x, pausing *w) {
  if (!w->at) return;
  pausing *last = x->heap[x->ntimers--];
  if (last != w) settle(x, w->at, last);
  w->at = 0;
}

static step sleep_until(task *t, pausing *w, uint64_t due) {
  if (w->state == NEW) {
    if (cancelled(t)) return GONE;
    w->who = t, w->state = FLYING;
    set_timer(t->x, w, due);
    return PAUSED;
  }
  if (w->state == LANDED) return DONE;
  if (!cancelled(t)) return PAUSED;
  unset_timer(t->x, w);
  return GONE;
}

// ---- one operation of the driver

static uint32_t new_slot(exec *x) {
  if (!x->nfree) {
    uint32_t n = x->nslots ? x->nslots * 2 : 64;
    x->slots = realloc(x->slots, n * sizeof *x->slots);
    x->gens = realloc(x->gens, n * sizeof *x->gens);
    x->free_slots = realloc(x->free_slots, n * sizeof *x->free_slots);
    // libratev keeps user 0 for itself.
    for (uint32_t i = n; i-- > (x->nslots ? x->nslots : 1);) x->gens[i] = 0, x->free_slots[x->nfree++] = i;
    x->nslots = n;
  }
  return x->free_slots[--x->nfree];
}

static void push(exec *x, const struct ratev_op *op, const void *data, size_t len) {
  int r;
  // A full queue: submit it, and leave what completes for the loop.
  while ((r = ratev_driver_push(x->driver, op, data, len)) == -RATEV_EBUSY) ratev_driver_wait(x->driver, 0);
  CHECK(r == 0);
}

// The rule of the spec, "either commits or is cancelled, never both": a task that is cancelled asks for its operation
// back, and waits to hear what became of it. One that had happened all the same is delivered, and the task ends at its
// next `await`.
static step operate(task *t, pausing *w, struct ratev_op op, const void *data, size_t len) {
  exec *x = t->x;
  switch (w->state) {
  case NEW:
    if (cancelled(t)) return GONE;
    uint32_t i = new_slot(x);
    x->slots[i] = w;
    w->who = t, w->state = FLYING, w->user = op.user = (uint64_t)x->gens[i] << 32 | i;
    push(x, &op, data, len);
    x->flying++;
    return PAUSED;
  case FLYING:
    if (!cancelled(t)) return PAUSED;
    w->state = CALLED_BACK;
    push(x, &(struct ratev_op){.opcode = RATEV_CANCEL, .addr = w->user}, NULL, 0);
#if PLANT == 1 // does not wait for the answer
    return GONE;
#endif
    return PAUSED;
  case CALLED_BACK:
    return PAUSED;
  case LANDED:
#if PLANT == 3 // drops what happened all the same
    return cancelled(t) ? GONE : DONE;
#endif
    return w->result == -RATEV_ECANCELED && cancelled(t) ? GONE : DONE;
  }
  abort();
}

static void land(exec *x, const struct ratev_done *d) {
  uint32_t i = (uint32_t)d->user;
  if (!i) return; // the answer to a CANCEL
  pausing *w = x->slots[i];
  int took = ratev_driver_take(x->driver, d->user, w->into, w->room);
  CHECK(took >= 0 || took == -RATEV_ENOENT);
  if (w->state == CALLED_BACK) d->result == -RATEV_ECANCELED ? in_flight_cancelled++ : landed_anyway++;
  w->result = d->result, w->state = LANDED;
  x->gens[i] = (x->gens[i] + 1) & 0x7fffffff;
  x->free_slots[x->nfree++] = i;
  x->flying--;
  ready(w->who);
}

// ---- a call that blocks, on a thread of its own

typedef struct job { exec *x; pausing *w; void (*call)(void *); void *arg; struct job *next; } job;
static void *help(void *p) {
  job *j = p;
  exec *x = j->x;
  j->call(j->arg);
  pthread_mutex_lock(&x->lock);
  j->next = x->finished, x->finished = j;
  // Inside the lock: once the loop has seen the last job, it may close the driver.
  ratev_driver_notify(x->driver);
  pthread_mutex_unlock(&x->lock);
  return NULL;
}
// It cannot be called back, so a cancelled task waits for it, and what it lent to the call stays where it is.
static step on_helper(task *t, pausing *w, void (*call)(void *), void *arg) {
  if (w->state == LANDED) return DONE;
#if PLANT == 2 // leaves while the call still runs
  if (w->state != NEW && cancelled(t)) return GONE;
#endif
  if (w->state != NEW) return PAUSED;
  if (cancelled(t)) return GONE;
  w->who = t, w->state = FLYING;
  job *j = get(sizeof *j);
  *j = (job){t->x, w, call, arg, NULL};
  pthread_t thread;
  CHECK(!pthread_create(&thread, NULL, help, j));
  pthread_detach(thread);
  t->x->helping++;
  return PAUSED;
}

// ---- nurseries

enum { NO_ERROR, NET_FAILED, TIMED_OUT, FINISHED };

typedef struct nursery {
  scope s;
  pausing deadline;
  int error; // the first one
  bool open;
} nursery;

static void nursery_open(task *t, nursery *n, uint64_t within) {
  *n = (nursery){.open = true};
  enter(t, &n->s, false);
  if (within) n->deadline.ends = n, set_timer(t->x, &n->deadline, now() + within);
}
static void nursery_fail(nursery *n, int error) {
  if (!n->error) n->error = error;
  cancel(&n->s);
}
// The frame of the new task, to be filled in. It runs after whoever is ready now, cancelled or not.
static void *spawn(task *t, nursery *n, step (*run)(task *, void *), size_t frame) {
  task *c = get(sizeof *c + frame);
  c->x = t->x, c->run = run, c->scope = &n->s, c->in = n;
  c->sibling = n->s.children, c->link = &n->s.children;
  if (c->sibling) c->sibling->link = &c->sibling;
  n->s.children = c;
  ready(c);
  return c->frame;
}
// The end of the block, however it ended. Nothing calls this wait back, because the children lend from this frame.
static step nursery_join(task *t, nursery *n) {
  if (n->s.children) return PAUSED;
  unset_timer(t->x, &n->deadline);
  leave(t, &n->s);
  n->open = false;
  return DONE;
}

// ---- the loop

static void resume(exec *x, task *t) {
  x->resumes++;
  if (t->run(t, t->frame) == PAUSED || !t->in) return;
  // It is finished, or it was cancelled, which only its nursery asks for.
  *t->link = t->sibling;
  if (t->sibling) t->sibling->link = t->link;
  if (!t->in->s.children) ready(t->in->s.owner);
  if (t->queued) {
    // Woken by its own end: take it out of the queue again.
    task **q = &x->head;
    while (*q != t) q = &(*q)->after;
    if (!(*q = t->after)) x->tail = q;
  }
  put(t);
}

static task *pick(exec *x) {
  task **at = &x->head;
  if (schedule) {
    schedule = schedule * 1664525u + 1013904223u;
    int n = 0;
    for (task *t = x->head; t; t = t->after) n++;
    for (int k = (int)((schedule >> 8) % (uint32_t)n); k; k--) at = &(*at)->after;
  }
  task *t = *at;
  if (!(*at = t->after)) x->tail = at;
  t->queued = false;
  return t;
}

#define BATCH 64
static void run(step (*body)(task *, void *), size_t frame, void *into) {
  exec x = {.driver = simulated ? 0 : ratev_driver_open(256)};
  CHECK(x.driver >= 0);
  x.tail = &x.head;
  pthread_mutex_init(&x.lock, NULL);
  task *root = get(sizeof *root + frame);
  root->x = &x, root->run = body;
  if (into) memcpy(root->frame, into, frame);
  ready(root);
  for (bool over = false; !over;) {
    // At most this many before io gets a look, so tasks that keep each other ready cannot shut it out.
    for (int k = 0; k < BATCH && x.head && !over; k++) {
      task *t = pick(&x);
      if (t == root) x.resumes++, over = root->run(root, root->frame) != PAUSED;
      else resume(&x, t);
    }
    if (over) break;
    int64_t wait = x.head ? 0 : -1;
    if (x.ntimers && wait) {
      uint64_t t = now(), due = x.heap[1]->due;
      wait = due > t ? (int64_t)(due - t) : 0;
    }
    if (!x.head && !x.flying && !x.ntimers && !x.helping) CHECK(!"deadlock: nothing can wake a task");
    if (simulated) {
      if (!x.head) virtual_ns = x.heap[1]->due;
      goto timers;
    }
    struct ratev_done done[BATCH];
    int n = ratev_driver_poll(x.driver, done, BATCH, 1, 0, wait);
    CHECK(n >= 0 || n == -RATEV_EINTR);
    for (int k = 0; k < n; k++) land(&x, &done[k]);
    if (x.helping) {
      pthread_mutex_lock(&x.lock);
      job *j = x.finished;
      x.finished = NULL;
      pthread_mutex_unlock(&x.lock);
      for (job *next; j; j = next) next = j->next, j->w->state = LANDED, x.helping--, ready(j->w->who), put(j);
    }
  timers:
    for (uint64_t t = x.ntimers ? now() : 0; x.ntimers && x.heap[1]->due <= t;) {
      pausing *w = x.heap[1];
      unset_timer(&x, w);
      if (w->ends) nursery_fail(w->ends, TIMED_OUT);
      else w->state = LANDED, ready(w->who);
    }
  }
  if (into) memcpy(into, root->frame, frame);
  put(root);
  // Answers to cancels may still be on their way; no data is.
  CHECK(simulated || (ratev_driver_drain(x.driver, 1000) == 0 && ratev_driver_close(x.driver) == 0));
  CHECK(!x.flying && !x.ntimers && !x.helping);
  free(x.slots), free(x.gens), free(x.free_slots), free(x.heap);
  pthread_mutex_destroy(&x.lock);
}

// ---- `net`, over the driver

typedef struct { uint8_t *data; int64_t len; } string;
typedef struct { int fd; } conn;

// It takes the connection, so it has to end it whatever happens: a cancelled task closes it too, and ends afterwards.
typedef struct { pausing w; scope shield; } net_close_f;
static step net_close(task *t, net_close_f *f, conn c) {
  if (f->w.state == NEW) enter(t, &f->shield, true);
  if (operate(t, &f->w, (struct ratev_op){.opcode = RATEV_CLOSE, .fd = c.fd}, NULL, 0) == PAUSED) return PAUSED;
  leave(t, &f->shield);
  live_fds--;
  return DONE;
}

typedef struct { pausing w; string ok; int error; } net_read_f;
static step net_read(task *t, net_read_f *f, conn *c, int64_t max) {
  if (f->w.state == NEW) f->ok.data = get((size_t)max), f->w.into = f->ok.data, f->w.room = (size_t)max;
  step s = operate(t, &f->w, (struct ratev_op){.opcode = RATEV_RECV, .fd = c->fd, .len = (uint64_t)max}, NULL, 0);
  if (s == PAUSED) return s;
  f->error = s == DONE && f->w.result < 0 ? NET_FAILED : 0;
  f->ok.len = f->w.result;
  if (s == GONE || f->error) put(f->ok.data), f->ok.data = NULL;
  return s;
}

typedef struct { pausing w; int64_t sent; int error; } net_write_f;
static step net_write(task *t, net_write_f *f, conn *c, const uint8_t *data, int64_t len) {
  for (;;) {
    step s = operate(t, &f->w, (struct ratev_op){.opcode = RATEV_SEND, .fd = c->fd}, data + f->sent, (size_t)(len - f->sent));
    if (s != DONE) return s;
    if (f->w.result < 0) return f->error = NET_FAILED, DONE;
    if ((f->sent += f->w.result) == len) return DONE;
    f->w = (pausing){0};
  }
}

typedef struct { int at; pausing w; conn ok; int error; } net_accept_f;
static step net_accept(task *t, net_accept_f *f, int listener) {
  for (;; f->at = !f->at, f->w = (pausing){0}) {
    step s = operate(t, &f->w, (struct ratev_op){.opcode = f->at ? RATEV_ACCEPT : RATEV_READABLE, .fd = listener}, NULL, 0);
    if (s != DONE) return s;
    if (f->w.result == -RATEV_EAGAIN || (!f->at && f->w.result > 0)) continue;
    if (f->w.result < 0) return f->error = NET_FAILED, DONE;
    live_fds++;
    return f->ok.fd = f->w.result, DONE;
  }
}

typedef struct { int at; pausing w; conn ok; int error; net_close_f close; } net_connect_f;
static step net_connect(task *t, net_connect_f *f, int port) {
  if (f->at == 0) {
    f->ok.fd = ratev_tcp_socket();
    CHECK(f->ok.fd >= 0);
    live_fds++, f->at = 1;
  }
  if (f->at == 1) {
    struct ratev_addr a = {.family = RATEV_AF_INET, .port = (uint16_t)port, .bytes = {127, 0, 0, 1}};
    step s = operate(t, &f->w, (struct ratev_op){.opcode = RATEV_CONNECT, .fd = f->ok.fd}, &a, sizeof a);
    if (s == PAUSED) return s;
    if (s == DONE && f->w.result == 0) return DONE;
    f->error = s == DONE ? NET_FAILED : 0;
    // A connect that was called back may still go on in the kernel, so the socket has to go.
    f->close = (net_close_f){0}, f->at = s == DONE ? 2 : 3;
  }
  if (net_close(t, &f->close, f->ok) == PAUSED) return PAUSED;
  return f->at == 2 ? DONE : GONE;
}
