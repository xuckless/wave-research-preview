// The runtime of tasks, copied below runtime.h into programs that have any.
//
// Every task belongs to one thread's `wave_tasks`, and one of them runs at a time. The first part is the scheduler: turns,
// scopes, timers, nurseries, signals and channels. It knows nothing of how a task pauses. An operation answers
// PAUSED when the task has to let others go first, and `wave_waited` says later how that ended. The last parts are the two
// ways to pause: state machines, which is what programs get, and a thread for each task, of which only the holder of the
// baton runs, to compare them with.
//
// Like everything in runtime.h, a value of all zero bytes is one that has not begun and owns nothing.
#include <stddef.h>
#include <time.h>
#ifndef WAVE_SHARED
#define WAVE_SHARED ((void)0)
#endif

/// CALLS: another frame of the same task goes on first. GONE: the task was cancelled. The caller runs its `defer`s and
/// hands GONE on.
typedef enum { PAUSED, CALLS, DONE, GONE } step;
typedef struct task task;
typedef struct wave_tasks wave_tasks;
typedef struct wave_wait wave_wait;
typedef struct wave_baton wave_baton;
typedef struct wave_box wave_box;

/// After so many turns the runtime looks at timers and io.
enum { TURNS = 64 };
#define WAVE_CLEANUP_TIME 5000000000

typedef enum { NO_TIMER, SLEEP, WITHIN, CLEANUP } wave_timer_kind;
/// `place` counts from one in the heap; zero is a timer that is not set.
typedef struct { uint64_t due, age; int64_t place; wave_timer_kind kind; } wave_timer;

/// The scopes in which a task stands hang in a chain, and each nursery has the chains of its tasks below it.
typedef struct scope {
  enum { TOP, NURSERY, SHIELD } kind;
  /// `cancelled` is handed down at once to all that is inside, up to the next shield. `shielded` is also true further in.
  bool cancelled, shielded;
  struct scope *up, *inner; // `inner` has the same owner
  task *owner, *first, *last;
} scope;

struct task {
  wave_tasks *x;
  step (*run)(task *, void *);
  void *frame;            // what it captured, or its state machine
  scope *scope, *outer;   // the innermost, and the outermost of its own if it has any
  struct nursery *in;
  task *prev, *next;      // in its nursery, in the order of their spawn, or among free slots
  task *after;            // in the queue
  wave_wait *wait;        // while it waits
  union {
    wave_baton *baton;    // when tasks are threads
    wave_box *box;        // when they are state machines: the innermost frame that lies by itself
  };
  uint64_t id;
  wave_at at;
  bool gone;              // what was just called was cut off, so there is no result, and the caller ends too
} __attribute__((aligned(16)));

typedef struct { wave_wait *first, *last; } wave_queue;
typedef struct wave_channel wave_channel;

/// What a task can wait for, and how a cancelled one gets out of it. A nursery's tasks must end first.
#ifdef WAVE_NET
/// LEAVES_LINE: only a call that no helper thread has begun yet. ASKS: the driver is asked, and its answer is waited for.
typedef enum { IN_SLEEP, IN_SIGNAL, IN_RECV, IN_RESERVE, IN_DRAIN, IN_JOIN, IN_C, IN_FILE, IN_LISTEN, IN_CONNECT, IN_ACCEPT, IN_READ, IN_READ_ALL, IN_WRITE, IN_FINISH } wave_wait_kind;
static const struct { const char *name; enum { LEAVES_HEAP, LEAVES_QUEUE, STAYS, LEAVES_LINE, ASKS } cancel; } wave_waits[] = {
  [IN_C] = {"a call into C", LEAVES_LINE},
  [IN_FILE] = {"a call of `fs`", LEAVES_LINE},
  [IN_LISTEN] = {"`net.listen`", ASKS},
  [IN_CONNECT] = {"`net.connect`", ASKS},
  [IN_ACCEPT] = {"`net.accept`", ASKS},
  [IN_READ] = {"`net.read`", ASKS},
  [IN_READ_ALL] = {"`net.read_all`", ASKS},
  [IN_WRITE] = {"`net.write`", ASKS},
  [IN_FINISH] = {"`net.finish`", ASKS},
#else
typedef enum { IN_SLEEP, IN_SIGNAL, IN_RECV, IN_RESERVE, IN_DRAIN, IN_JOIN } wave_wait_kind;
static const struct { const char *name; enum { LEAVES_HEAP, LEAVES_QUEUE, STAYS } cancel; } wave_waits[] = {
#endif
  [IN_SLEEP] = {"`clock.sleep`", LEAVES_HEAP},
  [IN_SIGNAL] = {"`wait`", LEAVES_QUEUE},
  [IN_RECV] = {"`recv`", LEAVES_QUEUE},
  [IN_RESERVE] = {"`reserve`", LEAVES_QUEUE},
  [IN_DRAIN] = {"`drain`", STAYS},
  [IN_JOIN] = {"a nursery for its tasks", STAYS},
};
/// One operation. It lies in the frame of the call that waits, and starts as zero each time.
struct wave_wait {
  /// REFUSED: nobody is left at the other end of the channel. CALLED_OFF: it never happened, and never will.
#ifdef WAVE_IO
  /// CALLED_BACK: the driver still has it, and will say whether it happened.
  enum { NEW, WAITING, CALLED_BACK, HAPPENED, REFUSED, CALLED_OFF } state;
#else
  enum { NEW, WAITING, HAPPENED, REFUSED, CALLED_OFF } state;
#endif
  wave_wait_kind kind;
  wave_at at;
  task *who;
  wave_timer timer;
  wave_queue *queue;
  wave_wait *prev, *next;
  wave_channel *channel;
  void *into;               // where `recv` puts the item
};

typedef struct wave_segment { struct wave_segment *next; size_t bytes; _Alignas(16) char slots[]; } wave_segment;
typedef struct nursery {
  scope s;                  // comes first, so a scope of this kind is one
  enum { OPEN, FAILED, TIMED_OUT } end;
  wave_timer timer;         // WITHIN, and CLEANUP once it is cancelled
  wave_wait *join;
  size_t room;              // for what a task keeps
  int64_t slots;
  task *free;
  wave_segment *segments;
  wave_at at;
} nursery;

/// A thread on which tasks run. A finished one waits for another task.
struct wave_baton {
  pthread_t thread;
  pthread_mutex_t lock;
  pthread_cond_t turn;
#ifdef WAVE_IO
  /// LOOKS: only the main task's thread is told that, see `wave_io_look`.
  enum { WAITS, HOLDS, LEAVES, LOOKS } state;
#else
  enum { WAITS, HOLDS, LEAVES } state;
#endif
  uint8_t *stack;
  task *task;
  wave_baton *next;
};

#ifdef WAVE_IO
/// What the tasks of one thread wait for outside of the program. src/io.h uses it.
typedef struct wave_io {
  int64_t driver;
  pthread_t thread;         // the only one that may talk to the driver
  int64_t out;              // operations and calls that will still end
  wave_queue asked;         // what the driver has not been told yet
  struct wave_asked *slots; // what it has, by number
  int64_t slots_cap;
  uint32_t slots_free;
  int64_t patience;         // for the look that is asked for
  bool looked;              // it is done. With the lock around it, since another thread may wait for that
  pthread_mutex_t lock;
  pthread_cond_t answer;
} wave_io;

#endif
#ifdef WAVE_NET
/// The network that a program on simulated time has. src/net.h uses it.
typedef struct wave_loop {
  wave_queue asked;         // what has not happened yet
  struct { struct wave_socket *data; int64_t len, cap; } sockets;
  int listeners;
  int64_t given;            // how many ports were
} wave_loop;

#endif
struct wave_tasks {
  enum { VIRTUAL, REAL } clock;
  uint64_t now;             // of the virtual clock, in nanoseconds
  uint64_t seed;            // zero keeps the ready tasks in order
  task *first, *last;
  int64_t ready;
  int turns;
  struct { wave_timer **data; int64_t len, cap; } timers;
  uint64_t ages, spawned;
  task *runs;
  scope top;
  task main;
  wave_baton own, *idle;
#ifdef WAVE_IO
  wave_io io;
#endif
#ifdef WAVE_NET
  wave_loop loop;
#endif
};

// ---- turns

static uint64_t wave_now(const wave_tasks *x) {
  if (x->clock == VIRTUAL) return x->now;
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}
static uint64_t wave_later(const wave_tasks *x, int64_t by) {
  uint64_t due;
  return __builtin_add_overflow(wave_now(x), (uint64_t)(by > 0 ? by : 0), &due) ? UINT64_MAX : due;
}

/// Which of `count` things is taken: the first, unless a seed says otherwise.
static int64_t wave_draw(wave_tasks *x, int64_t count) {
  if (!x->seed || count < 2) return 0;
  x->seed = x->seed * 6364136223846793005u + 1442695040888963407u;
  return (int64_t)((x->seed >> 33) % (uint64_t)count);
}

static void wave_ready(task *t) {
  wave_tasks *x = t->x;
  t->after = NULL;
  if (x->first) x->last->after = t; else x->first = t;
  x->last = t;
  x->ready++;
}

static bool wave_sooner(const wave_timer *a, const wave_timer *b) { return a->due < b->due || (a->due == b->due && a->age < b->age); }
static void wave_timer_put(wave_tasks *x, int64_t place, wave_timer *t) { x->timers.data[place - 1] = t, t->place = place; }
/// Puts `t` where it belongs, starting from a free place in the heap.
static void wave_timer_settle(wave_tasks *x, int64_t i, wave_timer *t) {
  wave_timer **heap = x->timers.data - 1;
  for (; i > 1 && wave_sooner(t, heap[i / 2]); i /= 2) wave_timer_put(x, i, heap[i / 2]);
  for (int64_t kid; (kid = 2 * i) <= x->timers.len; i = kid) {
    if (kid < x->timers.len && wave_sooner(heap[kid + 1], heap[kid])) kid++;
    if (wave_sooner(t, heap[kid])) break;
    wave_timer_put(x, i, heap[kid]);
  }
  wave_timer_put(x, i, t);
}
static void wave_timer_set(wave_tasks *x, wave_timer *t, wave_timer_kind kind, uint64_t due) {
  if (x->timers.len == x->timers.cap) wave_grow((wave_list *)&x->timers, sizeof(wave_timer *));
  *t = (wave_timer){.due = due, .age = x->ages++, .kind = kind};
  wave_timer_settle(x, ++x->timers.len, t);
}
static void wave_timer_unset(wave_tasks *x, wave_timer *t) {
  if (!t->place) return;
  wave_timer *last = x->timers.data[--x->timers.len];
  if (last != t) wave_timer_settle(x, t->place, last);
  t->place = 0;
}

static void wave_fire(wave_timer *t);

#ifdef WAVE_IO
static void wave_io_look(wave_tasks *x, int64_t patience);
static void wave_io_open(wave_tasks *x);
static void wave_io_close(wave_tasks *x);
static void wave_io_for_another(wave_tasks *x);
static void wave_call_leaves(wave_wait *w);

#endif
#ifdef WAVE_NET
static bool wave_try_all(wave_tasks *x);
static void wave_net_call_back(wave_wait *w);
static void wave_loop_close(wave_loop *l);

/// Whether the network is that of simulated time, which only a program made to be checked can have.
static bool wave_on_loop(const wave_tasks *x) {
#ifdef WAVE_CHECKED
  return x->clock == VIRTUAL;
#else
  return (void)x, false;
#endif
}

#endif
static void wave_fire_due(wave_tasks *x) {
  x->turns = 0;
  uint64_t now = wave_now(x);
  while (x->timers.len && x->timers.data[0]->due <= now) {
    wave_timer *t = x->timers.data[0];
    wave_timer_unset(x, t);
    wave_fire(t);
  }
}

COLD static void wave_deadlock(wave_tasks *x);

#ifdef WAVE_IO
/// Lets everything end that has, and waits for the first as long as `patience` says, or for ever if that is negative.
static void wave_look_for(wave_tasks *x, int64_t patience) {
  if (wave_on_loop(x)) wave_try_all(x); else wave_io_look(x, patience);
  wave_fire_due(x);
}
static void wave_look(wave_tasks *x) { wave_look_for(x, 0); }

/// No task is ready, so only the world outside can go on. This is the one place where that is waited for: for as long as
/// until the next timer. `io.out` counts what else can wake a task.
static void wave_idle(wave_tasks *x) {
  // What the network of a test can do takes no time.
  if (wave_on_loop(x) && wave_try_all(x)) return wave_fire_due(x);
  if (!x->timers.len && !x->io.out) wave_deadlock(x);
  // Whoever reads what this program prints may be the one that is waited for.
  fflush(stdout);
  int64_t patience = -1;
  if (x->timers.len) {
    uint64_t due = x->timers.data[0]->due, now = wave_now(x);
    if (x->clock == VIRTUAL) x->now = due;
    patience = due <= now ? 0 : due - now > INT64_MAX ? INT64_MAX : (int64_t)(due - now);
  }
  wave_look_for(x, patience);
}
#else
static void wave_look(wave_tasks *x) {
#ifdef WAVE_NET
  wave_try_all(x);
#endif
  wave_fire_due(x);
}
/// No task is ready, so only the world outside can go on. This is the one place where that is waited for, and io plugs in
/// here and in `wave_look`. Both ask the driver what has finished, this one for as long as until the next timer, and
/// `wave_over` ends the wait of each task concerned. An operation in flight, or a call into C on a helper thread, then
/// counts as something that can wake a task, so that no deadlock is reported. A kind of wait that can be called back only
/// by asking gets a row of its own in `wave_waits`.
static void wave_idle(wave_tasks *x) {
#ifdef WAVE_NET
  if (wave_try_all(x)) return wave_fire_due(x);
#endif
  if (!x->timers.len) wave_deadlock(x);
  uint64_t due = x->timers.data[0]->due, now = wave_now(x);
  if (x->clock == VIRTUAL) x->now = due;
  // A signal may cut this short. Then nothing is due yet, and the caller comes back.
  else if (due > now) nanosleep(&(struct timespec){(time_t)((due - now) / 1000000000), (long)((due - now) % 1000000000)}, NULL);
  wave_look(x);
}
#endif

/// The task that goes on now. Whoever pauses or ends asks for it.
static task *wave_next(wave_tasks *x) {
  if (x->turns >= TURNS) wave_look(x);
  while (!x->first) wave_idle(x);
  x->turns++;
  task **at = &x->first, *before = NULL;
  for (int64_t skip = wave_draw(x, x->ready); skip; skip--) before = *at, at = &before->after;
  task *t = *at;
  if (!(*at = t->after)) x->last = before;
  x->ready--;
  return x->runs = t;
}

// ---- waits

static void wave_enqueue(wave_queue *q, wave_wait *w) {
  w->queue = q, w->prev = q->last, w->next = NULL;
  if (q->last) q->last->next = w; else q->first = w;
  q->last = w;
}
static void wave_dequeue(wave_wait *w) {
  wave_queue *q = w->queue;
  if (w->prev) w->prev->next = w->next; else q->first = w->next;
  if (w->next) w->next->prev = w->prev; else q->last = w->prev;
}

/// Ends a wait. The task goes to the end of the queue.
static void wave_over(wave_wait *w, int state) {
  w->state = state;
  w->who->wait = NULL;
  wave_ready(w->who);
}
/// Ends the wait of whoever has waited longest.
static wave_wait *wave_serve(wave_queue *q, int state) {
  wave_wait *w = q->first;
  if (!w) return NULL;
  wave_dequeue(w);
  wave_over(w, state);
  return w;
}

static void wave_clean_up(task *t);

/// How an operation ended that was PAUSED. The task goes on only once this is known.
static step wave_waited(const wave_wait *w) {
  switch (w->state) {
#ifdef WAVE_IO
    case CALLED_BACK:
#endif
    case NEW: case WAITING: return PAUSED;
    case HAPPENED: case REFUSED: return DONE;
    case CALLED_OFF: return GONE;
  }
  __builtin_unreachable();
}
/// Whether an operation may start. A cancelled task ends here instead.
static bool wave_begins(task *t, wave_wait *w, wave_wait_kind kind, wave_at at) {
  *w = (wave_wait){.kind = kind, .at = at, .who = t};
  return !t->scope->cancelled;
}
static step wave_pause(wave_wait *w) {
  w->state = WAITING;
  w->who->wait = w;
  if (w->who->scope->shielded) wave_clean_up(w->who);
  return PAUSED;
}
/// It need not wait. That is a turn too, so that a task which never waits lets the others go on now and then.
static step wave_at_once(wave_wait *w, int state) {
  wave_tasks *x = w->who->x;
  w->state = state;
  if (++x->turns < TURNS) return DONE;
  wave_look(x);
  wave_ready(w->who);
  return PAUSED;
}

/// The turn of an operation that was done at once and cannot be called back any more, such as one on a file.
static step wave_turn(task *t, wave_wait *w, wave_at at) {
  *w = (wave_wait){.who = t, .at = at};
  return wave_at_once(w, HAPPENED);
}
static step wave_sleep(task *t, wave_wait *w, int64_t time, wave_at at) {
  if (!wave_begins(t, w, IN_SLEEP, at)) return GONE;
  if (time <= 0) return wave_at_once(w, HAPPENED);
  wave_timer_set(t->x, &w->timer, SLEEP, wave_later(t->x, time));
  return wave_pause(w);
}

/// Remembers one `notify` that came when nobody waited.
typedef struct { wave_queue waiting; bool notified; } wave_signal;

static void wave_notify(wave_signal *s) {
  WAVE_SHARED;
  if (!wave_serve(&s->waiting, HAPPENED)) s->notified = true;
}
static step wave_wait_for(task *t, wave_wait *w, wave_signal *s, wave_at at) {
  if (!wave_begins(t, w, IN_SIGNAL, at)) return GONE;
  if (s->notified) return s->notified = false, wave_at_once(w, HAPPENED);
  wave_enqueue(&s->waiting, w);
  return wave_pause(w);
}

// ---- scopes

static void wave_enter(task *t, scope *s, int kind) {
  bool shield = kind == SHIELD;
  *s = (scope){.kind = kind, .cancelled = !shield && t->scope->cancelled, .shielded = shield || t->scope->shielded, .up = t->scope, .owner = t};
  if (t->outer) t->scope->inner = s; else t->outer = s;
  t->scope = s;
}
static void wave_leave(scope *s) {
  task *t = s->owner;
  if (t->outer == s) t->outer = NULL; else s->up->inner = NULL;
  t->scope = s->up;
}
/// Around every `defer`, `errdefer` and `drain`, and what ends a linear value.
static void wave_shield(task *t, scope *s) { wave_enter(t, s, SHIELD); }

/// The task after `t` among those in `top`, first of all its owner: each before those in its own nurseries, and otherwise
/// in the order of their spawn. What a shield covers is passed over unless `all`.
static task *wave_task_after(const scope *top, task *t, bool all) {
  if (!t) return top->owner;
  for (const scope *s = t == top->owner ? top : t->outer;;) {
    while (s && (s->kind == SHIELD ? all : !s->first)) s = s->inner;
    if (s && s->kind != SHIELD) return s->first;
    if (t == top->owner) return NULL;
    if (t->next) return t->next;
    s = t->in->s.inner;
    t = t->in->s.owner;
  }
}
/// Whether `t` cleans up inside `top`, and on the way marks the scopes up to there when it is told to.
static bool wave_cleans(const scope *top, task *t, bool cancel) {
  scope *s = t == top->owner ? (scope *)top : t->outer;
  for (; s && s->kind != SHIELD; s = s->inner) if (cancel) s->cancelled = true;
  return s;
}

/// Everything in the nursery is to end, except what is shielded.
static void wave_cancel(nursery *n, int why) {
  wave_tasks *x = n->s.owner->x;
  n->end = why;
  wave_timer_unset(x, &n->timer);
  for (task *t = NULL; (t = wave_task_after(&n->s, t, false));) {
    bool cleans = wave_cleans(&n->s, t, true);
    wave_wait *w = t->wait;
    if (!w) continue;
    if (cleans) { wave_clean_up(t); continue; }
    switch (wave_waits[w->kind].cancel) {
      case LEAVES_HEAP: wave_timer_unset(x, &w->timer); break;
      case LEAVES_QUEUE: wave_dequeue(w); break;
      case STAYS: continue;
#ifdef WAVE_IO
      case LEAVES_LINE: wave_call_leaves(w); continue;
#endif
#ifdef WAVE_NET
      case ASKS: wave_net_call_back(w); continue;
#endif
    }
    wave_over(w, CALLED_OFF);
  }
}

/// `t` waits under a shield. Each cancelled scope around that has five seconds from the first such moment on. One that was
/// cancelled together with the scope around it began no sooner, so only the outermost is timed.
static void wave_clean_up(task *t) {
  bool covered = false;
  for (scope *s = t->scope; s->up; s = s->up) {
    if (s->kind == SHIELD) { covered = true; continue; }
    if (!covered || !s->cancelled || s->up->cancelled) continue;
    nursery *n = (nursery *)s;
    // To be ready after exactly five seconds is still in time.
    if (n->timer.kind != CLEANUP) wave_timer_set(t->x, &n->timer, CLEANUP, wave_later(t->x, WAVE_CLEANUP_TIME + 1));
    // The time ran out while nobody cleaned up. The next look finds this.
    else if (!n->timer.place) wave_timer_set(t->x, &n->timer, CLEANUP, wave_later(t->x, 0));
  }
}

COLD static void wave_overrun(nursery *n);

static void wave_fire(wave_timer *t) {
  switch (t->kind) {
    case NO_TIMER: return;
    case SLEEP: wave_over((wave_wait *)((char *)t - offsetof(wave_wait, timer)), HAPPENED); return;
    case WITHIN: wave_cancel((nursery *)((char *)t - offsetof(nursery, timer)), TIMED_OUT); return;
    case CLEANUP: {
      nursery *n = (nursery *)((char *)t - offsetof(nursery, timer));
      for (task *c = NULL; (c = wave_task_after(&n->s, c, false));) if (wave_cleans(&n->s, c, false)) wave_overrun(n);
    }
  }
}

// ---- nurseries

/// `room` is what the largest of its tasks keeps: its captures or its state machine.
static void wave_nursery_open(task *t, nursery *n, size_t room, wave_at at) {
  *n = (nursery){.room = (room + 15) & ~(size_t)15, .at = at};
  wave_enter(t, &n->s, NURSERY);
}
static void wave_within(nursery *n, int64_t time) { wave_timer_set(n->s.owner->x, &n->timer, WITHIN, wave_later(n->s.owner->x, time)); }

__attribute__((noinline)) static void wave_more_slots(nursery *n) {
  int64_t count = n->slots < 8 ? 8 : n->slots < 1024 ? n->slots : 1024;
  size_t size = sizeof(task) + n->room, bytes = sizeof(wave_segment) + wave_bytes(count, size);
  wave_segment *g = wave_alloc(1, bytes);
  g->next = n->segments, g->bytes = bytes;
  n->segments = g;
  n->slots += count;
  while (count--) {
    task *t = (task *)(g->slots + (size_t)count * size);
    t->next = n->free;
    n->free = t;
    WAVE_HIDE(t + 1, n->room);
  }
}
/// Starts a task at the end of the queue, also in a nursery that is cancelled. The caller fills in what it takes along.
static void *wave_spawn(task *t, nursery *n, step (*run)(task *, void *), wave_at at) {
  if (!n->free) wave_more_slots(n);
  task *c = n->free;
  n->free = c->next;
  WAVE_REVEAL(c + 1, n->room);
  *c = (task){.x = t->x, .run = run, .frame = c + 1, .scope = &n->s, .in = n, .prev = n->s.last, .id = ++t->x->spawned, .at = at};
  if (c->prev) c->prev->next = c; else n->s.first = c;
  n->s.last = c;
  wave_ready(c);
  return c->frame;
}

/// A task or the block ended in a failure. Only the first is kept: the caller stores its error if this is true, and drops
/// it otherwise.
static bool wave_fail(nursery *n) {
  if (n->end != OPEN) return false;
  wave_cancel(n, FAILED);
  return true;
}

/// The block and all tasks have ended, so the result is settled before the owner gets its turn. A failure of its own counts
/// for more than a cancel from outside.
static int wave_nursery_over(nursery *n) {
  wave_timer_unset(n->s.owner->x, &n->timer);
  wave_leave(&n->s);
  for (wave_segment *g = n->segments, *next; g; g = next) next = g->next, wave_free(g, 1, g->bytes);
  return n->end == OPEN && n->s.cancelled ? CALLED_OFF : HAPPENED;
}
/// The end of the block, however it ended. DONE leaves in `end` whether the nursery failed.
static step wave_join(task *t, wave_wait *w, nursery *n, wave_at at) {
  wave_begins(t, w, IN_JOIN, at);
  if (n->s.first) return n->join = w, wave_pause(w);
  int state = wave_nursery_over(n);
  return state == CALLED_OFF ? GONE : wave_at_once(w, state);
}
/// Whoever ran a task calls this once it has ended, and does not touch it again.
static void wave_ended(task *t) {
  nursery *n = t->in;
  if (t->prev) t->prev->next = t->next; else n->s.first = t->next;
  if (t->next) t->next->prev = t->prev; else n->s.last = t->prev;
  t->next = n->free;
  n->free = t;
  WAVE_HIDE(t + 1, n->room);
  if (!n->s.first && n->join) wave_over(n->join, wave_nursery_over(n));
}

// ---- channels

/// No task has a sender that lies in a channel.
#define NOBODY UINT64_MAX
/// One end that sends. `holder` is the task it belongs to, which a deadlock names. It goes along when the sender does.
typedef struct wave_sender { wave_channel *to; struct wave_sender *prev, *next; uint64_t holder; } wave_sender;
/// The receiver is a pointer to this. Whoever waits for an item finds no item, and whoever waits for room finds no room, so
/// nobody can overtake.
struct wave_channel {
  enum { TAKES, DRAINS, SHUT } state;
  wave_tasks *x;
  size_t size;
  int64_t cap, start, len, reserved;
  void (*drop)(void *);
  void (*hold)(void *, uint64_t); // gives the senders in an item to a task
  wave_queue receivers, reservers; // also `drain` waits among the receivers, of which none is left then
  wave_sender *first, *last;
  _Alignas(16) uint8_t items[];
};
/// The two ends as a program has them.
typedef wave_sender *wave_tx;
typedef wave_channel *wave_rx;
/// Room for one item. One that was given away by `put` is zero.
typedef struct { wave_channel *in; } wave_slot;

static wave_sender *wave_sender_new(wave_channel *c) {
  WAVE_SHARED;
  wave_sender *s = wave_alloc(1, sizeof *s);
  *s = (wave_sender){.to = c, .prev = c->last, .holder = c->x->runs->id};
  if (c->last) c->last->next = s; else c->first = s;
  return c->last = s;
}
static wave_channel *wave_channel_new(task *t, int64_t cap, size_t size, void (*drop)(void *), void (*hold)(void *, uint64_t), wave_sender **sender, wave_at at) {
  if (UNLIKELY(cap < 1)) wave_trap(at, "a channel has room for at least one item, not for %lld", (long long)cap);
  size_t bytes = wave_bytes(cap, size);
  if (UNLIKELY(__builtin_add_overflow(bytes, sizeof(wave_channel), &bytes))) wave_trap(0, "out of memory");
  wave_channel *c = wave_alloc(1, bytes);
  *c = (wave_channel){.x = t->x, .size = size, .cap = cap, .drop = drop, .hold = hold};
  *sender = wave_sender_new(c);
  return c;
}
static wave_sender *wave_sender_copy(const wave_sender *of) { return wave_sender_new(of->to); }
static void wave_sender_hold(wave_sender *s, uint64_t holder) { WAVE_SHARED; if (s) s->holder = holder; }
/// The task whose captures begin at `frame`, as the holder of what moved there.
static uint64_t wave_task_of(const void *frame) { return ((const task *)frame - 1)->id; }

static void wave_channel_ends(wave_channel *c) { if (!c->first && c->state == SHUT) wave_free(c, 1, sizeof *c + (size_t)c->cap * c->size); }
static void wave_sender_drop(wave_sender *s) {
  WAVE_SHARED;
  if (!s) return;
  wave_channel *c = s->to;
  if (s->prev) s->prev->next = s->next; else c->first = s->next;
  if (s->next) s->next->prev = s->prev; else c->last = s->prev;
  wave_free(s, 1, sizeof *s);
  if (!c->first && c->state == TAKES) while (wave_serve(&c->receivers, REFUSED));
  wave_channel_ends(c);
}

/// Room came free or is no longer asked for: it goes to whoever has waited longest.
static void wave_room(wave_channel *c) {
  switch (c->state) {
    case TAKES: if (wave_serve(&c->reservers, HAPPENED)) c->reserved++; break;
    case DRAINS: if (!c->reserved) wave_serve(&c->receivers, HAPPENED); break;
    case SHUT: break;
  }
}
static uint8_t *wave_item(wave_channel *c, int64_t i) { return c->items + (size_t)((c->start + i) % c->cap) * c->size; }
static void wave_item_move(wave_channel *c, void *to, const void *from, uint64_t holder) {
  memcpy(to, from, c->size);
  if (c->hold) c->hold(to, holder);
}

/// After DONE, `state` says HAPPENED, or REFUSED when no receiver is left. The caller then has a slot in this channel.
static step wave_reserve(task *t, wave_wait *w, const wave_sender *s, wave_at at) {
  if (!wave_begins(t, w, IN_RESERVE, at)) return GONE;
  wave_channel *c = w->channel = s->to;
  if (c->state != TAKES) return wave_at_once(w, REFUSED);
  if (c->len + c->reserved < c->cap) return c->reserved++, wave_at_once(w, HAPPENED);
  wave_enqueue(&c->reservers, w);
  return wave_pause(w);
}
static void wave_slot_drop(wave_slot *s) {
  if (!s->in) return;
  s->in->reserved--;
  wave_room(s->in);
  s->in = NULL;
}
static void wave_put(wave_slot *s, void *item) {
  wave_channel *c = s->in;
  wave_wait *w = c->state == TAKES ? wave_serve(&c->receivers, HAPPENED) : NULL;
  if (w) wave_item_move(c, w->into, item, w->who->id);
  else if (c->state == SHUT) c->drop(item);
  else wave_item_move(c, wave_item(c, c->len++), item, NOBODY);
  // The item took the room, unless it went on at once.
  c->reserved--;
  if (w || c->state != TAKES) wave_room(c);
  s->in = NULL;
}
/// Never waits. The item is dropped if there is no room or no receiver.
static bool wave_offer(const wave_sender *s, void *item) {
  WAVE_SHARED;
  wave_channel *c = s->to;
  if (c->state != TAKES || c->len + c->reserved == c->cap) return c->drop(item), false;
  c->reserved++;
  wave_put(&(wave_slot){c}, item);
  return true;
}

/// Takes the oldest item, if there is one.
static bool wave_channel_take(wave_channel *c, void *into) {
  if (!c->len) return false;
  wave_item_move(c, into, wave_item(c, 0), c->x->runs->id);
  c->start = (c->start + 1) % c->cap;
  c->len--;
  wave_room(c);
  return true;
}
/// After DONE, `state` says HAPPENED, or REFUSED when every sender is gone and every item was taken.
static step wave_recv(task *t, wave_wait *w, wave_channel *c, void *into, wave_at at) {
  if (!wave_begins(t, w, IN_RECV, at)) return GONE;
  w->channel = c;
  if (wave_channel_take(c, into)) return wave_at_once(w, HAPPENED);
  if (!c->first) return wave_at_once(w, REFUSED);
  w->into = into;
  wave_enqueue(&c->receivers, w);
  return wave_pause(w);
}
static void wave_channel_close(wave_channel *c) {
  c->state = DRAINS;
  while (wave_serve(&c->reservers, REFUSED));
}
/// Under a shield. After DONE the caller takes what is left with `wave_channel_take` and drops the receiver.
static step wave_drain(task *t, wave_wait *w, wave_channel *c, wave_at at) {
  wave_begins(t, w, IN_DRAIN, at);
  w->channel = c;
  wave_channel_close(c);
  if (!c->reserved) return wave_at_once(w, HAPPENED);
  wave_enqueue(&c->receivers, w);
  return wave_pause(w);
}
static void wave_receiver_drop(wave_channel *c) {
  WAVE_SHARED;
  if (!c) return;
  wave_channel_close(c);
  // An item may hold a sender of this same channel, so it lasts until all are gone.
  for (; c->len; c->start = (c->start + 1) % c->cap, c->len--) c->drop(wave_item(c, 0));
  c->state = SHUT;
  wave_channel_ends(c);
}

// ---- traps that list the tasks

static void wave_show_place(string *out, wave_at at) { show_int(out, (int64_t)(at >> 32)), string_c(out, ":"), show_int(out, (int64_t)(uint32_t)at); }
static void wave_show_task(string *out, uint64_t id) {
  if (!id) return string_c(out, "the main task");
  string_c(out, "task ");
  show_int(out, (int64_t)id);
}
static string wave_list_tasks(const wave_tasks *x, const char *why) {
  string out = string_empty;
  string_c(&out, why);
  for (task *t = NULL; (t = wave_task_after(&x->top, t, true));) {
    string_c(&out, "\n  ");
    wave_show_task(&out, t->id);
    if (t->id) string_c(&out, ", spawned at "), wave_show_place(&out, t->at);
    if (!t->wait) { string_c(&out, ", can go on"); continue; }
    string_c(&out, ", waits in ");
    string_c(&out, wave_waits[t->wait->kind].name);
    string_c(&out, " at ");
    wave_show_place(&out, t->wait->at);
    if (t->wait->kind != IN_RECV) continue;
    // By number, and each task once.
    const char *before = "; senders are held by ";
    for (uint64_t from = 0, next; from != NOBODY; from = next + 1) {
      next = NOBODY;
      for (const wave_sender *s = t->wait->channel->first; s; s = s->next) if (s->holder >= from && s->holder < next) next = s->holder;
      if (next == NOBODY) break;
      string_c(&out, before);
      wave_show_task(&out, next);
      before = ", ";
    }
  }
  return out;
}
COLD static void wave_deadlock(wave_tasks *x) { wave_trap_text(x->main.wait->at, wave_list_tasks(x, "deadlock: no task can go on, and nothing is left that could wake one")); }
COLD static void wave_overrun(nursery *n) { wave_trap_text(n->at, wave_list_tasks(n->s.owner->x, "this nursery was cancelled, and its cleanup took more than five seconds")); }

// ---- a thread for each task

/// Room for MAX_CALLS ordinary calls. Untouched pages cost nothing.
#define WAVE_TASK_STACK ((size_t)256 << 20)

/// Waits for the baton, or for the end of the program.
static bool wave_holds(wave_baton *me) {
  pthread_mutex_lock(&me->lock);
#ifdef WAVE_IO
  while (me->state == WAITS || me->state == LOOKS) {
    if (me->state == WAITS) { pthread_cond_wait(&me->turn, &me->lock); continue; }
    me->state = WAITS;
    pthread_mutex_unlock(&me->lock);
    wave_io_for_another(me->task->x);
    pthread_mutex_lock(&me->lock);
  }
#else
  while (me->state == WAITS) pthread_cond_wait(&me->turn, &me->lock);
#endif
  bool holds = me->state == HOLDS;
  pthread_mutex_unlock(&me->lock);
  // Where `wave_fault` looks. Only the holder of the baton can run out of stack.
  if (holds) wave_stack_end = me->stack + GUARD;
  return holds;
}
static void wave_tell(wave_baton *b, int state) {
  pthread_mutex_lock(&b->lock);
  b->state = state;
  pthread_cond_signal(&b->turn);
  pthread_mutex_unlock(&b->lock);
}
static wave_baton *wave_baton_new(wave_at at);

/// Hands the baton to `t`. Whoever had it says beforehand that it WAITS, and does not touch a task until it holds it again.
static void wave_resume(task *t) {
  wave_tasks *x = t->x;
  if (!t->baton) {
    if (x->idle) t->baton = x->idle, x->idle = x->idle->next;
    else t->baton = wave_baton_new(t->at);
    t->baton->task = t;
  }
  wave_tell(t->baton, HOLDS);
}

static void *wave_baton_main(void *p) {
  wave_baton *me = p;
#if !__has_feature(address_sanitizer)
  // One room does for all, since a fault ends the program.
  static uint8_t room[1 << 16];
  sigaltstack(&(stack_t){.ss_sp = room, .ss_size = sizeof room}, 0);
#endif
  while (wave_holds(me)) {
    for (task *t = me->task; t;) {
      wave_tasks *x = t->x;
      t->run(t, t->frame);
      wave_ended(t);
      t = wave_next(x);
      if (!t->baton) { t->baton = me; continue; }
      me->state = WAITS;
      me->next = x->idle;
      x->idle = me;
      wave_resume(t);
      t = NULL;
    }
  }
  wave_thread_over();
  return NULL;
}
static wave_baton *wave_baton_new(wave_at at) {
  wave_baton *b = wave_alloc(1, sizeof *b);
  *b = (wave_baton){.state = WAITS, .stack = mmap(0, WAVE_TASK_STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0)};
  pthread_mutex_init(&b->lock, NULL);
  pthread_cond_init(&b->turn, NULL);
  pthread_attr_t how;
  pthread_attr_init(&how);
  if (b->stack == MAP_FAILED || mprotect(b->stack, GUARD, PROT_NONE) || pthread_attr_setstack(&how, b->stack + GUARD, WAVE_TASK_STACK - GUARD) ||
      pthread_create(&b->thread, &how, wave_baton_main, b))
    wave_trap(at, "too many tasks wait at once: the system has no thread left for another");
  pthread_attr_destroy(&how);
  return b;
}

/// Every operation goes through here: `if (wave_await(&w, wave_recv(t, &w, …)) == GONE) …`.
static step wave_await(wave_wait *w, step s) {
  if (s != PAUSED) return s;
  task *t = w->who, *next = wave_next(t->x);
  if (next != t) {
    wave_baton *me = t->baton;
    me->state = WAITS;
    wave_resume(next);
    wave_holds(me);
  }
  return wave_waited(w);
}
/// Runs one operation, and answers whether it was cut off.
#define PAUSE(W, OPERATION) (t->gone = wave_await(W, OPERATION) == GONE)

// ---- state machines

/// A function that waits: how it goes on, and what it needs for that. A value that is such a function points to this.
typedef struct { step (*run)(task *, void *); size_t size; } wave_code;
/// In front of a frame that does not lie in its caller's: that of a call with `box`, or through a value. Such a frame goes
/// on without those below it, so a long chain takes no stack and no time to come back to.
struct wave_box {
  const wave_code *code;
  wave_box *up;
  /// Whoever makes a closure lends room for one call of it. HEAP: that one was taken.
  enum { HEAP, FREE, TAKEN } place;
  /// Whether a signature told whoever made this call that its frame may come from the heap.
  bool told;
} __attribute__((aligned(16)));

/// A frame may be 8 bytes long, and what stands before it wants to lie on a multiple of 16.
static size_t wave_box_bytes(const wave_code *code) { return sizeof(wave_box) + ((code->size + 15) & ~(size_t)15); }

/// A frame for `code`, which goes on as soon as the caller has filled it in and answered CALLS.
static void *wave_box_open(task *t, const wave_code *code, wave_box *lent, bool told) {
  bool here = lent && lent->place == FREE;
#ifdef WAVE_CHECKED
  if (!here && !told) wave_trap(0, "a mistake in `wave`: this call waits in a frame from the heap, and no signature says `alloc`");
#endif
  wave_box *b = here ? lent : wave_alloc(1, wave_box_bytes(code));
  *b = (wave_box){.code = code, .up = t->box, .place = here ? TAKEN : HEAP, .told = told};
  return (t->box = b) + 1;
}
/// The call has ended, and the caller has its result.
static void wave_box_close(void *frame) {
  wave_box *b = (wave_box *)frame - 1;
  if (b->place == HEAP) wave_free(b, 1, wave_box_bytes(b->code)); else b->place = FREE;
}

/// Runs all tasks until the main one, which has not begun yet, has ended.
static void wave_drive(task *main) {
  wave_tasks *x = main->x;
  main->box = 0;
  for (task *t = main;;) {
    wave_box *b = t->box;
    switch (b ? b->code->run(t, b + 1) : t->run(t, t->frame)) {
      case PAUSED: t = wave_next(x); break;
      case CALLS: break;
      case DONE: case GONE:
        if (b) { t->box = b->up; break; }
        if (t == main) return;
        wave_ended(t);
        t = wave_next(x);
    }
  }
}

// ---- the program

/// The thread that calls this becomes the main task, which is running already.
static task *wave_tasks_open(wave_tasks *x, int clock, uint64_t seed) {
  *x = (wave_tasks){.clock = clock, .seed = seed, .turns = 1, .runs = &x->main};
  x->top = (scope){.kind = TOP, .owner = &x->main};
  x->main = (task){.x = x, .scope = &x->top, .outer = &x->top, .baton = &x->own};
  x->own = (wave_baton){.state = HOLDS, .stack = wave_stack_end - GUARD};
  pthread_mutex_init(&x->own.lock, NULL);
  pthread_cond_init(&x->own.turn, NULL);
#ifdef WAVE_IO
  x->own.task = &x->main;
  wave_io_open(x);
#endif
  return &x->main;
}
/// A test plays on simulated time. So does a program made to be checked, when WAVE_SEED says in which order: it then does
/// what `wave run --seed` does. No other program looks for that name.
static task *wave_tasks_begin(wave_tasks *x) {
#ifdef WAVE_CHECKED
  const char *seed = getenv("WAVE_SEED");
  if (seed) return wave_tasks_open(x, VIRTUAL, strtoull(seed, NULL, 10));
#endif
#ifdef WAVE_TESTS
  return wave_tasks_open(x, VIRTUAL, 0);
#else
  return wave_tasks_open(x, REAL, 0);
#endif
}
/// The main task has ended, so every nursery is over and every thread is idle.
static void wave_tasks_close(wave_tasks *x) {
#ifdef WAVE_IO
  wave_io_close(x);
#endif
#ifdef WAVE_NET
  wave_loop_close(&x->loop);
#endif
  for (wave_baton *b = x->idle, *next; b; b = next) {
    next = b->next;
    wave_tell(b, LEAVES);
    pthread_join(b->thread, NULL);
    pthread_mutex_destroy(&b->lock);
    pthread_cond_destroy(&b->turn);
    munmap(b->stack, WAVE_TASK_STACK);
    wave_free(b, 1, sizeof *b);
  }
  pthread_mutex_destroy(&x->own.lock);
  pthread_cond_destroy(&x->own.turn);
  if (x->timers.cap) wave_free(x->timers.data, x->timers.cap, sizeof *x->timers.data);
}
