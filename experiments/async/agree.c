// Prototype (c): one program lowered both ways, as state machines and as a thread for each task that passes a baton. Both
// use the same waits, the same queue and the same cancelling, on the simulated runtime. For each of many seeds, which
// choose the program's numbers and the order in which ready tasks go on, both must write the same trace.
#include "rt.h"

// ---- the trace

static uint64_t trace;
static long events;
static void note(int who, int what, int value) {
  for (uint64_t part = virtual_ns, i = 0; i < 4; part = (uint64_t[]){(uint64_t)who, (uint64_t)what, (uint64_t)value, 0}[i++]) trace = (trace ^ part) * 0x100000001b3u;
  events++;
}

// ---- a channel for two values

typedef struct { int items[2], len, senders; task *waiting[32]; int nwaiting; } chan;
static void changed(chan *c) {
  for (int i = 0; i < c->nwaiting; i++) ready(c->waiting[i]);
  c->nwaiting = 0;
}
static void wait_for(chan *c, task *t) {
  for (int i = 0; i < c->nwaiting; i++)
    if (c->waiting[i] == t) return;
  c->waiting[c->nwaiting++] = t;
}
static void forget(chan *c, task *t) {
  for (int i = 0; i < c->nwaiting; i++)
    if (c->waiting[i] == t) c->waiting[i] = c->waiting[--c->nwaiting];
}
typedef struct { bool some; int value; } recv_f;
static step recv(task *t, recv_f *f, chan *c) {
  if (cancelled(t)) return forget(c, t), GONE;
  if (!c->len && c->senders) return wait_for(c, t), PAUSED;
  forget(c, t);
  *f = (recv_f){.some = c->len > 0, .value = c->items[0]};
  if (c->len) c->items[0] = c->items[1], c->len--, changed(c);
  return DONE;
}
static step send(task *t, chan *c, int value) {
  if (cancelled(t)) return forget(c, t), GONE;
  if (c->len == 2) return wait_for(c, t), PAUSED;
  forget(c, t);
  c->items[c->len++] = value;
  changed(c);
  return DONE;
}
static void hang_up(chan *c) {
  if (!--c->senders) changed(c);
}

/* The program. `slot` is an `access fn`, so its epilogue runs on every way out of the block, also a cancelled one.

   access fn slot(s: mut stats) -> mut i64 from s needs {} { yield mut s.busy   s.closed += 1 }

   fn produce(id: i64, tx: sender[i64], n: i64) fails oops {      // gives up its sender on every way out
       for i in 0..n {
           await clock.sleep(ms((id * 7 + i * 5) % 11))
           if id == 1 and i == bad { fail oops }
           await send(tx, id * 100 + i)
       }
   }
   fn consume(id: i64, rx: receiver[i64], s: mut stats) {
       with mut n = slot(mut s) {
           while true {
               match await recv(rx) { none => break, some(x) => { await clock.sleep(ms(x % 4))   n += x } }
           }
       }
   }
   fn finish() { … defer await clock.sleep(ms(2)) … }             // cleanup that waits, shielded
   fn all() { nursery n within ms(limit) { 3 × spawn(produce), 2 × spawn(consume), await finish() } } */
typedef struct { int limit, bad, n; } numbers;
typedef struct { long busy, closed; } stats;
static numbers now_with;
static _Atomic long cancelled_runs, failed_runs, good_runs;

#define MS(n) ((uint64_t)(n) * 1000000)

// ---- as state machines

typedef struct { int at, id, i, n; chan *c; pausing w; } produce_f;
static step produce(task *t, void *frame) {
  produce_f *f = frame;
  step s = DONE;
  switch (f->at) {
  case 0:
    for (; f->i < f->n; f->i++) {
      f->w = (pausing){0};
      f->at = 1;
  case 1:
      if ((s = sleep_until(t, &f->w, f->w.state ? 0 : now() + MS((f->id * 7 + f->i * 5) % 11))) == PAUSED) return s;
      if (s == GONE) break;
      note(f->id, 1, f->i);
      if (f->id == 1 && f->i == now_with.bad) {
        nursery_fail(t->in, NET_FAILED);
        break;
      }
      f->at = 2;
  case 2:
      if ((s = send(t, f->c, f->id * 100 + f->i)) == PAUSED) return s;
      if (s == GONE) break;
      note(f->id, 2, f->i);
    }
  }
  hang_up(f->c);
  note(f->id, 3, s);
  return s;
}

typedef struct { int at, id; chan *c; stats *s; long *n; recv_f got; pausing w; } consume_f;
static step consume(task *t, void *frame) {
  consume_f *f = frame;
  step s = DONE;
  switch (f->at) {
  case 0:
    f->n = &f->s->busy;
    for (;;) {
      f->at = 1;
  case 1:
      if ((s = recv(t, &f->got, f->c)) == PAUSED) return s;
      if (s == GONE || !f->got.some) break;
      f->w = (pausing){0};
      f->at = 2;
  case 2:
      if ((s = sleep_until(t, &f->w, f->w.state ? 0 : now() + MS(f->got.value % 4))) == PAUSED) return s;
      if (s == GONE) break;
      *f->n += f->got.value;
      note(f->id, 4, f->got.value);
    }
  }
  f->s->closed++; // the epilogue
  note(f->id, 5, s);
  return s;
}

typedef struct { int at; scope shield; pausing w; bool cut; } finish_f;
static step finish(task *t, finish_f *f) {
  step s;
  switch (f->at) {
  case 0:
    f->at = 1;
  case 1:
    if ((s = sleep_until(t, &f->w, f->w.state ? 0 : now() + MS(30))) == PAUSED) return s;
    f->cut = s == GONE;
    enter(t, &f->shield, true);
    f->w = (pausing){0};
    f->at = 2;
  case 2:
    if ((s = sleep_until(t, &f->w, f->w.state ? 0 : now() + MS(2))) == PAUSED) return s;
    leave(t, &f->shield);
    note(9, 6, s);
  }
  return f->cut ? GONE : DONE;
}

typedef struct { int at; nursery n; chan c; stats s[2]; finish_f finish; } all_f;
static void start(task *t, all_f *f, bool threads);
static step all(task *t, void *frame) {
  all_f *f = frame;
  switch (f->at) {
  case 0:
    nursery_open(t, &f->n, MS(now_with.limit));
    start(t, f, false);
    f->at = 1;
  case 1:
    if (finish(t, &f->finish) == PAUSED) return PAUSED;
    f->at = 2;
  case 2:
    if (nursery_join(t, &f->n) == PAUSED) return PAUSED;
  }
  note(0, 7, f->n.error);
  return DONE;
}

// ---- as threads: the same runtime resumes a task by handing its thread the baton, and gets it back at a pause

typedef struct threaded {
  step (*body)(task *, void *);
  task *t;
  pthread_t thread;
  pthread_mutex_t m;
  pthread_cond_t moved;
  bool started, running;
  step out;
  _Alignas(16) char args[];
} threaded;

static void pass(threaded *b, bool running) {
  b->running = running;
  pthread_cond_broadcast(&b->moved);
  while (b->running == running) pthread_cond_wait(&b->moved, &b->m);
}
static void *thread_main(void *p) {
  threaded *b = p;
  pthread_mutex_lock(&b->m);
  b->out = b->body(b->t, b->args);
  b->running = false;
  pthread_cond_broadcast(&b->moved);
  pthread_mutex_unlock(&b->m);
  return NULL;
}
static step thread_run(task *t, void *frame) {
  threaded *b = frame;
  if (!b->started) pthread_mutex_init(&b->m, NULL), pthread_cond_init(&b->moved, NULL);
  pthread_mutex_lock(&b->m);
  b->out = PAUSED;
  if (!b->started) {
    b->started = b->running = true, b->t = t;
    CHECK(!pthread_create(&b->thread, NULL, thread_main, b));
    while (b->running) pthread_cond_wait(&b->moved, &b->m);
  } else pass(b, true);
  pthread_mutex_unlock(&b->m);
  if (b->out != PAUSED) pthread_join(b->thread, NULL), pthread_mutex_destroy(&b->m), pthread_cond_destroy(&b->moved);
  return b->out;
}
// `await` in this lowering: ask again each time the baton comes back.
#define AWAIT(t, call) ({ step s_; while ((s_ = (call)) == PAUSED) pass((threaded *)(t)->frame, false); s_; })

static void *spawn_thread(task *t, nursery *n, step (*body)(task *, void *), size_t args) {
  threaded *b = spawn(t, n, thread_run, sizeof *b + args);
  b->body = body;
  return b->args;
}
static step sleep_thread(task *t, uint64_t due) {
  pausing w = {0};
  return AWAIT(t, sleep_until(t, &w, due));
}

static step produce_thread(task *t, void *args) {
  produce_f *f = args;
  step s = DONE;
  for (int i = 0; i < f->n; i++) {
    if ((s = sleep_thread(t, now() + MS((f->id * 7 + i * 5) % 11))) == GONE) break;
    note(f->id, 1, i);
    if (f->id == 1 && i == now_with.bad) {
      nursery_fail(t->in, NET_FAILED);
      break;
    }
    if ((s = AWAIT(t, send(t, f->c, f->id * 100 + i))) == GONE) break;
    note(f->id, 2, i);
  }
  hang_up(f->c);
  note(f->id, 3, s);
  return s;
}
static step consume_thread(task *t, void *args) {
  consume_f *f = args;
  long *n = &f->s->busy;
  step s;
  for (;;) {
    recv_f got;
    if ((s = AWAIT(t, recv(t, &got, f->c))) == GONE || !got.some) break;
    if ((s = sleep_thread(t, now() + MS(got.value % 4))) == GONE) break;
    *n += got.value;
    note(f->id, 4, got.value);
  }
  f->s->closed++;
  note(f->id, 5, s);
  return s;
}
static step finish_thread(task *t) {
  scope shield;
  step cut = sleep_thread(t, now() + MS(30));
  enter(t, &shield, PLANT != 4); // the planted bug: cleanup that is cancelled
  step s = sleep_thread(t, now() + MS(2));
  leave(t, &shield);
  note(9, 6, s);
  return cut;
}
static step all_thread(task *t, void *args) {
  all_f *f = args;
  nursery_open(t, &f->n, MS(now_with.limit));
  start(t, f, true);
  finish_thread(t);
  AWAIT(t, nursery_join(t, &f->n));
  note(0, 7, f->n.error);
  return DONE;
}

static void start(task *t, all_f *f, bool threads) {
  f->c.senders = 3;
  for (int i = 0; i < 3; i++) {
    produce_f *p = threads ? spawn_thread(t, &f->n, produce_thread, sizeof *p) : spawn(t, &f->n, produce, sizeof *p);
    p->id = i + 1, p->n = now_with.n, p->c = &f->c;
  }
  for (int i = 0; i < 2; i++) {
    consume_f *c = threads ? spawn_thread(t, &f->n, consume_thread, sizeof *c) : spawn(t, &f->n, consume, sizeof *c);
    c->id = i + 4, c->c = &f->c, c->s = &f->s[i];
  }
}

// ---- both, and the comparison

typedef struct { uint64_t trace, ended; long events, busy, closed, error; } outcome;
static outcome once(uint32_t seed, bool threads) {
  union { all_f f; threaded b; char room[sizeof(threaded) + sizeof(all_f)]; } *u = calloc(1, sizeof *u);
  all_f *f = threads ? (all_f *)u->b.args : &u->f;
  simulated = true, virtual_ns = 0, schedule = seed, trace = 0xcbf29ce484222325u, events = 0;
  if (threads) u->b.body = all_thread;
  run(threads ? thread_run : all, sizeof *u, u);
  outcome o = {trace, virtual_ns, events, f->s[0].busy + f->s[1].busy, f->s[0].closed + f->s[1].closed, f->n.error};
  free(u);
  CHECK(o.closed == 2 && live_blocks == 0);
  return o;
}

int main(int count, char **args) {
  uint32_t seeds = (uint32_t)(count > 1 ? atoi(args[1]) : 20) * 100;
  long all_events = 0;
  uint64_t first = 0;
  uint32_t orders = 0;
  for (uint32_t seed = 0; seed < seeds; seed++) {
    now_with = (numbers){.limit = (int)(seed % 7 ? seed * 13 % 90 + 1 : 1000), .bad = (int)(seed % 5 ? 99 : seed % 6), .n = (int)(seed % 8)};
    outcome a = once(seed, false), b = once(seed, true);
    if (memcmp(&a, &b, sizeof a)) return printf("seed %u: %ld events and error %ld against %ld and %ld\n", seed, a.events, a.error, b.events, b.error), 1;
    all_events += a.events;
    *(a.error == TIMED_OUT ? &cancelled_runs : a.error ? &failed_runs : &good_runs) += 1;
    // The same numbers in another order must give another trace now and then, or the seed does nothing.
    if (seed % 100 == 1) {
      first = a.trace;
      for (uint32_t k = 1; k < 20; k++) orders += once(seed + k * 100000, false).trace != first;
    }
  }
  printf("%u seeds, %ld events, the same trace both ways: %ld ended well, %ld failed, %ld timed out\n", seeds, all_events, good_runs, failed_runs, cancelled_runs);
  printf("of %u repeats with another order, %u gave another trace\n", seeds / 100 * 19, orders);
}
