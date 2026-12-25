// `await par for` on several threads, copied below io.h into programs that have one and run on real time.
//
// Every core gets a thread with a `wave_tasks` of its own: queue, timers and driver. The loop is a nursery on the thread of
// its caller. Some of its hands are tasks there, and the rest stand in a nursery on each other thread that takes part. All
// draw items from one counter. A `wave_part` is what the caller's thread and one other know of each other. What one wants of
// the other is a note in its inbox (tasks.h), so neither ever touches a task or nursery of the other:
//
//   offered    the other thread is to open a nursery for some hands
//   called     back: the caller was cancelled, or an item failed. Answered, so that nobody frees what is still to be read
//   failed     the first failure of the whole loop happened there, and its error lies with the caller
//   ended      all its hands have ended
//
// tests/c/across.py plays these notes through in every order.

typedef struct wave_across wave_across;
typedef enum { OFFER, ACCEPTED, WITHDRAWN } wave_offered;
typedef struct wave_part {
  wave_note offered, called, answered, failed, ended; // first of all, see `WAVE_PART`
  wave_across *of;
  wave_tasks *home, *there;
  /// A thread that is busy may come so late that no item is left. Then the caller takes the offer back, and that thread
  /// frees what it finds.
  _Atomic(wave_offered) offer;
  // Only at home.
  struct wave_part *next;
  bool was_called, has_answered, has_ended;
  // Only there.
  nursery *in;
  bool off;                 // called back before its hands began
} wave_part;
#define WAVE_PART(N, NOTE) ((wave_part *)((char *)(N) - offsetof(wave_part, NOTE)))

/// The loop, in the frame of its caller.
struct wave_across {
  /// Starts so many tasks that do items, in that nursery.
  void (*hire)(task *, nursery *, const void *env, int hands);
  const void *env;
  nursery *in;
  int64_t *next;            // the number of the next item
  wave_at at;
  size_t room;
  int hands;                // of each part
  _Atomic bool failed;
  wave_part *parts;         // that have not ended
  wave_wait wait;           // of the task that waits for them
};
/// Those two tasks: at home, one waits for all parts. There, one keeps the nursery of the hands.
typedef struct { bool waits; wave_across *of; } wave_waiter;
typedef struct { bool waits; wave_part *part; nursery in; wave_wait wait; } wave_visit;

typedef struct wave_guest {
  wave_tasks x;             // comes first
  wave_wait wait;
  wave_note stop;
  uint8_t *stack;
  pthread_t thread;
  /// REFUSED_DRIVER: the system had no driver for it, so it ended.
  _Atomic(enum { STARTS, READY, REFUSED_DRIVER }) start;
} wave_guest;

static uint64_t wave_who(void) { return wave_here ? wave_here->runs->id : NOBODY; }

// ---- at home

/// A part is over, or was taken back. The last one ends the wait.
static void wave_parts_end(wave_across *l) {
  if (!l->parts && l->wait.state == WAITING) wave_over(&l->wait, HAPPENED);
}
static void wave_part_ends(wave_part *p) {
  if (!p->has_ended || p->was_called != p->has_answered) return;
  wave_across *l = p->of;
  wave_part **at = &l->parts;
  while (*at != p) at = &(*at)->next;
  *at = p->next;
  wave_free(p, 1, sizeof *p);
  wave_parts_end(l);
}
static void wave_part_ended(wave_tasks *x, wave_note *n) {
  wave_part *p = WAVE_PART(n, ended);
  (void)x;
  p->has_ended = true;
  wave_part_ends(p);
}
static void wave_part_answered(wave_tasks *x, wave_note *n) {
  wave_part *p = WAVE_PART(n, answered);
  (void)x;
  p->has_answered = true;
  wave_part_ends(p);
}
static void wave_part_failed(wave_tasks *x, wave_note *n) {
  (void)x;
  wave_fail(WAVE_PART(n, failed)->of->in);
}

/// Takes back what no thread has accepted yet, and calls back the rest if it is told to.
static void wave_parts_back(wave_across *l, bool call) {
  for (wave_part **at = &l->parts, *p; (p = *at);) {
    wave_part *next = p->next;
    wave_offered offer = OFFER;
    if (atomic_compare_exchange_strong(&p->offer, &offer, WITHDRAWN)) {
      // From here on it belongs to the other thread.
      *at = next;
      continue;
    }
    if (call && !p->was_called) p->was_called = true, wave_send(p->there, &p->called);
    at = &p->next;
  }
  wave_parts_end(l);
}
static void wave_parts_cancel(wave_wait *w) { wave_parts_back((wave_across *)((char *)w - offsetof(wave_across, wait)), true); }

static step wave_wait_for_parts(task *t, void *frame) {
  wave_waiter *f = frame;
  if (f->waits || !f->of->parts) return DONE;
  f->waits = true;
  bool goes = wave_begins(t, &f->of->wait, IN_PARTS, f->of->at);
  wave_pause(&f->of->wait);
  // It was cancelled before its first turn.
  if (!goes) wave_parts_cancel(&f->of->wait);
  return PAUSED;
}

// ---- on another thread

static step wave_visits(task *t, void *frame) {
  wave_visit *f = frame;
  wave_part *p = f->part;
  if (!f->waits) {
    f->waits = true;
    wave_nursery_open(t, &f->in, p->of->room, p->of->at);
    p->in = &f->in;
    if (!p->off) p->of->hire(t, &f->in, p->of->env, p->of->hands);
    step s = wave_join(t, &f->wait, &f->in, p->of->at);
    if (s == PAUSED) return s;
  }
  p->in = NULL;
  wave_send(p->home, &p->ended);
  return DONE;
}
static void wave_part_offered(wave_tasks *x, wave_note *n) {
  wave_part *p = WAVE_PART(n, offered);
  wave_offered offer = OFFER;
  if (!atomic_compare_exchange_strong(&p->offer, &offer, ACCEPTED)) return wave_free(p, 1, sizeof *p);
  wave_visit *f = wave_spawn(&x->keeper, &x->visits, wave_visits, p->of->at);
  f->waits = false, f->part = p;
}
static void wave_part_called(wave_tasks *x, wave_note *n) {
  wave_part *p = WAVE_PART(n, called);
  (void)x;
  p->off = true;
  if (p->in) wave_fail(p->in);
  wave_send(p->home, &p->answered);
}

static void wave_visits_open(wave_tasks *x) {
  x->kept = (scope){.kind = TOP, .owner = &x->keeper};
  x->keeper = (task){.x = x, .scope = &x->kept, .outer = &x->kept};
  wave_nursery_open(&x->keeper, &x->visits, sizeof(wave_visit), 0);
}
/// The main task of another thread waits for the end of the program.
static void wave_guest_stop(wave_tasks *x, wave_note *n) {
  (void)n;
  wave_over(&((wave_guest *)x)->wait, HAPPENED);
}
static step wave_guest_main(task *t, void *frame) {
  wave_guest *g = frame;
  if (g->wait.state != NEW) return DONE;
  wave_begins(t, &g->wait, IN_JOIN, 0);
  return wave_pause(&g->wait);
}
static void *wave_guest_thread(void *p) {
  wave_guest *g = p;
#if !__has_feature(address_sanitizer)
  void *room = malloc(1 << 16);
  if (room) sigaltstack(&(stack_t){.ss_sp = room, .ss_size = 1 << 16}, 0);
#endif
  task *t = wave_tasks_open(&g->x, REAL, 0);
  if (g->x.io.driver < 0) atomic_store(&g->start, REFUSED_DRIVER);
  else {
    t->run = wave_guest_main, t->frame = g;
    atomic_store(&g->start, READY);
    wave_drive(t);
    wave_tasks_close(&g->x);
  }
  wave_thread_over();
#if !__has_feature(address_sanitizer)
  sigaltstack(&(stack_t){.ss_flags = SS_DISABLE}, 0);
  free(room);
#endif
  return NULL;
}

/// How many threads can share `count` items, this one among them. Starts those that are missing. When the system has no
/// more, fewer do. `all` is how many there are.
static int wave_threads_for(int64_t count, int *all) {
  static int most;
  pthread_mutex_lock(&wave_threads.lock);
  if (!most) {
    long cores = wave_cores();
    most = cores < 1 ? 1 : cores > MOST_HELPERS ? MOST_HELPERS + 1 : (int)cores;
    most = (int)WAVE_LEAST(most, wave_files(FOR_THREADS));
    // The first loop begins on the main thread, or in a task of it.
    wave_threads.all[0] = wave_here;
  }
  // All at once, since each needs a while to open its driver.
  int from = wave_threads.count, to = from;
  for (; to < most && to < count; to++) {
    uint8_t *stack = wave_stack_new();
    if (!stack) break;
    wave_guest *g = wave_alloc(1, sizeof *g);
    *g = (wave_guest){.x.number = to, .stack = stack, .stop.act = wave_guest_stop};
    pthread_attr_t how;
    pthread_attr_init(&how);
    pthread_attr_setstack(&how, stack + GUARD, WAVE_STACK - GUARD);
    bool runs = !pthread_create(&g->thread, &how, wave_guest_thread, g);
    pthread_attr_destroy(&how);
    if (!runs) { munmap(stack, WAVE_STACK), wave_free(g, 1, sizeof *g); break; }
    wave_threads.all[to] = &g->x;
  }
  for (int i = from; i < to; i++) {
    wave_guest *g = (wave_guest *)wave_threads.all[i];
    while (atomic_load(&g->start) == STARTS) sched_yield();
    if (atomic_load(&g->start) == REFUSED_DRIVER) {
      pthread_join(g->thread, NULL);
      munmap(g->stack, WAVE_STACK);
      wave_free(g, 1, sizeof *g);
      continue;
    }
    // Those which run have the first numbers. It waits for the lock before it can rest, and needs no number before.
    g->x.number = wave_threads.count++;
    wave_threads.all[g->x.number] = &g->x;
    wave_helper_ends[MOST_HELPERS + g->x.number - 1] = g->stack + GUARD;
    wave_threads.awake++;
  }
  // The system is not asked again for what it refused.
  if (wave_threads.count < most && wave_threads.count < count) most = wave_threads.count;
  int there = *all = wave_threads.count;
  pthread_mutex_unlock(&wave_threads.lock);
  return count < there ? (int)count : there;
}
/// The main task has ended, so every loop is over, and what still lies in an inbox are offers that were withdrawn.
static void wave_threads_close(void) {
  for (int i = 1; i < wave_threads.count; i++) wave_send(wave_threads.all[i], &((wave_guest *)wave_threads.all[i])->stop);
  // One that sent a note may still look whether it has to ring, so nothing is freed before all have ended.
  for (int i = 1; i < wave_threads.count; i++) pthread_join(((wave_guest *)wave_threads.all[i])->thread, NULL);
  for (int i = 1; i < wave_threads.count; i++) {
    wave_guest *g = (wave_guest *)wave_threads.all[i];
    wave_helper_ends[MOST_HELPERS + i - 1] = 0;
    munmap(g->stack, WAVE_STACK);
    wave_free(g, 1, sizeof *g);
  }
}

// ---- the loop

/// So many items may be under way on each thread: experiments/par/hands.out has what other numbers do. In simulated time
/// there are no more than SPEC.md promises, so that a test shows a program that counts on more. And
/// `wave_files` says how many all threads have together.
enum { HANDS = 16, PROMISED = 4 };

/// Shares `count` items out. `room` is what a hand keeps. The nursery has room for that and for a `wave_waiter`.
static void wave_share_out(task *t, wave_across *l, nursery *n, void (*hire)(task *, nursery *, const void *, int), const void *env, size_t room, int64_t *next, int64_t count, wave_at at) {
  *l = (wave_across){.hire = hire, .env = env, .in = n, .next = next, .at = at, .room = room, .hands = HANDS};
  // On simulated time one thread does it all, and always in the same way.
  if (t->x->clock == VIRTUAL) return hire(t, n, env, PROMISED);
  if (count < 1) return;
  int all, threads = wave_threads_for(count, &all);
  int64_t files = wave_files(FOR_ITEMS);
  if (files < HANDS * threads) l->hands = files < PROMISED ? PROMISED : (int)(files / threads);
  // One on each thread before any has two. So either all items are under way at once, or as many as there may be.
  int64_t each = (count + threads - 1) / threads;
  if (each < l->hands) l->hands = (int)each;
  if (threads > 1) {
    wave_waiter *w = wave_spawn(t, n, wave_wait_for_parts, at);
    *w = (wave_waiter){.of = l};
  }
  for (int i = 1; i < threads; i++) {
    wave_part *p = wave_alloc(1, sizeof *p);
    *p = (wave_part){.of = l, .home = t->x, .there = wave_threads.all[(t->x->number + i) % all], .next = l->parts,
      .offered.act = wave_part_offered, .called.act = wave_part_called, .answered.act = wave_part_answered, .failed.act = wave_part_failed, .ended.act = wave_part_ended};
    l->parts = p;
  }
  for (wave_part *p = l->parts, *more; p; p = more) more = p->next, wave_send(p->there, &p->offered);
  hire(t, n, env, l->hands);
}
/// Whether nobody waits for this thread while `t` keeps it: `t` has an item of a loop that other threads take part in, and
/// all else here is hands that have none yet, and those who wait for the end of that loop.
static bool wave_is_alone(const task *t) {
  const wave_tasks *x = t->x;
  const nursery *n = t->in;
  const scope *own = t->scope;
  // In a `defer` there is no other task.
  while (own->kind == SHIELD) own = own->up;
  if (!n || own != &n->s || !n->join) return false;
  // On another thread that is the task which keeps the hands, and on that of the caller the main task.
  const task *guest = x->visits.s.first;
  if (guest ? guest->next || n->s.owner != guest || n->s.up != &x->visits.s : n->s.owner != &x->main || n->s.up != &x->top) return false;
  bool shared = guest;
  for (const task *o = n->s.first; o; o = o->next) {
    if (o->run == wave_wait_for_parts) shared = true;
    else if (o != t && o->begun) return false;
  }
  return shared;
}
/// A hand has found no item left, so a thread that has not begun need not.
static void wave_none_left(task *t, wave_across *l) { if (t->in == l->in) wave_parts_back(l, false); }

/// An item failed. Says whether it was the first of all: then the caller stores its error, and drops it otherwise.
static bool wave_item_failed(task *t, wave_across *l) {
  bool first = !atomic_exchange(&l->failed, true);
  // No thread begins another item, though it may hear of this later.
  __atomic_store_n(l->next, INT64_MAX / 2, __ATOMIC_SEQ_CST);
  wave_fail(t->in);
  if (first && t->in != l->in) {
    wave_part *p = ((wave_visit *)((char *)t->in - offsetof(wave_visit, in)))->part;
    wave_send(p->home, &p->failed);
  }
  return first;
}
