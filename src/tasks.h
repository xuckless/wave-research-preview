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
#ifdef WAVE_ACROSS
#include <sched.h>
#endif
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
#ifdef WAVE_STAYS
typedef struct wave_side wave_side;
#endif

#ifdef WAVE_ACROSS
// Several threads have tasks. Each touches only its own, and what crosses over is a note for the other's inbox. A channel
// or signal has a lock of its own, which is held for a few steps and never while something is dropped or waited for.
/// Zero is a lock that is free, so that a signal can be all zero bytes. A pthread mutex on macOS cannot.
typedef _Atomic int wave_lock;
static void wave_take_lock(wave_lock *l) {
  for (int tries = 0; atomic_exchange_explicit(l, 1, memory_order_acquire); tries++) {
    while (atomic_load_explicit(l, memory_order_relaxed)) if (++tries > 100) sched_yield();
  }
}
static void wave_let_go(wave_lock *l) { atomic_store_explicit(l, 0, memory_order_release); }
#define WAVE_LOCK(O) wave_take_lock(&(O)->lock)
#define WAVE_UNLOCK(O) wave_let_go(&(O)->lock)

typedef struct wave_note { struct wave_note *next; void (*act)(wave_tasks *, struct wave_note *); } wave_note;
/// The tasks of this thread, if it has any: a hand of a plain `par for` has none.
static _Thread_local wave_tasks *wave_here;
#else
#define WAVE_LOCK(O) ((void)0)
#define WAVE_UNLOCK(O) ((void)0)
#endif

/// After so many turns the runtime looks at timers and io.
enum { TURNS = 64 };
#define WAVE_CLEANUP_TIME 5000000000

typedef enum { NO_TIMER, SLEEP, WITHIN, CLEANUP,
#ifdef WAVE_AWAY
  PLACE,                    // work waits for a helper no longer than this
#endif
#ifdef WAVE_PROC
  WISH,                     // a test made up that the program is asked to end
#endif
} wave_timer_kind;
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
#ifdef WAVE_STAYS
  struct wave_stay *stay; // the innermost isolate whose work this is, see stay.h
  wave_side *side;        // of the thread while the task goes on in there, and of the work while it waits
  uint64_t waits;         // how often others had their turn meanwhile
#endif
  uint64_t id;
  wave_at at;
  bool begun;             // it had a turn
  bool gone;              // what was just called was cut off, so there is no result, and the caller ends too
} __attribute__((aligned(16)));

typedef struct { wave_wait *first, *last; } wave_queue;
typedef struct wave_channel wave_channel;

/// What a task can wait for, and how a cancelled one gets out of it. A nursery's tasks must end first.
#ifdef WAVE_NET
/// LEAVES_LINE: only a call that no helper thread has begun yet. ASKS: the driver is asked, and its answer is waited for.
/// ENDS_WORK: whoever does it throws it away.
typedef enum { IN_SLEEP, IN_SIGNAL, IN_RECV, IN_RESERVE, IN_DRAIN, IN_JOIN, IN_PLACE, IN_C, IN_FILE, IN_LISTEN, IN_CONNECT, IN_ACCEPT, IN_READ, IN_READ_ALL, IN_WRITE, IN_FINISH,
#ifdef WAVE_ACROSS
  IN_PARTS,
#endif
#ifdef WAVE_PROC
  IN_START, IN_PIECE, IN_END, IN_STOP, IN_RUN, IN_ASKED,
#endif
#ifdef WAVE_AWAY
  IN_WORK,
#endif
} wave_wait_kind;
#ifdef WAVE_ACROSS
/// TELLS: the other threads of a loop are told, and it waits until they have ended.
static const struct { const char *name; enum { LEAVES_HEAP, LEAVES_QUEUE, STAYS, LEAVES_LINE, ASKS, ENDS_WORK, TELLS } cancel; } wave_waits[] = {
  [IN_PARTS] = {"an `await par for` for its items on other threads", TELLS},
#else
static const struct { const char *name; enum { LEAVES_HEAP, LEAVES_QUEUE, STAYS, LEAVES_LINE, ASKS, ENDS_WORK } cancel; } wave_waits[] = {
#endif
  [IN_C] = {"a call into C", LEAVES_LINE},
  [IN_FILE] = {"a call of `fs`", LEAVES_LINE},
#ifdef WAVE_AWAY
  [IN_WORK] = {"`isolate.run`", ENDS_WORK},
#endif
  [IN_LISTEN] = {"`net.listen`", ASKS},
  [IN_CONNECT] = {"`net.connect`", ASKS},
  [IN_ACCEPT] = {"`net.accept`", ASKS},
  [IN_READ] = {"`net.read`", ASKS},
  [IN_READ_ALL] = {"`net.read_all`", ASKS},
  [IN_WRITE] = {"`net.write`", ASKS},
  [IN_FINISH] = {"`net.finish`", ASKS},
#ifdef WAVE_PROC
  [IN_START] = {"`proc.start`", ASKS},
  [IN_PIECE] = {"`proc.read`", ASKS},
  [IN_END] = {"`proc.wait`", ASKS},
  [IN_STOP] = {"`proc.stop`", ASKS},
  [IN_RUN] = {"`proc.run`", ASKS},
  [IN_ASKED] = {"`proc.asked`", ASKS},
#endif
#else
typedef enum { IN_SLEEP, IN_SIGNAL, IN_RECV, IN_RESERVE, IN_DRAIN, IN_JOIN, IN_PLACE } wave_wait_kind;
static const struct { const char *name; enum { LEAVES_HEAP, LEAVES_QUEUE, STAYS } cancel; } wave_waits[] = {
#endif
  [IN_SLEEP] = {"`clock.sleep`", LEAVES_HEAP},
  [IN_SIGNAL] = {"`wait`", LEAVES_QUEUE},
  [IN_RECV] = {"`recv`", LEAVES_QUEUE},
  [IN_RESERVE] = {"`reserve`", LEAVES_QUEUE},
  [IN_DRAIN] = {"`drain`", STAYS},
  [IN_JOIN] = {"a nursery for its tasks", STAYS},
  // Every spawned task starts, so its `spawn` waits for a place under any cancel.
  [IN_PLACE] = {"`spawn` for a place in a nursery", STAYS},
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
#ifdef WAVE_ACROSS
  /// Whoever has it changes `state`, `queue` and what `into` leads to, as long as the wait is in a queue. Once it was
  /// served there, the note is on its way to the task, and only its own thread touches the rest.
  /// A cancel may still follow this then: the task holds its end of the channel, or the signal, at least until it runs
  /// again, so what the lock lies in cannot be gone.
  wave_lock *lock;
  wave_note note;
#endif
};

typedef struct wave_segment { struct wave_segment *next; size_t bytes; _Alignas(16) char slots[]; } wave_segment;
typedef struct nursery {
  scope s;                  // comes first, so a scope of this kind is one
  enum { OPEN, FAILED, TIMED_OUT } end;
  wave_timer timer;         // WITHIN, and CLEANUP once it is cancelled
  wave_wait *block;         // what the block waits for here: a place (IN_PLACE), or the end of the tasks (IN_JOIN)
  size_t room;              // for what a task keeps
  int64_t slots;
  task *free;               // slots that no task has. Of a nursery of a fixed size, these are its places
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
  struct wave_home *home;   // where calls come back to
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
#ifdef WAVE_ACROSS
  int number;               // of the thread. The main task is on number 0
  _Atomic(wave_note *) inbox; // the last note that came is the first
  /// RESTS: nothing of its own can wake it, neither a timer nor io.
  _Atomic int asleep;
  /// Threads of C that are about to ring here. Until they have, this stays.
  _Atomic int rings;
  /// Hands of loops on other threads. Their nursery stays open, and its owner never runs.
  scope kept;
  task keeper;
  nursery visits;
#endif
  task *runs;
#ifdef WAVE_STAYS
  jmp_buf *landing;         // of `wave_drive`
#endif
  scope top;
  task main;
  wave_baton own, *idle;
#ifdef WAVE_IO
  wave_io io;
#endif
#ifdef WAVE_NET
  wave_loop loop;
#endif
#ifdef WAVE_PROC
  wave_queue wishers;       // who waits until the program is asked to end
#endif
};

// ---- turns

#ifdef WAVE_STAYS
/// What lies outside of the heap of an isolate and goes with it.
typedef struct {
  enum {
#ifdef WAVE_NET
    A_SOCKET,
#endif
    A_FILE, AN_APPENDED,
#ifdef WAVE_PROC
    A_CHILD,
#endif
    A_TEXT, SOME_NAMES
  } kind;
  union { int socket, appended; wave_source file; struct wave_child *child; string text; wave_names names; };
} wave_thing;
static void wave_thing_in(task *t, wave_thing g);
static void wave_thing_gone(struct wave_stay *s, wave_thing g);
static void wave_file_read(task *t, wave_source was, const wave_source *is);
static void wave_step_out(task *t);
static void wave_step_in(task *t);
static task *wave_landed(wave_tasks *x);
static void wave_turn_ends(task *t);
static void wave_turn_begins(task *t);
static string wave_taken_in(task *t, string text);
static wave_names wave_names_taken_in(task *t, wave_names names);
static int64_t wave_most_of(const task *t, int64_t most);
static void wave_most_was(int64_t most, int64_t wanted);
#endif

static uint64_t wave_now(const wave_tasks *x) {
  // What C calls has no tasks around it.
  if (x && x->clock == VIRTUAL) return x->now;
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

#ifdef WAVE_ACROSS
enum { AWAKE, SLEEPS, RESTS };
/// The threads that have tasks. When none is awake nothing can go on.
static struct {
  pthread_mutex_t lock;
  int awake, count;
  wave_tasks *all[MOST_HELPERS + 1];
} wave_threads = {.lock = PTHREAD_MUTEX_INITIALIZER, .awake = 1, .count = 1};

/// How many hooks have a state with an end of a channel. C may call their handlers from threads that nobody knows.
static _Atomic int wave_outside;

/// Simulated time has no driver, and looks by itself.
static void wave_ring(wave_tasks *x) { if (x->clock == REAL) ratev_driver_notify(x->io.driver); }

/// Whoever goes to sleep says so and then looks at its inbox. Whoever writes to it puts the note there and then looks
/// whether it sleeps. All four are seq_cst, so at least one of the two sees what the other did. With anything less both may
/// miss it, and the note lies there while its reader sleeps. No sanitizer finds that; tests/c/across.py does.
static void wave_send(wave_tasks *to, wave_note *n) {
  // The note may be all that the program waits for before it ends.
  bool foreign = !wave_here;
  if (foreign) atomic_fetch_add(&to->rings, 1);
  wave_note *first = atomic_load(&to->inbox);
  do n->next = first; while (!atomic_compare_exchange_weak(&to->inbox, &first, n));
  int asleep = atomic_load(&to->asleep);
  if (asleep == RESTS) {
    // It counts as awake from now on, before this thread can rest.
    pthread_mutex_lock(&wave_threads.lock);
    if (atomic_load(&to->asleep) == RESTS) atomic_store(&to->asleep, AWAKE), wave_threads.awake++;
    pthread_mutex_unlock(&wave_threads.lock);
  }
  if (asleep != AWAKE) wave_ring(to);
  if (foreign) atomic_fetch_sub(&to->rings, 1);
}
/// Does what the notes say, the oldest first. Says whether there were any.
static bool wave_read_notes(wave_tasks *x) {
  if (!atomic_load_explicit(&x->inbox, memory_order_relaxed)) return false;
  wave_note *last = atomic_exchange(&x->inbox, NULL), *first = NULL;
  for (wave_note *n = last, *next; n; n = next) next = n->next, n->next = first, first = n;
  // What it lies in may be gone once it was acted upon.
  for (wave_note *n = first, *next; n; n = next) next = n->next, n->act(x, n);
  return true;
}
/// Whose number stands with a sender that is made here.
static uint64_t wave_who(void);
static void wave_threads_close(void);
static void wave_parts_cancel(wave_wait *w);
static void wave_visits_open(wave_tasks *x);
static bool wave_is_alone(const task *t);
#endif
#ifdef WAVE_IO
static void wave_io_look(wave_tasks *x, int64_t patience);
static void wave_io_open(wave_tasks *x);
static void wave_io_close(wave_tasks *x);
static void wave_io_for_another(wave_tasks *x);
static void wave_call_leaves(wave_wait *w);
#ifdef WAVE_AWAY
static void wave_away_leaves(wave_wait *w);
static void wave_away_waited(wave_wait *w);
#endif

#endif
#ifdef WAVE_NET
static bool wave_try_all(wave_tasks *x);
static void wave_net_call_back(wave_wait *w);
#ifdef WAVE_PROC
static void wave_wishes_settle(wave_tasks *x);
static void wave_wish_heard(int result);
static void wave_wishes_close(void);
#endif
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
#ifdef WAVE_PROC
  wave_wishes_settle(x);
#endif
  wave_fire_due(x);
}
static void wave_look(wave_tasks *x) { wave_look_for(x, 0); }

/// No task is ready, so only the world outside can go on. This is the one place where that is waited for: for as long as
/// until the next timer. `io.out` counts what else can wake a task.
static void wave_idle(wave_tasks *x) {
  // What the network of a test can do takes no time.
  if (wave_on_loop(x) && wave_try_all(x)) return wave_fire_due(x);
#ifdef WAVE_ACROSS
  if (wave_read_notes(x)) return;
  bool rests = !x->timers.len && !x->io.out && !atomic_load(&wave_outside);
  if (rests) pthread_mutex_lock(&wave_threads.lock);
  // See `wave_send`.
  atomic_store(&x->asleep, rests ? RESTS : SLEEPS);
  bool more = atomic_load(&x->inbox);
  if (more) atomic_store(&x->asleep, AWAKE);
  else if (rests && !--wave_threads.awake) wave_deadlock(wave_threads.all[0]);
  if (rests) pthread_mutex_unlock(&wave_threads.lock);
  if (more) return;
#else
  if (!x->timers.len && !x->io.out) wave_deadlock(x);
#endif
  // Whoever reads what this program prints may be the one that is waited for.
  wave_flush();
  int64_t patience = -1;
  if (x->timers.len) {
    uint64_t due = x->timers.data[0]->due, now = wave_now(x);
    if (x->clock == VIRTUAL) x->now = due;
    patience = due <= now ? 0 : due - now > INT64_MAX ? INT64_MAX : (int64_t)(due - now);
  }
  // Threads of C and signals keep real time also then.
  if (x->clock == VIRTUAL && patience < 0) nanosleep(&(struct timespec){0, 1000000}, NULL);
  wave_look_for(x, patience);
#ifdef WAVE_ACROSS
  if (rests) {
    pthread_mutex_lock(&wave_threads.lock);
    if (atomic_load(&x->asleep) == RESTS) wave_threads.awake++;
    atomic_store(&x->asleep, AWAKE);
    pthread_mutex_unlock(&wave_threads.lock);
  } else atomic_store(&x->asleep, AWAKE);
#endif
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
#ifdef WAVE_ACROSS
  wave_read_notes(x);
#endif
  if (x->turns >= TURNS) wave_look(x);
  while (!x->first) wave_idle(x);
  x->turns++;
  task **at = &x->first, *before = NULL;
  for (int64_t skip = wave_draw(x, x->ready); skip; skip--) before = *at, at = &before->after;
  task *t = *at;
  if (!(*at = t->after)) x->last = before;
  x->ready--;
  t->begun = true;
  return x->runs = t;
}
#ifdef WAVE_STAYS
/// The same for `t`, which has paused.
static task *wave_next_after(task *t) {
  if (t->stay) wave_turn_ends(t);
  t->waits++;
  return wave_next(t->x);
}
static void wave_goes_on(task *t) { if (t->stay) wave_turn_begins(t); }
#else
#define wave_next_after(T) wave_next((T)->x)
#define wave_goes_on(T) ((void)0)
#endif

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

#ifdef WAVE_ACROSS
static void wave_served(wave_tasks *x, wave_note *n) {
  task *t = ((wave_wait *)((char *)n - offsetof(wave_wait, note)))->who;
  (void)x;
  t->wait = NULL;
  wave_ready(t);
}
#endif
/// Ends a wait. The task goes to the end of the queue.
static void wave_over(wave_wait *w, int state) {
  w->state = state;
#ifdef WAVE_ACROSS
  // After the note is sent, the frame that this wait lies in may be gone.
  if (w->who->x != wave_here) return w->note.act = wave_served, wave_send(w->who->x, &w->note);
#endif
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
/// The wait of `w` begins, in a queue. From here on whoever serves the queue may end it.
#ifdef WAVE_ACROSS
#define WAVE_LOCK_OF(O) (&(O)->lock)
static void wave_queue_up(wave_queue *q, wave_wait *w, wave_lock *lock) {
  w->lock = lock;
#else
#define WAVE_LOCK_OF(O) 0
static void wave_queue_up(wave_queue *q, wave_wait *w, int lock) {
  (void)lock;
#endif
  wave_enqueue(q, w);
  wave_pause(w);
}
/// It need not wait. That is a turn too, so that a task which never waits lets the others go on now and then.
static step wave_at_once(wave_wait *w, int state) {
  wave_tasks *x = w->who->x;
  w->state = state;
  if (++x->turns < TURNS) return DONE;
  wave_look(x);
#ifdef WAVE_ACROSS
  wave_read_notes(x);
  // A turn is no use to hands that have no item yet.
  if (wave_is_alone(w->who)) return DONE;
#endif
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
typedef struct {
  wave_queue waiting;
  bool notified;
#ifdef WAVE_ACROSS
  wave_lock lock;
#endif
} wave_signal;

static void wave_notify(wave_signal *s) {
  WAVE_SHARED;
  WAVE_LOCK(s);
  if (!wave_serve(&s->waiting, HAPPENED)) s->notified = true;
  WAVE_UNLOCK(s);
}
static step wave_wait_for(task *t, wave_wait *w, wave_signal *s, wave_at at) {
  if (!wave_begins(t, w, IN_SIGNAL, at)) return GONE;
  WAVE_LOCK(s);
  bool waits = !s->notified;
  s->notified = false;
  if (waits) wave_queue_up(&s->waiting, w, WAVE_LOCK_OF(s));
  WAVE_UNLOCK(s);
  return waits ? PAUSED : wave_at_once(w, HAPPENED);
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
#ifdef WAVE_ACROSS
      case LEAVES_QUEUE: {
        wave_take_lock(w->lock);
        bool waits = w->state == WAITING;
        if (waits) wave_dequeue(w);
        wave_let_go(w->lock);
        // Another thread served it, so it has happened, and the note is on its way.
        if (!waits) continue;
        break;
      }
      case TELLS: wave_parts_cancel(w); continue;
#else
      case LEAVES_QUEUE: wave_dequeue(w); break;
#endif
      case STAYS: continue;
#ifdef WAVE_IO
      case LEAVES_LINE: wave_call_leaves(w); continue;
#endif
#ifdef WAVE_AWAY
      case ENDS_WORK: wave_away_leaves(w); continue;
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
#ifdef WAVE_PROC
static void wave_wish_due(wave_timer *t);
#endif

static void wave_fire(wave_timer *t) {
  switch (t->kind) {
    case NO_TIMER: return;
#ifdef WAVE_AWAY
    case PLACE: wave_away_waited((wave_wait *)((char *)t - offsetof(wave_wait, timer))); return;
#endif
#ifdef WAVE_PROC
    case WISH: wave_wish_due(t); return;
#endif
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
static void wave_within(nursery *n, int64_t time) {
  task *t = n->s.owner;
  WAVE_OUTSIDE(t);
  wave_timer_set(t->x, &n->timer, WITHIN, wave_later(t->x, time));
  WAVE_INSIDE(t);
}

/// `count` slots from `at` on, each a task and behind it its room. The first of them is taken first.
static void wave_add_slots(nursery *n, char *at, int64_t count) {
  while (count--) {
    task *t = (task *)(at + (size_t)count * (sizeof(task) + n->room));
    t->next = n->free;
    n->free = t;
    WAVE_HIDE(t + 1, n->room);
  }
}
__attribute__((noinline)) static void wave_more_slots(nursery *n) {
  int64_t count = n->slots < 8 ? 8 : n->slots < 1024 ? n->slots : 1024;
  size_t bytes = sizeof(wave_segment) + wave_bytes(count, sizeof(task) + n->room);
  wave_segment *g = wave_alloc(1, bytes);
  g->next = n->segments, g->bytes = bytes;
  n->segments = g;
  n->slots += count;
  wave_add_slots(n, g->slots, count);
}
#ifdef WAVE_ACROSS
/// Of the thread, and among its tasks.
#define WAVE_TASK_ID(X) ((uint64_t)(X)->number << 48 | ++(X)->spawned)
#else
#define WAVE_TASK_ID(X) ++(X)->spawned
#endif
/// Starts a task in the slot `c`, at the end of the queue, also in a nursery that is cancelled. The caller fills in what
/// it takes along.
static void *wave_spawn_in(task *t, nursery *n, task *c, step (*run)(task *, void *), wave_at at) {
  WAVE_REVEAL(c + 1, n->room);
  *c = (task){.x = t->x, .run = run, .frame = c + 1, .scope = &n->s, .in = n, .prev = n->s.last, .id = WAVE_TASK_ID(t->x), .at = at};
  if (c->prev) c->prev->next = c; else n->s.first = c;
  n->s.last = c;
  wave_ready(c);
  return c->frame;
}
/// The same in a nursery that grows.
static void *wave_spawn(task *t, nursery *n, step (*run)(task *, void *), wave_at at) {
  if (!n->free) wave_more_slots(n);
  task *c = n->free;
  n->free = c->next;
  return wave_spawn_in(t, n, c, run, at);
}
/// A place in a nursery of a fixed size: `w->into` is the slot of the next task from here on. Only the block of the
/// nursery asks, since no task can name it. It is a turn also where it need not wait. No cancel calls it off, so the task
/// is started in any case, and the caller ends after that.
static step wave_take_place(task *t, wave_wait *w, nursery *n, wave_at at) {
  wave_begins(t, w, IN_PLACE, at);
  task *c = n->free;
  if (c) return n->free = c->next, w->into = c, wave_at_once(w, HAPPENED);
  n->block = w;
  return wave_pause(w);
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
  // All slots are free now. Those of a fixed size lie in a frame that is used again.
  for (task *c = n->free; c; c = c->next) WAVE_REVEAL(c + 1, n->room);
  for (wave_segment *g = n->segments, *next; g; g = next) next = g->next, wave_free(g, 1, g->bytes);
  return n->end == OPEN && n->s.cancelled ? CALLED_OFF : HAPPENED;
}
/// The end of the block, however it ended. DONE leaves in `end` whether the nursery failed.
static step wave_join(task *t, wave_wait *w, nursery *n, wave_at at) {
  wave_begins(t, w, IN_JOIN, at);
  if (n->s.first) return n->block = w, wave_pause(w);
  int state = wave_nursery_over(n);
  return state == CALLED_OFF ? GONE : wave_at_once(w, state);
}
/// Whoever ran a task calls this once it has ended, and does not touch it again.
static void wave_ended(task *t) {
  nursery *n = t->in;
  if (t->prev) t->prev->next = t->next; else n->s.first = t->next;
  if (t->next) t->next->prev = t->prev; else n->s.last = t->prev;
  WAVE_HIDE(t + 1, n->room);
  wave_wait *w = n->block;
  // The place passes on to the `spawn` that waits for it.
  if (w && w->kind == IN_PLACE) {
    n->block = NULL, w->into = t;
    wave_over(w, HAPPENED);
    return;
  }
  t->next = n->free, n->free = t;
  if (!n->s.first && w) wave_over(w, wave_nursery_over(n));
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
  bool emptied;             // what was left in it is being dropped, so it lasts until that is done
#ifdef WAVE_ACROSS
  wave_lock lock;
#endif
  _Alignas(16) uint8_t items[];
};
/// The two ends as a program has them.
typedef wave_sender *wave_tx;
typedef wave_channel *wave_rx;
/// Room for one item. One that was given away by `put` is zero.
typedef struct { wave_channel *in; } wave_slot;

#ifdef WAVE_ACROSS
#define WAVE_WHO(C) wave_who()
#else
#define WAVE_WHO(C) ((C)->x ? (C)->x->runs->id : NOBODY)
#endif
static wave_sender *wave_sender_new(wave_channel *c) {
  // Before the lock, which a trap would not give back.
  wave_sender *s = wave_alloc(1, sizeof *s);
  WAVE_SHARED;
  WAVE_LOCK(c);
  *s = (wave_sender){.to = c, .prev = c->last, .holder = WAVE_WHO(c)};
  if (c->last) c->last->next = s; else c->first = s;
  c->last = s;
  WAVE_UNLOCK(c);
  return s;
}
static wave_channel *wave_channel_new(task *t, int64_t cap, size_t size, void (*drop)(void *), void (*hold)(void *, uint64_t), wave_sender **sender, wave_at at) {
  if (UNLIKELY(cap < 1)) wave_trap(at, "a channel has room for at least one item, not for %lld", (long long)cap);
  size_t bytes = wave_bytes(cap, size);
  if (UNLIKELY(__builtin_add_overflow(bytes, sizeof(wave_channel), &bytes))) wave_trap(0, "out of memory");
  wave_channel *c = wave_alloc(1, bytes);
  *c = (wave_channel){.x = t ? t->x : NULL, .size = size, .cap = cap, .drop = drop, .hold = hold};
  *sender = wave_sender_new(c);
  return c;
}
static wave_sender *wave_sender_copy(const wave_sender *of) { return wave_sender_new(of->to); }
#ifdef WAVE_ACROSS
/// Only a deadlock reads it, when every thread has come to rest.
static void wave_sender_hold(wave_sender *s, uint64_t holder) { if (s) __atomic_store_n(&s->holder, holder, __ATOMIC_RELAXED); }
#else
static void wave_sender_hold(wave_sender *s, uint64_t holder) { WAVE_SHARED; if (s) s->holder = holder; }
#endif
/// The task whose captures begin at `frame`, as the holder of what moved there.
static uint64_t wave_task_of(const void *frame) { return ((const task *)frame - 1)->id; }

static bool wave_channel_ends(const wave_channel *c) { return !c->first && c->state == SHUT && !c->emptied; }
static void wave_channel_free(wave_channel *c) { wave_free(c, 1, sizeof *c + (size_t)c->cap * c->size); }
static void wave_sender_drop(wave_sender *s) {
  WAVE_SHARED;
  if (!s) return;
  wave_channel *c = s->to;
  WAVE_LOCK(c);
  if (s->prev) s->prev->next = s->next; else c->first = s->next;
  if (s->next) s->next->prev = s->prev; else c->last = s->prev;
  if (!c->first && c->state == TAKES) while (wave_serve(&c->receivers, REFUSED));
  bool ends = wave_channel_ends(c);
  WAVE_UNLOCK(c);
  wave_free(s, 1, sizeof *s);
  if (ends) wave_channel_free(c);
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
  WAVE_LOCK(c);
  bool open = c->state == TAKES, waits = open && c->len + c->reserved >= c->cap;
  if (waits) wave_queue_up(&c->reservers, w, WAVE_LOCK_OF(c));
  else if (open) c->reserved++;
  WAVE_UNLOCK(c);
  return waits ? PAUSED : wave_at_once(w, open ? HAPPENED : REFUSED);
}
static void wave_slot_drop(wave_slot *s) {
  wave_channel *c = s->in;
  if (!c) return;
  WAVE_LOCK(c);
  c->reserved--;
  wave_room(c);
  WAVE_UNLOCK(c);
  s->in = NULL;
}
/// Puts an item in the room that was reserved for it. Says whether nobody will ever take it, so that it is to be dropped.
static bool wave_put_in(wave_channel *c, void *item) {
  wave_wait *w = c->state == TAKES ? c->receivers.first : NULL;
  bool lost = c->state == SHUT;
  // Once it is served, its frame may be gone.
  if (w) wave_item_move(c, w->into, item, w->who->id), wave_serve(&c->receivers, HAPPENED);
  else if (!lost) wave_item_move(c, wave_item(c, c->len++), item, NOBODY);
  // The item took the room, unless it went on at once.
  c->reserved--;
  if (w || c->state != TAKES) wave_room(c);
  return lost;
}
static void wave_put(wave_slot *s, void *item) {
  wave_channel *c = s->in;
  void (*drop)(void *) = c->drop;
  WAVE_LOCK(c);
  bool lost = wave_put_in(c, item);
  WAVE_UNLOCK(c);
  if (lost) drop(item);
  s->in = NULL;
}
/// Never waits. The item is dropped if there is no room or no receiver.
static bool wave_offer(const wave_sender *s, void *item) {
  WAVE_SHARED;
  wave_channel *c = s->to;
  WAVE_LOCK(c);
  bool fits = c->state == TAKES && c->len + c->reserved < c->cap;
  if (fits) c->reserved++, wave_put_in(c, item);
  WAVE_UNLOCK(c);
  if (!fits) c->drop(item);
  return fits;
}

static bool wave_take_out(wave_channel *c, void *into) {
  if (!c->len) return false;
  wave_item_move(c, into, wave_item(c, 0), WAVE_WHO(c));
  c->start = (c->start + 1) % c->cap;
  c->len--;
  wave_room(c);
  return true;
}
/// Takes the oldest item, if there is one.
static bool wave_channel_take(wave_channel *c, void *into) {
  WAVE_LOCK(c);
  bool took = wave_take_out(c, into);
  WAVE_UNLOCK(c);
  return took;
}
/// Never waits. The variant of `channel.next` that it found.
static uint8_t wave_poll(wave_channel *c, void *into) {
  enum { ITEM, EMPTY, OVER };
  WAVE_SHARED;
  WAVE_LOCK(c);
  uint8_t found = wave_take_out(c, into) ? ITEM : c->first ? EMPTY : OVER;
  WAVE_UNLOCK(c);
  return found;
}
/// After DONE, `state` says HAPPENED, or REFUSED when every sender is gone and every item was taken.
static step wave_recv(task *t, wave_wait *w, wave_channel *c, void *into, wave_at at) {
  if (!wave_begins(t, w, IN_RECV, at)) return GONE;
  w->channel = c, w->into = into;
  WAVE_LOCK(c);
  bool took = wave_take_out(c, into), waits = !took && c->first;
  if (waits) wave_queue_up(&c->receivers, w, WAVE_LOCK_OF(c));
  WAVE_UNLOCK(c);
  return waits ? PAUSED : wave_at_once(w, took ? HAPPENED : REFUSED);
}
static void wave_channel_close(wave_channel *c) {
  c->state = DRAINS;
  while (wave_serve(&c->reservers, REFUSED));
}
/// Under a shield. After DONE the caller takes what is left with `wave_channel_take` and drops the receiver.
static step wave_drain(task *t, wave_wait *w, wave_channel *c, wave_at at) {
  wave_begins(t, w, IN_DRAIN, at);
  w->channel = c;
  WAVE_LOCK(c);
  wave_channel_close(c);
  bool waits = c->reserved;
  if (waits) wave_queue_up(&c->receivers, w, WAVE_LOCK_OF(c));
  WAVE_UNLOCK(c);
  return waits ? PAUSED : wave_at_once(w, HAPPENED);
}
static void wave_receiver_drop(wave_channel *c) {
  WAVE_SHARED;
  if (!c) return;
  WAVE_LOCK(c);
  wave_channel_close(c);
  c->state = SHUT, c->emptied = true;
  WAVE_UNLOCK(c);
  // An item may hold a sender of this same channel, or one that leads to the lock of another.
  for (; c->len; c->start = (c->start + 1) % c->cap, c->len--) c->drop(wave_item(c, 0));
  WAVE_LOCK(c);
  c->emptied = false;
  bool ends = wave_channel_ends(c);
  WAVE_UNLOCK(c);
  if (ends) wave_channel_free(c);
}

// ---- traps that list the tasks

static void wave_show_place(string *out, wave_at at) {
  if (WAVE_PATH(at) != wave_file) string_c(out, WAVE_PATH(at)), string_c(out, ":");
  show_int(out, WAVE_LINE(at)), string_c(out, ":"), show_int(out, WAVE_COL(at));
}
static void wave_show_task(string *out, uint64_t id) {
  if (!id) return string_c(out, "the main task");
  string_c(out, "task ");
#ifdef WAVE_ACROSS
  show_int(out, (int64_t)(id << 16 >> 16));
  if (id >> 48) string_c(out, " of thread "), show_int(out, (int64_t)(id >> 48));
#else
  show_int(out, (int64_t)id);
#endif
}
static void wave_list_more(string *to, const scope *top, bool owner) {
  string out = *to;
  for (task *t = owner ? NULL : top->owner; (t = wave_task_after(top, t, true));) {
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
  *to = out;
}
static string wave_list_tasks(const wave_tasks *x, const char *why) {
  string out = string_empty;
  string_c(&out, why);
  wave_list_more(&out, &x->top, true);
  return out;
}
COLD static void wave_deadlock(wave_tasks *x) {
  string why = wave_list_tasks(x, "deadlock: no task can go on, and nothing is left that could wake one");
#ifdef WAVE_ACROSS
  // The main task of any other thread only waits for the end.
  for (int i = 0; i < wave_threads.count && wave_threads.all[0]; i++) wave_list_more(&why, &wave_threads.all[i]->kept, false);
#endif
  wave_trap_text(x->main.wait->at, why);
}
COLD static void wave_overrun(nursery *n) { wave_trap_text(n->at, wave_list_tasks(n->s.owner->x, "this nursery was cancelled, and its cleanup took more than five seconds")); }

// ---- a thread for each task

/// Room for 10,000 calls of 25 KB. Only `--threads` has these, and a deeper `calls` fills them sooner.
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

WAVE_CODE(WAVE_BEGINS) static void *wave_baton_main(void *p) {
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
  task *t = w->who, *next = wave_next_after(t);
  if (next != t) {
    wave_baton *me = t->baton;
    me->state = WAITS;
    wave_resume(next);
    wave_holds(me);
  }
  wave_goes_on(t);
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
#ifdef WAVE_ACROSS
  /// The thread whose task made the closure. Only its tasks take the room: the items of an `await par for` may call one
  /// closure on several threads at once.
  wave_tasks *owner;
#endif
  /// Whoever makes a closure lends room for one call of it. HEAP: that one was taken.
  enum { HEAP, FREE, TAKEN } place;
  /// Whether a signature told whoever made this call that its frame may come from the heap.
  bool told;
} __attribute__((aligned(16)));

/// A frame may be 8 bytes long, and what stands before it wants to lie on a multiple of 16.
static size_t wave_box_bytes(const wave_code *code) { return sizeof(wave_box) + ((code->size + 15) & ~(size_t)15); }

static INLINE inline void wave_box_lend(wave_box *b, task *t) {
  b->place = FREE;
#ifdef WAVE_ACROSS
  b->owner = t->x;
#else
  (void)t;
#endif
}
/// A frame for `code`, which goes on as soon as the caller has filled it in and answered CALLS.
static void *wave_box_open(task *t, const wave_code *code, wave_box *lent, bool told) {
#ifdef WAVE_ACROSS
  // Who does not own it must not even look at what the owner changes.
  bool here = lent && lent->owner == t->x && lent->place == FREE;
#else
  bool here = lent && lent->place == FREE;
#endif
#ifdef WAVE_CHECKED
  if (!here && !told) wave_trap(0, "a mistake in `wave`: this call waits in a frame from the heap, and no signature says `alloc`");
#endif
  wave_box *b = here ? lent : wave_alloc(1, wave_box_bytes(code));
  // Field by field: a lent one keeps its owner, which other threads are reading.
  b->code = code, b->up = t->box, b->place = here ? TAKEN : HEAP, b->told = told;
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
  task *t = main;
#ifdef WAVE_STAYS
  jmp_buf landing;
  x->landing = &landing;
  if (_setjmp(landing)) t = wave_landed(x);
#endif
  for (;;) {
    wave_box *b = t->box;
    switch (b ? b->code->run(t, b + 1) : t->run(t, t->frame)) {
      case PAUSED: t = wave_next_after(t), wave_goes_on(t); break;
      case CALLS: break;
      case DONE: case GONE:
        if (b) { t->box = b->up; break; }
        if (t == main) return;
        wave_ended(t);
        t = wave_next(x), wave_goes_on(t);
    }
  }
}

// ---- the program

/// The thread that calls this becomes the main task, which is running already.
static task *wave_tasks_open(wave_tasks *x, int clock, uint64_t seed) {
#ifdef WAVE_ACROSS
  int number = x->number;
#endif
  *x = (wave_tasks){.clock = clock, .seed = seed, .turns = 1, .runs = &x->main};
#ifdef WAVE_ACROSS
  x->number = number;
#endif
  x->top = (scope){.kind = TOP, .owner = &x->main};
  if (clock == VIRTUAL) wave_simulated = &x->now;
  x->main = (task){.x = x, .scope = &x->top, .outer = &x->top, .baton = &x->own};
  x->own = (wave_baton){.state = HOLDS};
#ifndef WAVE_LIBRARY
  x->own.stack = wave_stack_end - GUARD;
#endif
  pthread_mutex_init(&x->own.lock, NULL);
  pthread_cond_init(&x->own.turn, NULL);
#ifdef WAVE_IO
  x->own.task = &x->main;
  wave_io_open(x);
#ifdef WAVE_ACROSS
  wave_here = x;
  wave_visits_open(x);
#endif
#endif
  return &x->main;
}
/// A test plays on simulated time. So does a program made to be checked, when WAVE_SEED says in which order: it then does
/// what `wave run --seed` does. No other program looks for that name.
static task *wave_tasks_begin(wave_tasks *x) {
#ifdef WAVE_ACROSS
  x->number = 0;
  wave_threads.all[0] = x;
#endif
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
#ifdef WAVE_ACROSS
  if (!x->number) {
    // Whoever holds this lock and sees the main task may ring everyone. From here on nobody does, and all may go.
    pthread_mutex_lock(&wave_threads.lock);
    wave_threads.all[0] = NULL;
    pthread_mutex_unlock(&wave_threads.lock);
#ifndef WAVE_LIBRARY
#ifndef WAVE_CHECKED
    // The program ends, and the system ends idle threads sooner than they do it one by one. One of them, or one of C, may
    // still look whether it has to ring this one, so nothing here is taken down.
    if (wave_threads.count > 1) return;
#endif
#endif
    wave_threads_close();
  }
  while (atomic_load(&x->rings)) sched_yield();
  // Offers that were withdrawn may still lie there.
  wave_read_notes(x);
  wave_nursery_over(&x->visits);
#endif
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
