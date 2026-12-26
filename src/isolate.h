// How a program goes into an isolate and out again, copied behind the rest of the runtime. The memory of one is in alloc.h.
//
// `Emit::isolated` writes the function that calls this. A trap jumps back into it, so it must not have returned, and whatever
// a thread keeps for itself between two calls must be from outside: `wave_printed` is changed for another meanwhile. No code of the runtime traps while it holds a lock.
#include <pthread.h>

// ---- time

/// When the first of the isolates of a thread has to end, or never. One for each thread that has had an isolate.
typedef struct wave_watched {
  _Atomic int64_t due;
#ifdef WAVE_AWAY
  _Atomic int64_t off; // when whatever it does then is thrown away
#endif
  struct wave_watched *next;
} wave_watched;
/// Those who are not late lose up to three quarters of their speed in a try, so rests are up to 64 times as long.
enum { TRY = 2000000, REST = 64 * TRY, LINGERS = 1000000000, SHORT_NAP = 10000000, NAPS = 64 };
/// A thread that sleeps until the first of them. It starts with an isolate, and ends a second after the last one.
static struct {
  pthread_mutex_t lock;
  pthread_cond_t sooner;
  wave_watched *all;
  _Atomic int64_t next; // when it wakes by itself
  // Where isolates come one after another there is often none just now, or only one that has long. Whoever comes next would
  // have to wake it, which costs more than to look again after as long as the last short one had who did, for NAPS times.
  int64_t nap;
  int naps;
  bool runs;
} wave_watch = {.lock = PTHREAD_MUTEX_INITIALIZER, .next = INT64_MAX};
static pthread_key_t wave_watch_key;
static wave_first wave_watch_once = WAVE_FIRST;
static WAVE_OWN wave_watched *wave_mine_watched;

/// Nanoseconds that only go up.
static int64_t wave_moment(void) {
#ifdef __APPLE__
  return (int64_t)clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000LL + t.tv_nsec;
#endif
}
/// The first deadline behind `after`, or never.
static int64_t wave_watch_first(int64_t after) {
  int64_t first = INT64_MAX;
  for (wave_watched *w = wave_watch.all; w; w = w->next) {
    int64_t due = atomic_load(&w->due);
#ifdef WAVE_AWAY
    int64_t off = atomic_load(&w->off);
    if (off > after && off < first) first = off;
#endif
    if (due > after && due < first) first = due;
  }
  return first;
}
static void wave_watch_tell(int64_t passed, bool tries) {
  atomic_store_explicit(&wave_passed, passed, memory_order_relaxed);
  atomic_store_explicit(&wave_tries, tries, memory_order_relaxed);
  atomic_store_explicit(&wave_most_calls, tries ? 0 : MAX_CALLS, memory_order_relaxed);
}
/// False if that time went by and nobody called.
static bool wave_watch_called(int64_t within) {
#ifdef __APPLE__
  struct timespec t = {within / 1000000000, within % 1000000000};
  return pthread_cond_timedwait_relative_np(&wave_watch.sooner, &wave_watch.lock, &t) != ETIMEDOUT;
#else
  int64_t until = wave_moment() + within;
  struct timespec t = {until / 1000000000, until % 1000000000};
  return pthread_cond_timedwait(&wave_watch.sooner, &wave_watch.lock, &t) != ETIMEDOUT;
#endif
}
static void *wave_watch_run(void *unused) {
  // Up to where the deadlines have been tried, when the try or the rest behind it ends, and how long the last rest was.
  int64_t tried = 0, until = 0, rest = 0;
  bool tries = false;
  pthread_mutex_lock(&wave_watch.lock);
  while (true) {
    int64_t now = wave_moment(), next = wave_watch_first(0);
    bool late = next <= now;
    if (!late) {
      tried = 0, tries = false;
      if (next - now <= SHORT_NAP) wave_watch.naps = 0;
      else if (wave_watch.nap && wave_watch.naps < NAPS) wave_watch.naps++, next = now + wave_watch.nap;
    } else {
      if (wave_watch_first(tried) <= now) tries = true, until = now + TRY, rest = TRY, tried = now;
      else if (now >= until) tries = !tries, until = now + (tries ? TRY : (rest = rest < REST / 2 ? 2 * rest : REST));
      // While it tries, it asks often whether that one has ended.
      next = tries ? now + TRY / 2 : until;
      int64_t other = wave_watch_first(now);
      if (other < next) next = other;
    }
    wave_watch_tell(late ? now : 0, tries);
    atomic_store(&wave_watch.next, next);
    // Whoever came before that did not call, and whoever comes after it does.
    if (wave_watch_first(tried) < next) continue;
    int64_t most = next - now;
    if (wave_watch_called(most < LINGERS ? most : LINGERS) || next != INT64_MAX || wave_watch_first(0) != INT64_MAX) continue;
    wave_watch.runs = false;
    pthread_mutex_unlock(&wave_watch.lock);
    return unused;
  }
}
/// For a deadline so far from now.
__attribute__((cold, noinline)) static void wave_watch_call(int64_t within) {
  pthread_mutex_lock(&wave_watch.lock);
  if (within > 0 && within <= SHORT_NAP) wave_watch.nap = within, wave_watch.naps = 0;
  bool failed = false;
  if (wave_watch.runs) {
    pthread_cond_signal(&wave_watch.sooner);
  } else {
    pthread_t thread;
    pthread_attr_t how;
    pthread_attr_init(&how);
    pthread_attr_setdetachstate(&how, PTHREAD_CREATE_DETACHED);
    failed = wave_thread_start(&thread, &how, wave_watch_run, NULL);
    pthread_attr_destroy(&how);
    wave_watch.runs = !failed;
  }
  pthread_mutex_unlock(&wave_watch.lock);
  if (failed) wave_trap(0, "the system has no thread left, and the time limit of an isolate needs one");
}

static void wave_watch_begins(void) {
#ifdef __APPLE__
  pthread_cond_init(&wave_watch.sooner, NULL);
#else
  pthread_condattr_t how;
  pthread_condattr_init(&how);
  pthread_condattr_setclock(&how, CLOCK_MONOTONIC);
  pthread_cond_init(&wave_watch.sooner, &how);
  pthread_condattr_destroy(&how);
#endif
}
/// A child of `fork` has only this thread.
static void wave_watch_forget(void) {
  pthread_mutex_init(&wave_watch.lock, NULL);
  wave_watch_begins();
  wave_watch.runs = false;
  atomic_store(&wave_watch.next, INT64_MAX);
  wave_watch_tell(0, false);
  wave_watch.all = pthread_getspecific(wave_watch_key);
  if (wave_watch.all) wave_watch.all->next = NULL;
}
/// The thread has ended.
static void wave_watched_ends(void *mine) {
  pthread_mutex_lock(&wave_watch.lock);
  wave_watched **at = &wave_watch.all;
  while (*at != mine) at = &(*at)->next;
  *at = (*at)->next;
  pthread_mutex_unlock(&wave_watch.lock);
  free(mine);
  wave_mine_watched = NULL;
}
static void wave_watch_opens(void) {
  wave_watch_begins();
  wave_must("to keep something for each thread", pthread_key_create(&wave_watch_key, wave_watched_ends));
  wave_must("to tell of a `fork`", pthread_atfork(NULL, NULL, wave_watch_forget));
}
__attribute__((cold, noinline)) static void wave_watched_begins(void) {
  wave_once(&wave_watch_once, wave_watch_opens);
  // Where a thread ends, this may be asked for once more.
  if ((wave_mine_watched = pthread_getspecific(wave_watch_key))) return;
  wave_watched *new = malloc(sizeof *new);
  if (!new || pthread_setspecific(wave_watch_key, new)) wave_trap(0, "out of memory");
  atomic_init(&new->due, INT64_MAX);
#ifdef WAVE_AWAY
  atomic_init(&new->off, INT64_MAX);
#endif
  pthread_mutex_lock(&wave_watch.lock);
  new->next = wave_watch.all, wave_watch.all = new;
  pthread_mutex_unlock(&wave_watch.lock);
  wave_mine_watched = new;
}
#ifdef WAVE_AWAY
/// Throws away what this thread does in isolates, without a word.
COLD static void wave_cut_off(void) {
  while (wave_in->outer != wave_tried_in) wave_in = wave_in->outer;
  wave_thrown = true;
  wave_isolate_ends();
}
#endif
/// Some isolate is late. If it is one of this thread, that ends here, with all inside of it.
WAVE_SELDOM static void wave_late(wave_at at) {
  int64_t seen = atomic_load_explicit(&wave_passed, memory_order_relaxed);
#ifdef WAVE_AWAY
  if (wave_in && atomic_load_explicit(&wave_mine_watched->off, memory_order_relaxed) <= seen) wave_cut_off();
#endif
  wave_isolate *late = NULL;
  for (wave_isolate *i = wave_in; i; i = i->outer) if (i->due <= seen) late = i;
  if (!late) return;
  wave_in = late;
  late->why = TOO_LATE;
#ifdef WAVE_STAYS
  if (late->stay) wave_trap(at, "the isolate went on for longer than it was given without waiting");
#endif
  wave_trap(at, "the isolate took longer than it was given");
}
/// The stack is full, or some isolate is late.
WAVE_SELDOM static void wave_deep_or_late(wave_deep depth, const char *name, wave_at at) {
  if (WAVE_FULL(depth, MAX_CALLS)) trap_depth(name, at);
  wave_late(at);
}

// ---- in and out

/// What a thread keeps for whoever works on it.
typedef struct wave_side {
  wave_isolate *in, *opened;
  string printed;
#ifndef WAVE_CHECKED
  wave_shelves *mine;
#endif
} wave_side;
static INLINE inline wave_side wave_side_here(void) {
  return (wave_side){.in = wave_in, .opened = wave_opened, .printed = wave_printed,
#ifndef WAVE_CHECKED
    .mine = wave_mine,
#endif
  };
}
static INLINE inline void wave_side_is(const wave_side *s) {
  wave_in = s->in, wave_opened = s->opened, wave_printed = s->printed;
#ifndef WAVE_CHECKED
  wave_mine = s->mine;
#endif
}

typedef struct {
  wave_isolate own;
  int64_t due;      // of those around it
  wave_side before; // of whoever is around it
#ifndef WAVE_CHECKED
  wave_shelves shelves;
#endif
} wave_work;

/// `within` from now, which may be for ever.
static int64_t wave_due(int64_t now, int64_t within) { return within <= 0 ? now : within > INT64_MAX - 1 - now ? INT64_MAX - 1 : now + within; }

static void wave_isolate_in(wave_work *w, int64_t most, int64_t within) {
  wave_isolate *own = &w->own;
#ifdef WAVE_AWAY
  if (wave_in != wave_tried_in) WAVE_HEARD;
#endif
  if (UNLIKELY(!wave_mine_watched)) wave_watched_begins();
  int64_t now = wave_moment();
  own->due = wave_due(now, within);
  w->due = atomic_load_explicit(&wave_mine_watched->due, memory_order_relaxed);
  if (own->due < w->due) {
    atomic_store(&wave_mine_watched->due, own->due);
    if (UNLIKELY(own->due < atomic_load(&wave_watch.next))) wave_watch_call(within);
  }
  // Memory comes in slabs, so that is how it is counted.
  own->outer = wave_in, own->under = wave_opened, own->most = ((size_t)most + 0xFFFF) & ~(size_t)0xFFFF, own->used = 0;
  own->held.prev = own->held.next = &own->held;
  own->slabs = NULL, own->foreign = NULL, own->why = 0;
#ifdef WAVE_STAYS
  own->stay = NULL, own->first = NULL, own->left = 0;
#endif
  w->before = wave_side_here();
  wave_printed = string_empty;
#ifdef WAVE_CHECKED
  wave_cut_next();
#else
  for (int c = 0; c < CLASSES; c++) w->shelves.of[c] = (wave_shelf){.room = ENDLESS};
  wave_mine = &w->shelves;
#endif
  wave_in = wave_opened = own;
}
/// From here on memory is that of the caller. What the work made can still be read.
static void wave_isolate_out(wave_work *w) {
  atomic_store_explicit(&wave_mine_watched->due, w->due, memory_order_relaxed);
  wave_side_is(&w->before);
  // While its result is copied.
  wave_opened = &w->own;
}
static void wave_isolate_over(wave_work *w) {
  wave_opened = w->own.under;
  wave_isolate_empty(&w->own);
}
