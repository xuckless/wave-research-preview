// How a program goes into an isolate and out again, copied behind the rest of the runtime. The memory of one is in alloc.h.
//
// `Emit::isolated` writes the function that calls this. A trap jumps back into it, so it must not have returned, and whatever
// a thread keeps for itself between two calls must be from outside: `wave_drops` and `wave_printed` are changed for others
// meanwhile. No code of the runtime traps while it holds a lock.
#include <pthread.h>

// ---- time

/// When the first of the isolates of a thread has to end, or never. One for each thread that has had an isolate.
typedef struct wave_watched { _Atomic int64_t due; struct wave_watched *next; } wave_watched;
enum { LOOKS_AGAIN = 1000000, LINGERS = 1000000000 };
/// A thread that sleeps until the first of them. It starts with an isolate, and ends a second after the last one.
static struct {
  pthread_mutex_t lock;
  pthread_cond_t sooner;
  wave_watched *all;
  _Atomic int64_t next; // when it wakes by itself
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
static int64_t wave_watch_first(void) {
  int64_t first = INT64_MAX;
  for (wave_watched *w = wave_watch.all; w; w = w->next) {
    int64_t due = atomic_load(&w->due);
    if (due < first) first = due;
  }
  return first;
}
/// `passed` is a moment before which some isolate should have ended, or zero.
static void wave_watch_tell(int64_t passed) {
  atomic_store_explicit(&wave_passed, passed, memory_order_relaxed);
  atomic_store_explicit(&wave_most_calls, passed ? 0 : MAX_CALLS, memory_order_relaxed);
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
  pthread_mutex_lock(&wave_watch.lock);
  while (true) {
    int64_t now = wave_moment(), first = wave_watch_first();
    bool late = first <= now;
    wave_watch_tell(late ? now : 0);
    // Until that one has seen it.
    int64_t next = late ? now + LOOKS_AGAIN : first;
    atomic_store(&wave_watch.next, next);
    // Whoever came before that did not call, and whoever comes after it does.
    if (!late && wave_watch_first() < next) continue;
    int64_t most = next - now;
    if (wave_watch_called(most < LINGERS ? most : LINGERS) || next != INT64_MAX || wave_watch_first() != INT64_MAX) continue;
    wave_watch.runs = false;
    pthread_mutex_unlock(&wave_watch.lock);
    return unused;
  }
}
__attribute__((cold, noinline)) static void wave_watch_call(void) {
  pthread_mutex_lock(&wave_watch.lock);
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
  wave_watch_tell(0);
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
  if (pthread_key_create(&wave_watch_key, wave_watched_ends) || pthread_atfork(NULL, NULL, wave_watch_forget)) wave_trap(0, "out of memory");
}
__attribute__((cold, noinline)) static void wave_watched_begins(void) {
  wave_once(&wave_watch_once, wave_watch_opens);
  // Where a thread ends, this may be asked for once more.
  if ((wave_mine_watched = pthread_getspecific(wave_watch_key))) return;
  wave_watched *new = malloc(sizeof *new);
  if (!new || pthread_setspecific(wave_watch_key, new)) wave_trap(0, "out of memory");
  atomic_init(&new->due, INT64_MAX);
  pthread_mutex_lock(&wave_watch.lock);
  new->next = wave_watch.all, wave_watch.all = new;
  pthread_mutex_unlock(&wave_watch.lock);
  wave_mine_watched = new;
}
/// Some isolate is late. If it is one of this thread, that ends here, with all inside of it.
WAVE_SELDOM static void wave_late(wave_at at) {
  int64_t seen = atomic_load_explicit(&wave_passed, memory_order_relaxed);
  wave_isolate *late = NULL;
  for (wave_isolate *i = wave_in; i; i = i->outer) if (i->due <= seen) late = i;
  if (!late) return;
  wave_in = late;
  late->why = TOO_LATE;
  wave_trap(at, "the isolate took longer than it was given");
}
/// The stack is full, or some isolate is late.
WAVE_SELDOM static void wave_deep_or_late(wave_deep depth, const char *name, wave_at at) {
  if (WAVE_FULL(depth, MAX_CALLS)) trap_depth(name, at);
  wave_late(at);
}

// ---- in and out

typedef struct {
  wave_isolate own;
  int64_t due; // of those around it
  struct wave_drops drops;
  string printed;
#ifndef WAVE_CHECKED
  wave_shelves shelves, *before;
#endif
} wave_work;

static void wave_isolate_in(wave_work *w, int64_t most, int64_t within) {
  wave_isolate *own = &w->own;
  if (UNLIKELY(!wave_mine_watched)) wave_watched_begins();
  int64_t now = wave_moment();
  own->due = within <= 0 ? now : within > INT64_MAX - 1 - now ? INT64_MAX - 1 : now + within;
  w->due = atomic_load_explicit(&wave_mine_watched->due, memory_order_relaxed);
  if (own->due < w->due) {
    atomic_store(&wave_mine_watched->due, own->due);
    if (UNLIKELY(own->due < atomic_load(&wave_watch.next))) wave_watch_call();
  }
  // Memory comes in slabs, so that is how it is counted.
  own->outer = wave_in, own->most = ((size_t)most + 0xFFFF) & ~(size_t)0xFFFF, own->used = 0;
  own->held.prev = own->held.next = &own->held;
  own->slabs = NULL, own->foreign = NULL, own->why = 0;
  w->drops = wave_drops, wave_drops = (struct wave_drops){0};
  w->printed = wave_printed, wave_printed = string_empty;
#ifdef WAVE_CHECKED
  wave_cut_next();
#else
  for (int c = 0; c < CLASSES; c++) w->shelves.of[c] = (wave_shelf){.room = ENDLESS};
  w->before = wave_mine, wave_mine = &w->shelves;
#endif
  wave_in = wave_opened = own;
}
/// From here on memory is that of the caller. What the work made can still be read.
static void wave_isolate_out(wave_work *w) {
  atomic_store_explicit(&wave_mine_watched->due, w->due, memory_order_relaxed);
  wave_in = w->own.outer;
  wave_drops = w->drops;
  wave_printed = w->printed;
#ifndef WAVE_CHECKED
  wave_mine = w->before;
#endif
}
static void wave_isolate_over(wave_work *w) {
  wave_opened = w->own.outer;
  wave_isolate_empty(&w->own);
}
