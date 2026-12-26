// `par for`, copied below runtime.h into programs that have any.
//
// A loop lies on the stack of the thread that runs into it, which is one of its hands. Idle threads join it as more
// hands. Each hand takes the next items from one counter, so runs of neighbours begin in order. Nobody leaves the loop
// before every hand has let go of it. Helpers never end, so the free blocks that each keeps (alloc.h) go with the program.
// experiments/par/ has what other ways to share out the items cost.
#include <time.h>

/// A hand takes twice as many items at once while they take less than SHORT nanoseconds, and half as many after LONG. With
/// a tenth of these, rows of a matrix that lie side by side went to different cores, and their product took up to 1.7 times
/// as long.
enum { SHORT = 100000, LONG = 400000, WIDEST = 1 << 14 };
#define NONE_FAILED INT64_MAX

typedef struct wave_items {
  void (*run)(struct wave_items *, int64_t from, int64_t to);
  int64_t count;
  const void *over; // what the items are parts of
  void *env, *error, *task;
  int64_t depth;
  _Atomic int64_t failed; // the place of the first item that did
#ifdef WAVE_SURVIVES
  bool back;              // a trap comes back to the thread that runs into the loop
  _Atomic bool trapped;
  wave_record said;       // of the first that did
#endif
  int inside;             // helpers that have not let go
  struct wave_items *older;
  _Alignas(PADDED) _Atomic int64_t next;
} wave_items;

static struct {
  pthread_mutex_t lock;
  pthread_cond_t more, fewer; // there is something to help with, and somebody let go
  wave_items *newest;
  int most, started; // hands that a loop can have, zero before the first loop; helpers so far
} wave_hands = {.lock = PTHREAD_MUTEX_INITIALIZER, .more = PTHREAD_COND_INITIALIZER, .fewer = PTHREAD_COND_INITIALIZER};

static int64_t wave_clock(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000LL + t.tv_nsec;
}
/// Once an item failed, none that comes after it begins. All before it do, so it is the same one every time.
static bool wave_items_left(wave_items *l) {
#ifdef WAVE_SURVIVES
  if (l->trapped) return false;
#endif
  return l->next < l->count && l->failed == NONE_FAILED;
}

static void wave_items_take(wave_items *l, int hands) {
  int64_t run = 1, at = wave_clock();
  while (wave_items_left(l)) {
    // Never more than a hand's share of a quarter of what is left, or one would have the last items to itself.
    int64_t fair = (l->count - l->next) / (4 * hands) + 1;
    if (run > fair) run = fair;
    int64_t from = atomic_fetch_add(&l->next, run);
    if (from >= l->count) return;
    l->run(l, from, l->count - from < run ? l->count : from + run);
    int64_t now = wave_clock();
    if (now - at < SHORT && run < WIDEST) run *= 2;
    else if (now - at > LONG && run > 1) run /= 2;
    at = now;
  }
}

#ifdef WAVE_SURVIVES
/// A trap ends what this hand does, and the others stop after the items that they are at.
static void wave_items_work(wave_items *l, int hands) {
  if (!l->back) return wave_items_take(l, hands);
  wave_back here;
  wave_back_in(&here);
  if (!_setjmp(here.at)) wave_items_take(l, hands);
  else if (!atomic_exchange(&l->trapped, true)) l->said = wave_last.said;
  wave_back_out(&here);
}
#else
#define wave_items_work wave_items_take
#endif

WAVE_CODE(WAVE_BEGINS) static void *wave_hand(void *unused) {
  wave_listen_here();
  (void)unused;
  pthread_mutex_lock(&wave_hands.lock);
  while (true) {
    wave_items *l = 0;
    for (wave_items *it = wave_hands.newest; it; it = it->older) if (wave_items_left(it)) l = it;
    if (!l) {
      pthread_cond_wait(&wave_hands.more, &wave_hands.lock);
      continue;
    }
    l->inside++;
    // Each wakes the next, so a short loop wakes few.
    pthread_cond_signal(&wave_hands.more);
    pthread_mutex_unlock(&wave_hands.lock);
    wave_items_work(l, wave_hands.most);
    wave_thread_over();
    pthread_mutex_lock(&wave_hands.lock);
    if (!--l->inside) pthread_cond_broadcast(&wave_hands.fewer);
  }
}

#ifdef WAVE_LIBRARY
static void wave_hands_hold(void);
static void wave_hands_let_go(void);
static void wave_hands_forget(void);
static wave_first wave_hands_once = WAVE_FIRST;
/// Whoever holds these locks may want that of the slabs, so they are taken first: the last to register comes first.
static void wave_hands_first(void) {
#ifndef WAVE_CHECKED
  wave_once(&wave_shelves_once, wave_shelves_first);
#endif
  wave_must("to tell of a `fork`", pthread_atfork(wave_hands_hold, wave_hands_let_go, wave_hands_forget));
}
#endif
/// Starts helpers for `count` items, as many as there are other cores. Fewer do as well when the system has no more.
static void wave_hire(int64_t count) {
  if (!wave_hands.most) {
    long cores = wave_cores();
    wave_hands.most = cores < 1 ? 1 : cores > MOST_HELPERS ? MOST_HELPERS + 1 : (int)cores;
  }
  while (wave_hands.started < wave_hands.most - 1 && wave_hands.started < count - 1) {
    if (wave_thread_with_stack(FOR_HANDS + wave_hands.started, wave_hand, 0)) wave_hands.started++;
    // The system is not asked again when it has no more.
    else wave_hands.most = wave_hands.started + 1;
  }
}

static void wave_par(wave_items *l) {
  if (l->count <= 0) return;
#ifdef WAVE_LIBRARY
  wave_once(&wave_hands_once, wave_hands_first);
#endif
  pthread_mutex_lock(&wave_hands.lock);
  wave_hire(l->count);
  int hands = wave_hands.most;
  if (hands == 1 || l->count == 1) {
    pthread_mutex_unlock(&wave_hands.lock);
    return l->run(l, 0, l->count);
  }
#ifdef WAVE_SURVIVES
  l->back = wave_way_back;
#endif
  l->older = wave_hands.newest;
  wave_hands.newest = l;
  pthread_cond_signal(&wave_hands.more);
  pthread_mutex_unlock(&wave_hands.lock);
  wave_items_work(l, hands);
  pthread_mutex_lock(&wave_hands.lock);
  wave_items **at = &wave_hands.newest;
  while (*at != l) at = &(*at)->older;
  *at = l->older;
  while (l->inside) pthread_cond_wait(&wave_hands.fewer, &wave_hands.lock);
  pthread_mutex_unlock(&wave_hands.lock);
#ifdef WAVE_SURVIVES
  if (!l->trapped) return;
  // It was said where it happened.
  wave_last.said = l->said;
  wave_last.said.trap.message = wave_last.said.text;
  wave_goes_back();
#endif
}

/// `parallel.sorters` for what is compared. The items of a test take turns, so there more of them gain nothing.
static int64_t wave_sorters(void) {
#ifdef WAVE_TESTS
  return 1;
#else
  return wave_cores();
#endif
}

/// `parallel.joined`: lists behind each other in one block, whose pages each thread asks for where it writes. Nothing in here
/// traps, and nobody else sees the block before all of it is written.
typedef struct {
  wave_list *each;
  int64_t *from; // where in bytes each list goes, and at the end how many there are in all
  int64_t count;
  uint8_t *to;
} wave_joins;
/// What a thread copies at once, and how much there has to be before other threads are asked. For less, waking them takes longer.
enum { JOINED = 256 << 10 };
#ifndef WAVE_WORTH
#define WAVE_WORTH (2 << 20)
#endif
/// The piece `i` of the result, which may begin and end within a list.
static void wave_joins_copy(wave_items *l, int64_t i, int64_t to) {
  const wave_joins *j = l->over;
  int64_t at = i * JOINED, end = WAVE_LEAST(to * JOINED, j->from[j->count]), low = 0, high = j->count;
  // The last list that begins there or before.
  while (high - low > 1) {
    int64_t half = low + (high - low) / 2;
    if (j->from[half] <= at) low = half; else high = half;
  }
  for (; at < end; low++) {
    int64_t stop = WAVE_LEAST(end, j->from[low + 1]);
    if (stop <= at) continue;
    memcpy(j->to + at, (uint8_t *)j->each[low].data + (at - j->from[low]), (size_t)(stop - at));
    at = stop;
  }
}
/// By one thread, since more of them stand in line for the lock of the heap.
static void wave_joins_free(const wave_list *each, int64_t count, size_t size) {
  for (int64_t i = 0; i < count; i++) if (each[i].cap) wave_free(each[i].data, each[i].cap, size);
}
/// Takes the lists. The block that they were in stays with the caller.
static wave_list wave_joined(wave_list *each, int64_t count, size_t size) {
  wave_list all = {(void *)wave_nowhere, 0, 0};
  if (!count) return all;
  int64_t only = 0;
  for (int64_t i = 0; i < count; i++) if (each[i].len) only = i, all.len += each[i].len;
  if (each[only].len == all.len) {
    // No other one has elements.
    all = each[only], each[only].cap = 0;
    wave_joins_free(each, count, size);
    return all;
  }
  wave_joins j = {each, wave_alloc(count + 1, sizeof(int64_t)), count, wave_alloc(all.len, size)};
  all.data = j.to, all.cap = all.len;
  j.from[0] = 0;
  for (int64_t i = 0; i < count; i++) j.from[i + 1] = j.from[i] + each[i].len * (int64_t)size;
  wave_items copies = {.run = wave_joins_copy, .count = (j.from[count] + JOINED - 1) / JOINED, .over = &j, .failed = NONE_FAILED};
  if (j.from[count] < WAVE_WORTH) wave_joins_copy(&copies, 0, copies.count); else wave_par(&copies);
  wave_joins_free(each, count, size);
  wave_free(j.from, count + 1, sizeof(int64_t));
  return all;
}

/// Whether item `i` is the first that failed, so far. Then its error takes the place of any that is there. Nobody else
/// looks at it until `wave_failed_done`.
static bool wave_failed_first(wave_items *l, int64_t i) {
  pthread_mutex_lock(&wave_hands.lock);
  return i < l->failed;
}
static void wave_failed_done(void) { pthread_mutex_unlock(&wave_hands.lock); }

#ifdef WAVE_ACROSS
// What tasks share has locks of its own there, see tasks.h.
#define WAVE_SHARED ((void)0)
#else
/// What tasks share is used by one item at a time. Dropping an item of a channel may lead back here.
static pthread_mutex_t wave_shared = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local int wave_shared_deep;
static int wave_share(void) {
  if (!wave_shared_deep++) pthread_mutex_lock(&wave_shared);
  return 0;
}
static void wave_unshare(int *unused) {
  (void)unused;
  if (!--wave_shared_deep) pthread_mutex_unlock(&wave_shared);
}
/// At the start of a function, up to its end.
#define WAVE_SHARED __attribute__((cleanup(wave_unshare), unused)) int shared = wave_share()
#endif

#ifdef WAVE_LIBRARY
/// A child of `fork` has only the thread that forked, so it hires helpers anew.
static wave_fork wave_hands_fork;
static void wave_hands_hold(void) {
  if (wave_fork_begins(&wave_hands_fork)) pthread_mutex_lock(&wave_hands.lock), pthread_mutex_lock(&wave_shared);
  wave_fork_holds(&wave_hands_fork);
}
static void wave_hands_let_go(void) {
  if (wave_fork_ends(&wave_hands_fork)) pthread_mutex_unlock(&wave_shared), pthread_mutex_unlock(&wave_hands.lock);
}
static void wave_hands_forget(void) {
  wave_hands.newest = NULL, wave_hands.started = 0;
  pthread_cond_init(&wave_hands.more, NULL);
  pthread_cond_init(&wave_hands.fewer, NULL);
  wave_hands_let_go();
}
#endif
