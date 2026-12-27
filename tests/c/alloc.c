// Runs src/alloc.h on its own, as programs have it: `alloc NAME` runs one of the rows at the end. alloc.py starts it, with
// and without sanitizers, and with mistakes that it must notice.
#include <pthread.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/wait.h>
#ifdef __APPLE__
#include <mach/mach.h>
#endif
/// How often the system still has memory.
static int regions_left = 1 << 20;
static void *map_some(void *at, size_t n, int may, int how, int file, off_t from) { return regions_left-- > 0 ? mmap(at, n, may, how, file, from) : MAP_FAILED; }
#define mmap map_some
#include "runtime.h"

#define CHECK(c) ((c) ? (void)0 : (printf("%s:%d: %s\n", __FILE__, __LINE__, #c), fflush(stdout), _Exit(3)))
#if __has_feature(thread_sanitizer) || __has_feature(address_sanitizer)
enum { ROUNDS = 1 };
#else
enum { ROUNDS = 10 };
#endif

/// A block, and what every byte of it says.
typedef struct { uint8_t *p; int64_t bytes; uint8_t mark; } block;

static uint32_t draw(uint32_t *seed) { return *seed = *seed * 1664525 + 1013904223, *seed >> 8; }
/// Mostly around the edge of a class, and sometimes around SMALL or far beyond.
static int64_t some_size(uint32_t *seed) {
  int64_t near = (int64_t)wave_class_size((int)(draw(seed) % CLASSES)) + draw(seed) % 3 - 1;
  return draw(seed) % 50 ? near : 1 + draw(seed) % 100000;
}
static void block_lies_well(block b) { CHECK((uintptr_t)b.p % (b.bytes > SMALL ? LINE : b.bytes % 16 ? 8 : 16) == 0); }
static block block_new(uint32_t *seed) {
  block b = {.bytes = some_size(seed), .mark = (uint8_t)draw(seed)};
  b.p = wave_alloc(b.bytes, 1);
  block_lies_well(b);
  return memset(b.p, b.mark, (size_t)b.bytes), b;
}
static void block_look(block b, int64_t bytes) { for (int64_t i = 0; i < bytes; i++) CHECK(b.p[i] == b.mark); }
static void block_end(block b) {
  if (!b.p) return;
  block_look(b, b.bytes);
  wave_free(b.p, b.bytes, 1);
}
static block block_resize(block b, uint32_t *seed) {
  int64_t bytes = some_size(seed);
  b.p = wave_resize(b.p, b.bytes, bytes, 1);
  block_look(b, b.bytes < bytes ? b.bytes : bytes);
  b.bytes = bytes;
  block_lies_well(b);
  return memset(b.p, b.mark, (size_t)bytes), b;
}

/// Without the room at its end, as `buf.from_vec` leaves it.
static block block_fill(block b, uint32_t *seed) {
  wave_list v = {b.p, 1 + draw(seed) % b.bytes, b.bytes};
  wave_fill(&v, 1);
  block_look(b = (block){v.data, v.cap, b.mark}, v.cap);
  return block_lies_well(b), b;
}

/// Every shelf of this thread is emptied, so what is still out was lost.
static void nothing_is_out(void) {
  for (int c = 0; c < CLASSES; c++) wave_shelf_clear(&wave_mine->of[c], c, true);
  CHECK(wave_slabs.used == 0);
}
static pthread_t start(void *(*run)(void *), void *with) {
  pthread_t t;
  CHECK(!pthread_create(&t, NULL, run, with));
  return t;
}

static void classes(void) {
  for (size_t n = 1; n <= SMALL; n++) {
    int c = wave_class(n);
    CHECK(c >= 0 && c < CLASSES && wave_class_size(c) >= n && (!c || wave_class_size(c - 1) < n));
    CHECK(n % 16 || wave_class_size(c) % 16 == 0);
    CHECK(wave_rounded(n) == wave_class_size(c));
  }
  CHECK(wave_class_size(CLASSES - 1) == SMALL && wave_rounded(SMALL + 1) == SMALL + 1);
  // More blocks than a slab holds, of every size: none lies in another one.
  for (size_t n = 1; n <= SMALL; n += n % 8 == 1 ? 7 : 1) {
    enum { COUNT = 200 };
    uint8_t *all[COUNT];
    for (int i = 0; i < COUNT; i++) memset(all[i] = wave_alloc(1, n), i, n);
    for (int i = 0; i < COUNT; i++) block_end((block){all[i], (int64_t)n, (uint8_t)i});
  }
  nothing_is_out();
}

/// Where threads leave blocks for each other.
enum { THREADS = 8, HELD = 500, PLACES = 64 };
static struct { pthread_mutex_t lock; block at[PLACES]; } left = {.lock = PTHREAD_MUTEX_INITIALIZER};
static block swapped(block b, uint32_t place) {
  pthread_mutex_lock(&left.lock);
  block other = left.at[place];
  left.at[place] = b;
  pthread_mutex_unlock(&left.lock);
  return other;
}
static void *busy(void *of) {
  uint32_t seed = (uint32_t)(uintptr_t)of;
  block held[HELD] = {{0}};
  for (int n = 0; n < ROUNDS * 50000; n++) {
    block *b = &held[draw(&seed) % HELD];
    switch (draw(&seed) % 4) {
      case 0: block_end(*b), *b = block_new(&seed); break;
      case 1: block_end(*b), *b = (block){0}; break;
      case 2: if (b->p) *b = block_resize(*b, &seed); break;
      case 3: *b = swapped(*b, draw(&seed) % PLACES); break;
    }
  }
  // Half is left for others to free, after this thread has ended.
  for (int i = 0; i < HELD; i++) block_end(i % 2 ? held[i] : swapped(held[i], draw(&seed) % PLACES));
  return NULL;
}
/// As a C program does that calls an export from threads of its own.
static void threads(void) {
  pthread_t all[THREADS];
  for (int round = 0; round < 4; round++) {
    for (int i = 0; i < THREADS; i++) all[i] = start(busy, (void *)(uintptr_t)(round * THREADS + i + 1));
    for (int i = 0; i < THREADS; i++) pthread_join(all[i], NULL);
  }
  for (int i = 0; i < PLACES; i++) block_end(left.at[i]);
  nothing_is_out();
}

/// One thread only makes blocks and this one only frees them, with at most QUEUE between them.
enum { QUEUE = 1000 };
static struct { pthread_mutex_t lock; pthread_cond_t moved; void *at[QUEUE]; int64_t in, out; } queue = {.lock = PTHREAD_MUTEX_INITIALIZER, .moved = PTHREAD_COND_INITIALIZER};
static void *makes(void *count) {
  for (int64_t i = 0; i < (int64_t)(intptr_t)count; i++) {
    int64_t *p = wave_alloc(1, 100);
    *p = i;
    pthread_mutex_lock(&queue.lock);
    while (queue.in - queue.out == QUEUE) pthread_cond_wait(&queue.moved, &queue.lock);
    queue.at[queue.in++ % QUEUE] = p;
    pthread_cond_signal(&queue.moved);
    pthread_mutex_unlock(&queue.lock);
  }
  return NULL;
}
static void one_way(void) {
  const int64_t count = ROUNDS * 100000;
  pthread_t maker = start(makes, (void *)(intptr_t)count);
  int64_t most = 0;
  for (int64_t i = 0; i < count; i++) {
    pthread_mutex_lock(&queue.lock);
    while (queue.in == queue.out) pthread_cond_wait(&queue.moved, &queue.lock);
    int64_t *p = queue.at[queue.out++ % QUEUE];
    pthread_cond_signal(&queue.moved);
    pthread_mutex_unlock(&queue.lock);
    CHECK(*p == i);
    wave_free(p, 1, 100);
    pthread_mutex_lock(&wave_slabs.lock);
    if (wave_slabs.used > most) most = wave_slabs.used;
    pthread_mutex_unlock(&wave_slabs.lock);
  }
  pthread_join(maker, NULL);
  // 1,000 on their way and two shelves.
  CHECK(most <= 1 + (QUEUE + 4 * MANY / wave_class_size(wave_class(100))) / (SLAB / 128));
  nothing_is_out();
}

/// Threads come and go. Each leaves one block that outlives it, and shelves with the rest.
static void *brief(void *into) {
  void *mine[100];
  for (int i = 0; i < 100; i++) mine[i] = wave_alloc(1, 48);
  *(void **)into = mine[0];
  for (int i = 1; i < 100; i++) wave_free(mine[i], 1, 48);
  return NULL;
}
static void ends(void) {
  enum { COUNT = 2000 };
  static void *kept[COUNT];
  for (int i = 0; i < COUNT; i++) pthread_join(start(brief, &kept[i]), NULL);
  CHECK(wave_slabs.used <= 1 + (COUNT + 200) / (SLAB / 48 - 2));
  for (int i = 0; i < COUNT; i++) wave_free(kept[i], 1, 48);
  nothing_is_out();
}

/// A library may use an export when its thread ends, after the shelves are gone.
static pthread_key_t last;
static void at_the_end(void *n) {
  wave_free(wave_alloc(1, 32), 1, 32);
  if ((intptr_t)n > 1) pthread_setspecific(last, (void *)((intptr_t)n - 1));
}
static void *with_an_end(void *unused) {
  wave_free(wave_alloc(1, 32), 1, 32);
  return pthread_setspecific(last, (void *)3), unused;
}
static void late(void) {
  CHECK(!pthread_key_create(&last, at_the_end));
  for (int i = 0; i < 100; i++) pthread_join(start(with_an_end, NULL), NULL);
  wave_free(wave_alloc(1, 32), 1, 32);
  nothing_is_out();
}

/// Slabs that the shelf of one class may hold on to.
enum { SHELF = 2 * MANY / SLAB };
/// The gaps in slabs that were full are filled before another slab is opened.
static void gaps(void) {
  enum { COUNT = 200000 };
  void **all = malloc(COUNT * sizeof *all);
  for (int i = 0; i < COUNT; i++) all[i] = wave_alloc(1, 64);
  int64_t full = wave_slabs.used;
  for (int i = 0; i < COUNT; i += 2) wave_free(all[i], 1, 64);
  for (int i = 0; i < COUNT; i += 2) all[i] = wave_alloc(1, 64);
  CHECK(wave_slabs.used <= full + SHELF);
  for (int i = 0; i < COUNT; i++) wave_free(all[i], 1, 64);
  nothing_is_out();
  free(all);
}

/// What a program no longer has goes back, but for as much as it has and SPARE.
static void returns(void) {
  enum { COUNT = 1000000, MOST = 100 + SHELF };
  void **all = malloc(COUNT * sizeof *all);
  for (int i = 0; i < COUNT; i++) all[i] = wave_alloc(1, 64);
  CHECK(wave_slabs.used > 900);
  for (int i = COUNT; i-- > COUNT / 10;) wave_free(all[i], 1, 64);
  CHECK(wave_slabs.used < MOST && wave_slabs.spare <= MOST);
  for (int i = COUNT / 10; i--;) wave_free(all[i], 1, 64);
  nothing_is_out();
  CHECK(wave_slabs.spare <= SPARE);
  free(all);
}

/// A large block grows and shrinks again, many times, and little of it stays. macOS alone says how much there was at most.
static void grows(void) {
  for (int round = 0; round < 40; round++) {
    size_t bytes = 1 << 20, most = 16 << 20;
    uint8_t *p = wave_get(bytes);
    memset(p, round, bytes);
    for (; bytes < most; bytes *= 2) p = wave_get_more(p, bytes, 2 * bytes), memset(p + bytes, round, bytes);
    for (size_t i = 0; i < most; i += 4095) CHECK(p[i] == round);
    p = wave_get_more(p, most, most / 2);
    CHECK(p[most / 2 - 1] == round);
    wave_put_back(p, most / 2);
  }
#if defined(__APPLE__) && !__has_feature(address_sanitizer) && !__has_feature(thread_sanitizer)
  task_vm_info_data_t is;
  mach_msg_type_number_t size = TASK_VM_INFO_COUNT;
  CHECK(!task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&is, &size));
  CHECK(is.ledger_phys_footprint_peak < 100 << 20);
#endif
}

static void full(void) {
  regions_left = 3;
  for (;;) wave_alloc(1, 64);
}
static void too_much(void) { wave_alloc(INT64_MAX, 16); }
static void too_large(void) { CHECK(*(volatile uint8_t *)wave_alloc(INT64_MAX, 1)); }

#ifdef WAVE_ISOLATES
/// How often the helper has gone to sleep, and how often with one late that it was not trying then.
static _Atomic int rested, eased;
static void helper_sleeps(void) {
  rested++;
  if (atomic_load(&wave_passed) && !atomic_load(&wave_tries)) eased++;
}
#define pthread_cond_timedwait(C, LOCK, UNTIL) (helper_sleeps(), pthread_cond_timedwait(C, LOCK, UNTIL))
#define pthread_cond_timedwait_relative_np(C, LOCK, WITHIN) (helper_sleeps(), pthread_cond_timedwait_relative_np(C, LOCK, WITHIN))
#include "isolate.h"
#undef pthread_cond_timedwait
#undef pthread_cond_timedwait_relative_np
/// Opens `W`, and says whether its work begins or has ended in a trap.
#define BEGINS(W, MOST, WITHIN) (wave_isolate_in(W, MOST, WITHIN), (W)->own.back = &(jmp_buf){0}, !_setjmp(*(W)->own.back))
/// Works with blocks of all sizes until its isolate is full, or stops by itself with half of them in use. The isolates inside
/// of it do the same.
static void work(uint32_t *seed, int rounds, int deep) {
  wave_work own;
  if (BEGINS(&own, 1 + draw(seed) % 2000000, INT64_MAX)) {
    block held[HELD] = {{0}};
    for (int n = 0; n < rounds; n++) {
      block *b = &held[draw(seed) % HELD];
      if (draw(seed) % 3 && b->p) *b = draw(seed) % 4 ? block_resize(*b, seed) : block_fill(*b, seed);
      else block_end(*b), *b = draw(seed) % 3 ? block_new(seed) : (block){0};
      CHECK(own.own.used <= own.own.most);
      if (deep && draw(seed) % 500 == 0) work(seed, rounds / 4, deep - 1);
    }
    if (draw(seed) % 2) wave_trap(0, "enough");
    // Large ones leave with what is in them, and are like any other there. The rest goes with the isolate.
    wave_isolate_out(&own);
    for (int i = 0; i < HELD; i++) if (held[i].p && wave_let_out(held[i].p, held[i].bytes, 1)) block_end(held[i]); else if (held[i].p) block_look(held[i], held[i].bytes);
  }
  wave_isolate_out(&own);
  wave_isolate_over(&own);
}
static void *works(void *of) {
  uint32_t seed = (uint32_t)(uintptr_t)of;
  block mine = block_new(&seed);
  for (int i = 0; i < 100; i++) work(&seed, 3000, 2);
  CHECK(!wave_in && !wave_opened);
  return block_end(mine), NULL;
}
static void isolates(void) {
  CHECK(freopen("/dev/null", "w", stderr));
  pthread_t all[THREADS];
  for (int i = 0; i < THREADS; i++) all[i] = start(works, (void *)(uintptr_t)(i + 1));
  for (int i = 0; i < THREADS; i++) pthread_join(all[i], NULL);
  wave_free(wave_alloc(1, 32), 1, 32);
  nothing_is_out();
}

#define MS INT64_C(1000000)
#ifndef PATIENCE
/// How many seconds pass before something counts as hanging. A busy machine takes long for what does not hang.
#define PATIENCE 60
#endif
/// Rounds for so long in an isolate that may take so long, with others in it that may take less or more. None ends before its
/// time, and only one that is late.
static void rounds(uint32_t *seed, int deep) {
  wave_work own;
  int64_t may = draw(seed) % 2000 * 1000, takes = draw(seed) % 2000 * 1000, start = wave_moment();
  if (BEGINS(&own, 1, may)) {
    if (deep) rounds(seed, deep - 1);
    while (wave_moment() - start < takes) WAVE_LOOK(0);
  } else {
    CHECK(own.own.why == TOO_LATE && wave_moment() - start >= may);
  }
  wave_isolate_out(&own);
  wave_isolate_over(&own);
}
/// Work without an end in two isolates. Whichever has less time ends it.
static void for_ever(int64_t outer, int64_t inner) {
  wave_work a, b;
  if (BEGINS(&a, 1, outer)) {
    if (BEGINS(&b, 1, inner)) for (;;) WAVE_LOOK(0);
    CHECK(b.own.why == TOO_LATE);
    wave_isolate_out(&b);
    wave_isolate_over(&b);
  }
  CHECK((a.own.why == TOO_LATE) == (outer < inner));
  wave_isolate_out(&a);
  wave_isolate_over(&a);
}
static void *hurries(void *of) {
  uint32_t seed = (uint32_t)(uintptr_t)of;
  for (int i = 0; i < 50; i++) rounds(&seed, 2);
  CHECK(!wave_in && atomic_load(&wave_mine_watched->due) == INT64_MAX);
  return NULL;
}
static void doze(void) { nanosleep(&(struct timespec){0, MS}, NULL); }
static _Atomic bool looks;
/// Late, and does not look before it is told to, as in a long wait for a line.
static void *waits(void *unused) {
  wave_work own;
  if (BEGINS(&own, 1, MS)) {
    while (!atomic_load(&looks)) doze();
    for (;;) WAVE_LOOK(0);
  }
  wave_isolate_out(&own);
  wave_isolate_over(&own);
  return unused;
}
/// Meanwhile the helper rests from asking the others, again and again, and they still end when they are late. With a mistake
/// there it never does until the alarm.
static void rests(void) {
  eased = 0;
  pthread_t one = start(waits, NULL);
  while (eased < 4) doze();
  for_ever(MS, 2 * MS);
  looks = true;
  pthread_join(one, NULL);
}
/// Behind a short one the helper looks again by itself for a while, so the next need not wake it, also while one is open that has
/// long. How often it does is no matter of time: with a mistake there it rests until the alarm.
static void naps(void) {
  wave_work own, brief;
  for (int open = 0; open < 2; open++) {
    if (open) wave_isolate_in(&own, 1, 1000 * 1000 * MS);
    while (atomic_load(&wave_watch.next) - wave_moment() < 1000 * MS) doze();
    rested = 0;
    wave_isolate_in(&brief, 1, MS / 5);
    wave_isolate_out(&brief);
    wave_isolate_over(&brief);
    while (rested < NAPS / 2) doze();
  }
  wave_isolate_out(&own);
  wave_isolate_over(&own);
  // A long one may come right behind a short one, before the helper is awake.
  wave_watch_call(MS / 5);
  wave_watch_call(5000 * MS);
  CHECK(wave_watch.nap == MS / 5);
}
static void deadlines(void) {
  // Whoever is never told would wait for ever.
  alarm(PATIENCE);
  CHECK(!wave_watch.runs && freopen("/dev/null", "w", stderr));
  pthread_t all[THREADS];
  for (int i = 0; i < THREADS; i++) all[i] = start(hurries, (void *)(uintptr_t)(i + 1));
  for (int i = 0; i < THREADS; i++) pthread_join(all[i], NULL);
  CHECK(!wave_watch.all);
  for_ever(MS, INT64_MAX);
  // The helper looks a few times more before it goes to sleep, and then has to be woken.
  while (atomic_load(&wave_watch.next) != INT64_MAX) nanosleep(&(struct timespec){0, MS}, NULL);
  int64_t start = wave_moment();
  for_ever(5000 * MS, MS);
  // One that nobody woke would sleep for as long as it lingers. Elsewhere it needs no waking, and a busy machine may take that long.
  CHECK(wave_moment() - start < LINGERS / 10 * 9);
  rests();
  naps();
  // A child has no helper, and gets one.
  pid_t child = fork();
  if (!child) alarm(PATIENCE / 2), for_ever(MS, 2 * MS), _exit(0);
  int how;
  CHECK(waitpid(child, &how, 0) == child);
  if (how) printf("the child ended with %d, where %d is its alarm\n", how, SIGALRM);
  CHECK(!how);
  // The helper ends with nothing to do.
  for (int i = 0; i < 50 * PATIENCE; i++) {
    pthread_mutex_lock(&wave_watch.lock);
    bool runs = wave_watch.runs;
    pthread_mutex_unlock(&wave_watch.lock);
    if (!runs) return for_ever(MS, 2 * MS);
    nanosleep(&(struct timespec){0, 10000000}, NULL);
  }
  CHECK(!"the helper has ended");
}
#endif

static const struct { const char *name; void (*run)(void); } rows[] = {
#ifdef WAVE_ISOLATES
  {"isolates", isolates}, {"deadlines", deadlines},
#endif
  {"classes", classes}, {"threads", threads}, {"one_way", one_way}, {"ends", ends}, {"late", late}, {"gaps", gaps}, {"returns", returns}, {"grows", grows}, {"full", full}, {"too_much", too_much}, {"too_large", too_large},
};
int main(int count, char **args) {
  wave_paths = (const char *const[]){"t"};
  for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) if (count == 2 && !strcmp(args[1], rows[i].name)) return rows[i].run(), 0;
  return 2;
}