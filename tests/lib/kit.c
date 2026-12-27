// Calls `kit.wave`, and the same library again under the name `twin`.
#include "case.h"
#include "kit.h"
#include "twin.h"

static void values(void) {
  CHECK(kit_add(2, 3) == 5);
  CHECK(kit_numbers(-1, 2, -3, 4, -5, 6, -7, 8, 0.5f, 0.25, true, -9, 10) == 6.25);
  CHECK(kit_is_odd(4294967295u) && !kit_is_odd(2));
  kit_nothing();
  double mean = 7;
  CHECK(kit_mean((const double[]){1, 2, 6}, 3, &mean) == kit_ok && mean == 3);
  CHECK(kit_mean(NULL, 0, &mean) == kit_err_empty && mean == 3);
  static double many[1001];
  CHECK(kit_mean(many, 1001, &mean) == kit_err_too_long && mean == 3);
  CHECK(kit_given(NULL, 0) == 0 && kit_given((const int64_t[]){1, 2, 3, 4}, 4) == 10);
  int32_t some[] = {1, 2, 3};
  int64_t sum;
  CHECK(kit_words(some, 3, 40, 1, 2, &sum) == kit_ok && sum == 43 && some[0] == 3 && some[1] == 5 && some[2] == 7);
  CHECK(kit_words(NULL, 0, 40, 1, 2, &sum) == kit_ok && sum == 40);
  CHECK(kit_words(some, 3, 40, -1, 2, &sum) == kit_err_unknown && some[2] == 7);
  CHECK(kit_known(1) == kit_ok && kit_known(-1) == kit_err_unknown);
  kit_point p = {1, 2}, by = {10, 20};
  kit_shift(&p, &by);
  CHECK(p.x == 11 && p.y == 22 && kit_furthest((const kit_point[]){by, p, {0, 0}}, 3) == 33 && kit_furthest(NULL, 0) == 0);
  kit_grid g = {.class_ = 200, .rows = {{1, 2, 3}, {4, 5, 6}}, .corner = {1, 2}};
  CHECK(kit_turn(&g) == 21 && g.rows[1][2] == -6 && g.corner.x == 201 && g.corner.y == 2);
  CHECK(kit_half(-8) == -4 && kit_halves(12) == 0.75);
}

static void objects(void) {
  kit_counter *c = kit_counter_new(), *half = NULL;
  int64_t total = 0;
  CHECK(kit_counter_add(c, (const uint8_t *)"some text that is long", 22, 5, &total) == kit_ok && total == 5);
  CHECK(kit_counter_add(c, NULL, 0, 5, &total) == kit_err_empty && total == 5);
  CHECK(kit_counter_add(c, (const uint8_t *)"\xff", 1, 5, &total) == kit_err_unknown);
  CHECK(kit_counter_split(c, -1, &half) == kit_err_unknown && !half);
  CHECK(kit_counter_split(c, 70, &half) == kit_ok && half && half != c);
  CHECK(kit_counter_total(c) == 6 && kit_counter_total(half) == 71);
  kit_counter_free(c);
  CHECK(kit_counter_end(half) == 70);
  kit_mark *m = kit_mark_new(4);
  kit_mark_next(m);
  CHECK(kit_mark_of(m) == 5);
  kit_mark_free(m);
  kit_state *idle = kit_state_new(false), *busy = kit_state_new(true);
  CHECK(kit_state_len(idle) == 0 && kit_state_len(busy) == 7);
  kit_state_free(idle), kit_state_free(busy);
  kit_counter_free(NULL), kit_mark_free(NULL), kit_state_free(NULL), kit_chain_free(NULL);
  kit_chain *a = kit_chain_new(500), *b = kit_chain_new(500), *d = kit_chain_new(499);
  CHECK(kit_chain_same(a, b) && !kit_chain_same(a, d));
  kit_chain_free(a), kit_chain_free(b), kit_chain_free(d);
}

/// Two libraries that are the same but for their names know nothing of each other.
static void twins(void) {
  for (int i = 0; i < 100; i++) {
    kit_counter *a = kit_counter_new();
    twin_counter *b = twin_counter_new();
    int64_t n;
    CHECK(kit_counter_add(a, (const uint8_t *)"a", 1, i, &n) == kit_ok && n == i);
    CHECK(twin_counter_add(b, (const uint8_t *)"b", 1, 2 * i, &n) == twin_ok && n == 2 * i);
    CHECK(kit_churn(200) == twin_churn(200));
    kit_counter_free(a), twin_counter_free(b);
  }
}

#define THREADS 4
static void *rounds(void *with) {
  for (int i = 0; i < 200; i++) CHECK(kit_churn(300) == 25050);
  objects();
  twins();
  return with;
}
static void threads(void) {
  for (int i = 0; i < 5; i++) on_threads(THREADS, 0, rounds);
}

/// Nobody has called the library yet, and several threads do so at the same moment.
static atomic_int here;
static void *begins(void *with) {
  atomic_fetch_add(&here, 1);
  while (atomic_load(&here) < THREADS) {}
  CHECK(kit_churn(300) == 25050);
  return with;
}
static void first(void) { on_threads(THREADS, 0, begins); }

/// What a thread kept for itself is there for others once it has ended.
static void *once(void *with) { return kit_churn(100), kit_chain_free(kit_chain_new(40)), with; }
static void come_and_go(void) {
  for (int i = 0; i < 50; i++) on_threads(THREADS, 0, once);
  long before = most_memory();
  for (int i = 0; i < 2000; i++) on_threads(THREADS, 0, once);
  CHECK(most_memory() - before < 1 << 20);
}

/// What belongs to a thread is ended after it, when its shelves may be gone already.
static pthread_key_t kept;
static void ends(void *counter) { kit_counter_free(counter), CHECK(kit_churn(100) == 5050); }
static void *keeps(void *with) { return CHECK(!pthread_setspecific(kept, kit_counter_new())), kit_churn(100), with; }
static void at_thread_end(void) {
  // Destructors run in the order of their keys, on most systems.
  kit_churn(1);
  CHECK(!pthread_key_create(&kept, ends));
  for (int i = 0; i < 50; i++) on_threads(THREADS, 0, keeps);
  long before = most_memory();
  for (int i = 0; i < 1000; i++) on_threads(THREADS, 0, keeps);
  CHECK(most_memory() - before < 1 << 20);
}

/// One thread makes what another ends.
static kit_counter *_Atomic given[1000];
static void *makes(void *with) {
  int64_t n;
  for (int i = 0; i < 1000; i++) {
    kit_counter *c = kit_counter_new();
    if ((size_t)with % 2) CHECK(kit_counter_add(c, (const uint8_t *)"given", 5, 1, &n) == kit_ok);
    kit_counter_free(atomic_exchange(&given[i], c));
  }
  return with;
}
static void handed_over(void) {
  on_threads(THREADS, 0, makes);
  for (int i = 0; i < 1000; i++) kit_counter_free(given[i]);
}

static void quiet_signals(void) {
  signals before = signals_now();
  values(), objects();
  signals after = signals_now();
  same_signals(&before, &after);
}

/// Others hold the locks of the library at the moment of a fork.
static atomic_bool enough;
static void *busy(void *with) {
  while (!atomic_load(&enough)) {
    // Not of the thread, or glibc takes it from every stack, and small ones have no room for it.
    kit_counter *some[20000];
    for (int i = 0; i < 20000; i++) some[i] = kit_counter_new();
    for (int i = 0; i < 20000; i++) kit_counter_free(some[i]);
  }
  return with;
}
static void *new_thread(void *with) { return objects(), with; }
static void child(void) {
  objects();
  // What a new thread has first is what only the lock gives.
  on_threads(2, 0, new_thread);
  in_child(objects);
}
static void *forks(void *with) {
  if (with) return busy(with);
  // When the library is slow to begin, this is in the middle of it.
  usleep(3000);
  for (int i = 0; i < 60; i++) in_child(child);
  atomic_store(&enough, true);
  return with;
}
static void forked(void) { on_threads(THREADS, 0, forks); }

/// On a stack that the system knows nothing of.
static void handles(int signal) { (void)signal, CHECK(kit_deep(20) == 20 && kit_churn(100) == 5050); }
static void other_stack(void) {
  // Below all stacks, as programs lie in memory.
  static char room[1 << 18];
  stack_t other = {.ss_sp = room, .ss_size = sizeof room};
  struct sigaction how = {.sa_handler = handles, .sa_flags = SA_ONSTACK};
  CHECK(kit_deep(20) == 20 && !sigaltstack(&other, NULL) && !sigaction(SIGUSR1, &how, NULL));
  for (int i = 0; i < 10; i++) raise(SIGUSR1);
}

// ---- traps

static void deep_enough(void) { CHECK(kit_deep(9000) == 9000 && kit_deep_wide(500) > 0); }
static void *deep(void *with) { return kit_deep(50000), with; }
static void *deep_wide(void *with) { return kit_deep_wide(9000), with; }
static void *drops(void *with) { return kit_chain_free(with), with; }
static void trap_deep(void) { on_threads(1, 0, deep); }
static void trap_deep_small(void) { on_threads(1, 1 << 17, deep); }
static void trap_deep_wide(void) { on_threads(1, 0, deep_wide); }
static void deep_drop(void) {
  pthread_t thread;
  pthread_attr_t how;
  CHECK(!pthread_attr_init(&how) && !pthread_attr_setstacksize(&how, 1 << 18));
  CHECK(!pthread_create(&thread, &how, drops, kit_chain_new(200000)) && !pthread_join(thread, NULL));
}
static void trap_deep_same(void) { kit_chain *a = kit_chain_new(1000000), *b = kit_chain_new(1000000); kit_chain_same(a, b); }
static void trap_overflow(void) { kit_add(INT64_MAX, 1); }
static void trap_requires(void) { kit_half(3); }
static void trap_null_list(void) { kit_given(NULL, 1); }
static void trap_negative(void) { kit_given(&(int64_t){1}, -1); }
static void trap_too_long(void) { kit_given(&(int64_t){1}, INT64_MAX / 8); }
static void trap_null_struct(void) { kit_point p = {0, 0}; kit_shift(&p, NULL); }
static void trap_null_object(void) { kit_counter_total(NULL); }
static void trap_null_back(void) { kit_counter_end(NULL); }

/// Everything but the call and what it was changing goes on.
static const uint8_t *const A = (const uint8_t *)"a text that is long enough for a block";
static void survives(void) {
  int64_t n = 0;
  kit_counter *other = kit_counter_new(), *half = NULL;
  CHECK(!kit_last_trap());
  for (int i = 0; i < 50; i++) {
    kit_counter *c = kit_counter_new();
    CHECK(kit_counter_add(c, A, 38, 5, &n) == kit_ok && n == 5);
    CHECK(kit_counter_add(c, A, 38, INT64_MAX, &n) == kit_trapped && n == 5);
    CHECK(!strcmp(kit_last_trap()->message, "5 + 9223372036854775807 does not fit in `i64`") && kit_last_trap()->line == 86);
    CHECK(kit_counter_add(c, A, 38, 1, &n) == kit_trapped && strstr(kit_last_trap()->message, "that a trap left half changed"));
    CHECK(kit_counter_split(c, 1, &half) == kit_trapped && !half);
    kit_counter_free(c);
    CHECK(kit_counter_add(other, A, 38, 1, &n) == kit_ok && n == i + 1);
  }
  CHECK(kit_counter_total(other) == 100);
  kit_counter_free(other);
  int32_t some[] = {1, INT32_MAX, 3};
  CHECK(kit_words(some, 3, 0, 0, 2, &n) == kit_trapped && some[0] == 2 && some[2] == 3);
  double out = 7, v = 1;
  CHECK(kit_mean(NULL, 1, &out) == kit_trapped && kit_mean(&v, -1, &out) == kit_trapped && kit_mean(&v, 1, NULL) == kit_trapped && out == 7);
  CHECK(!strcmp(kit_last_trap()->message, "`mean` was called from outside with a null pointer for its result"));
}
/// The room of the queue has moved when the trap comes, and what C holds knows nothing of it.
static void survives_room(void) {
  static int64_t seen[100];
  int64_t n = 0;
  kit_queue *q = kit_queue_new(), *other = kit_queue_new();
  kit_point at = {0, 7};
  CHECK(kit_queue_join(q, &at, seen, 100, 40, &n) == kit_ok && n == 780 && at.x == 40 && kit_queue_join(other, &at, seen, 100, 3, &n) == kit_ok && n == 3);
  CHECK(kit_queue_join(q, &at, seen, INT64_MAX / 8, 1, &n) == kit_trapped && !strcmp(kit_last_trap()->message, "`queue_join` was called from outside with a length for `seen` that no list has"));
  CHECK(kit_queue_len(q, &n) == kit_ok && n == 40);
  CHECK(kit_queue_join(q, &at, seen, 100, 200, &n) == kit_trapped && n == 40 && !strcmp(kit_last_trap()->message, "index 100 is outside a length of 100"));
  CHECK(kit_queue_len(q, &n) == kit_trapped && strstr(kit_last_trap()->message, "that a trap left half changed"));
  CHECK(kit_queue_join(q, &at, seen, 100, 1, &n) == kit_trapped && n == 40);
  kit_queue_free(q);
  // What is lent beside it may be half written, and is still that of C.
  CHECK(at.x >= 43 && at.x <= 144 && at.y == 7 && seen[99] == 99);
  CHECK(kit_queue_join(other, &at, seen, 100, 2, &n) == kit_ok && n == 7 && kit_queue_len(other, &n) == kit_ok && n == 5);
  kit_queue_free(other);
}
static void *each_survives(void *with) { return survives(), with; }
static void survive_together(void) { on_threads(THREADS, 0, each_survives); }
static kit_counter *spoiled(void) {
  int64_t n;
  kit_counter *c = kit_counter_new();
  CHECK(kit_counter_add(c, A, 38, 5, &n) == kit_ok && kit_counter_add(c, A, 38, INT64_MAX, &n) == kit_trapped);
  return c;
}
static void trap_lost(void) { kit_counter_total(spoiled()); }
/// The way back of a call is gone with it.
static void trap_after(void) { spoiled(), trap_overflow(); }

static void told(const kit_trap *trap) { printf("%s|%u|%u\n", trap->message, trap->line, trap->column), fflush(stdout); }
static void traps_again(const kit_trap *trap) { (void)trap, puts("hook"), fflush(stdout), kit_half(3); }
static void hook(void) { twin_on_trap(NULL), kit_on_trap(told), trap_requires(); }
static void hook_traps(void) { kit_on_trap(traps_again), trap_requires(); }
static void hook_gone(void) { kit_on_trap(told), kit_on_trap(NULL), trap_requires(); }
static void hook_in_call(void) { kit_on_trap(told), spoiled(); }
static void hook_in_call_traps(void) { kit_on_trap(traps_again), spoiled(); }
static void slow(const kit_trap *trap) { told(trap), usleep(200000); }
static void *all_trap(void *with) { return kit_half(3), with; }
static void trap_together(void) { kit_on_trap(slow), on_threads(THREADS, 0, all_trap); }
/// Another thread is about to say something, and does so for longer than a case may take.
static void *holds_line(void *with) { return flockfile(stdout), atomic_store(&here, 1), sleep(200), with; }
static void trap_line_held(void) {
  pthread_t thread;
  CHECK(!pthread_create(&thread, NULL, holds_line, NULL));
  while (!atomic_load(&here)) usleep(100);
  trap_requires();
}

#define CASE(NAME) {#NAME, NAME}
static const one_case cases[] = {
  CASE(values), CASE(objects), CASE(twins), CASE(threads), CASE(first), CASE(come_and_go), CASE(at_thread_end), CASE(handed_over), CASE(quiet_signals), CASE(forked), CASE(other_stack),
  CASE(deep_enough), CASE(trap_deep), CASE(trap_deep_small), CASE(trap_deep_wide), CASE(deep_drop), CASE(trap_deep_same), CASE(trap_overflow), CASE(trap_requires), CASE(trap_null_list),
  CASE(trap_negative), CASE(trap_too_long), CASE(trap_null_struct), CASE(trap_null_object), CASE(trap_null_back), CASE(hook), CASE(hook_traps), CASE(hook_gone), CASE(hook_in_call), CASE(hook_in_call_traps),
  CASE(survives), CASE(survives_room), CASE(survive_together), CASE(trap_lost), CASE(trap_after),
  CASE(trap_together), CASE(trap_line_held),
};
int main(int argc, char **argv) { return run_case(cases, sizeof cases / sizeof *cases, argc, argv); }
