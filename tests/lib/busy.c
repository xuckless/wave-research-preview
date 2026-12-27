// Calls `busy.wave`: its loops, tasks, files and lookups, from threads that it did not make.
#include "case.h"
#include "busy.h"
#include <fcntl.h>
#include <time.h>

// The library has C of its own with these names, and neither takes the other for it.
#ifndef BOTH_IN_ONE
int64_t back(int64_t n);
int64_t back(int64_t n) { return (void)n, -1; }
bool is_somewhere(const uint8_t *p, int64_t n);
bool is_somewhere(const uint8_t *p, int64_t n) { return (void)p, (void)n, false; }
int count = 7;
#else
static int count = 7;
#endif

static void own_c(void) {
  CHECK(busy_there(3) == 3 && busy_count() == 1 && busy_count() == 2 && count == 7);
  CHECK(busy_arch(0, sizeof(int64_t)) == 8);
}

static void nested(void) { CHECK(busy_there(200) == 200); }
static void *without_end(void *with) { return busy_there(INT64_MAX), with; }
static void trap_nested(void) { on_threads(1, 1 << 18, without_end); }

static int64_t squares(int64_t n) { return (n - 1) * n * (2 * n - 1) / 6; }
static void *loops(void *with) {
  for (int i = 0; i < 50; i++) CHECK(busy_squares(1000 + i) == squares(1000 + i));
  CHECK(busy_deep_items(32, 10) == 32 * 10);
  return with;
}
static void many_loops(void) {
  on_threads(4, 0, loops);
  on_threads(4, 1 << 18, loops);
}
static void trap_item(void) { busy_traps_in_item(63); }
/// Whichever thread it was, the one that called has the number and what happened.
static void item_stops(void) {
  for (int i = 0; i < 50; i++) {
    int64_t last = 0;
    CHECK(busy_stops_in_item(i % 2) == busy_trapped && strstr(busy_last_trap()->message, "this assertion is false"));
    CHECK(sscanf(strstr(busy_last_trap()->message, "are "), "are %lld", (long long *)&last) == 1 && last == i % 2);
    CHECK(busy_squares(1000) == squares(1000) && busy_stops_in_item(2) == busy_ok);
  }
}
/// The system refuses what the library begins with. That is no trap of one call, since the next would find nothing begun.
static void trap_begins(void) {
  pthread_key_t key;
  while (!pthread_key_create(&key, NULL));
  busy_stops_in_item(2);
}
/// What traps below C ends no call above that C.
static void within_c(void) {
  int64_t got = 0;
  CHECK(busy_through(0, &got) == busy_ok && got == busy_trapped);
}
/// A state that a call was using when it trapped is never seen again, half changed as it may be. Nor does C wait for it.
static void hook_lost(void) {
  int64_t got = 0;
  CHECK(busy_holds_state(1, &got) == busy_trapped && got == 0 && busy_asks_kept() == -1);
  // The next one is as good as new, until it is closed.
  CHECK(busy_holds_state(2, &got) == busy_ok && got == 5 && busy_asks_kept() == -1);
}
static void trap_within(void) { int64_t got; busy_through(1, &got); }
static void trap_called_back(void) { int64_t got; busy_through(2, &got); }
/// The caller has room for so much, and a hand has not. Meanwhile it has taken the other item.
static void *deep_items(void *with) { return busy_deep_items(2, 9000), with; }
static void trap_deep_item(void) {
  // Below that of the hand, so that its end is none for the hand.
  static _Alignas(1 << 14) char room[100 << 20];
  pthread_t thread;
  pthread_attr_t how;
  CHECK(!pthread_attr_init(&how) && !pthread_attr_setstack(&how, room, sizeof room));
  CHECK(!pthread_create(&thread, &how, deep_items, NULL) && !pthread_join(thread, NULL));
}

static int64_t size_of(const char *path, int64_t *size) { return busy_size_of((const uint8_t *)path, (int64_t)strlen(path), size); }
static void *tasks(void *with) {
  busy_pile *p = busy_pile_new();
  int64_t size = -1;
  for (int i = 0; i < 20; i++) {
    CHECK(busy_relay(p, 100) == 4950 + i + 1);
    CHECK(size_of(__FILE__, &size) == busy_ok && size > 1000);
    CHECK(size_of("/nowhere at all", &size) == busy_err_missing && size > 1000);
    CHECK(busy_rest(i % 3) >= i % 3);
  }
  busy_pile_free(p);
  return with;
}
static void many_tasks(void) {
  for (int i = 0; i < 3; i++) on_threads(8, 0, tasks);
}

/// The first number that no open file has.
static int next_file(void) {
  int file = dup(1);
  close(file);
  return file;
}
static void files_come_back(void) {
  tasks(NULL);
  int before = next_file();
  many_tasks();
  CHECK(next_file() == before);
}

/// Whoever asked for a name is gone when the answer comes, and so is its thread.
static void *gives_up(void *with) { return busy_give_up((size_t)with % 3), with; }
static void given_up(void) {
  for (int i = 0; i < 20; i++) on_threads(8, 0, gives_up);
  tasks(NULL);
  usleep(300000);
}

static void quiet_signals(void) {
  signals before = signals_now();
  tasks(NULL), loops(NULL);
  signals after = signals_now();
  same_signals(&before, &after);
}

/// A signal of the process never comes to a thread of the library.
static pthread_t ours;
static atomic_int wrong, right;
static void handles(int signal) { (void)signal, atomic_fetch_add(pthread_equal(pthread_self(), ours) ? &right : &wrong, 1); }
static void signals_stay(void) {
  ours = pthread_self();
  tasks(NULL), loops(NULL);
  signal(SIGUSR1, handles);
  sigset_t one;
  sigemptyset(&one), sigaddset(&one, SIGUSR1);
  // Only a thread that does not hold it back can get it now.
  pthread_sigmask(SIG_BLOCK, &one, NULL);
  kill(getpid(), SIGUSR1);
  usleep(100000);
  CHECK(!wrong && !right);
  pthread_sigmask(SIG_UNBLOCK, &one, NULL);
  usleep(1000);
  CHECK(!wrong && right == 1);
}

static void *hooks(void *with) {
  for (int i = 0; i < 20; i++) CHECK(busy_from_threads(50));
  return with;
}
static void many_hooks(void) { on_threads(4, 0, hooks); }

static atomic_bool enough;
/// How much was done beside the child that runs now. One that hangs has ten seconds, and Linux takes back what each
/// io_uring had only seconds after it is closed, so without an end here it comes to gigabytes.
static atomic_int beside;
static void *works(void *with) {
  while (!atomic_load(&enough))
    if (atomic_fetch_add(&beside, 1) < 100) loops(with), tasks(with), hooks(with);
    else usleep(1000);
  return with;
}
static void child(void) { loops(NULL), tasks(NULL), hooks(NULL), loops(NULL); }
static void *forks(void *with) {
  if (with) return works(with);
  for (int i = 0; i < 25; i++) atomic_store(&beside, 0), in_child(child);
  atomic_store(&enough, true);
  return with;
}
static void forked(void) { on_threads(3, 0, forks); }
/// Where a loop has two threads, one in a child has them too, though those of its parent are gone.
static void meets(void) { CHECK(busy_meet(60000)); }
static void hands_of_child(void) {
  if (busy_meet(60000)) in_child(meets);
}
/// Here a helper waits for the next call, and a child does not have it. Its only call needs one of its own.
static void asks(void) {
  int64_t names = -1;
  CHECK(busy_names_in((const uint8_t *)".", 1, &names) == busy_ok && names >= 0);
}
static void helpers_of_child(void) { asks(), usleep(100000), in_child(asks); }

static void nothing_handed_on(void) { CHECK(busy_hand_on(NULL, 0) && busy_hand_on((const uint8_t *)"a", 1)); }

/// Lines of several threads are whole.
static void *says(void *with) {
  for (int i = 0; i < 200; i++) busy_say(i);
  return with;
}
static void lines(void) { on_threads(4, 0, says), fflush(stdout); }
static void said_before_trap(void) { busy_part_of_line(1), trap_item(); }

static void *once(void *with) { return busy_say_long(100), busy_rest(0), with; }
static void come_and_go(void) {
  int quiet = open("/dev/null", O_WRONLY);
  CHECK(dup2(quiet, 1) == 1);
  for (int i = 0; i < 50; i++) on_threads(4, 0, once);
  long before = most_memory();
  for (int i = 0; i < 2000; i++) on_threads(4, 0, once);
  CHECK(most_memory() - before < 1 << 20);
}

#define CASE(NAME) {#NAME, NAME}
static const one_case cases[] = {
  CASE(own_c), CASE(nested), CASE(trap_nested), CASE(many_loops), CASE(trap_item), CASE(item_stops), CASE(trap_begins), CASE(within_c), CASE(hook_lost), CASE(trap_within), CASE(trap_called_back), CASE(trap_deep_item), CASE(many_hooks), CASE(many_tasks), CASE(files_come_back), CASE(given_up), CASE(quiet_signals),
  CASE(signals_stay), CASE(forked), CASE(hands_of_child), CASE(helpers_of_child), CASE(nothing_handed_on), CASE(lines), CASE(said_before_trap), CASE(come_and_go),
};
int main(int argc, char **argv) { return run_case(cases, sizeof cases / sizeof *cases, argc, argv); }
