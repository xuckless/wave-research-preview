#include "later.h"
#include <pthread.h>
#include <setjmp.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

int64_t later_now(later_ask ask, void *with, int64_t n, int64_t times) {
  int64_t sum = 0;
  while (times-- > 0) sum += ask(with, n);
  return sum;
}

typedef struct { later_ask ask; void *with; int64_t n, got; } call;
static void *run(void *p) {
  call *c = p;
  c->got = c->ask(c->with, c->n);
  return NULL;
}
int64_t later_there(later_ask ask, void *with, int64_t n) {
  call c = {ask, with, n, 0};
  pthread_t thread;
  if (pthread_create(&thread, NULL, run, &c)) abort();
  pthread_join(thread, NULL);
  return c.got;
}

static struct { later_ask ask; void *with; } kept;
void later_keep(later_ask ask, void *with) { kept.ask = ask, kept.with = with; }
int64_t later_kept(int64_t n) { return kept.ask(kept.with, n); }

void later_mix(later_ask ask, void *with) { (void)with, kept.ask = ask; }
int64_t later_borrow(later_ask ask, void *with, int64_t n, int there) {
  later_keep(ask, with);
  return there ? later_there(ask, with, n) : ask(with, n);
}
int64_t later_small(later_ask ask, void *with, int64_t n) {
  call c = {ask, with, n, 0};
  pthread_t thread;
  pthread_attr_t how;
  if (pthread_attr_init(&how) || pthread_attr_setstacksize(&how, 1 << 18) || pthread_create(&thread, &how, run, &c)) abort();
  pthread_join(thread, NULL);
  return c.got;
}
int64_t later_forked(later_ask ask, void *with, int64_t n) {
  pid_t child = fork();
  if (!child) _exit((int)ask(with, n));
  int how = 0;
  return waitpid(child, &how, 0) == child && WIFEXITED(how) ? WEXITSTATUS(how) : -2;
}

static jmp_buf back;
int64_t later_caught(later_ask ask, void *with, int64_t n) { return setjmp(back) ? -7 : ask(with, n); }
void later_jump(void) { longjmp(back, 1); }

struct later_threads {
  void (*on)(void *, const later_event *, const uint8_t *, int64_t);
  void *with;
  int64_t times;
  _Atomic int64_t called;
  _Atomic int number;
  int threads;
  pthread_t all[];
};
static void *many(void *p) {
  later_threads *all = p;
  later_event what = {0, atomic_fetch_add(&all->number, 1)};
  for (int64_t i = 0; i < all->times; i++) {
    what.code = (int32_t)i;
    all->on(all->with, &what, (const uint8_t *)"event", 5);
    atomic_fetch_add(&all->called, 1);
  }
  return NULL;
}
later_threads *later_start(void (*on)(void *, const later_event *, const uint8_t *, int64_t), void *with, int threads, int64_t times) {
  later_threads *all = calloc(1, sizeof *all + (size_t)threads * sizeof(pthread_t));
  all->on = on, all->with = with, all->times = times, all->threads = threads;
  for (int i = 0; i < threads; i++) if (pthread_create(&all->all[i], NULL, many, all)) abort();
  return all;
}
void later_leave(void (*on)(void *, const later_event *, const uint8_t *, int64_t), void *with) {
  static later_threads one;
  pthread_t thread;
  one.on = on, one.with = with, one.times = 1;
  if (pthread_create(&thread, NULL, many, &one) || pthread_detach(thread)) abort();
}
int64_t later_end(later_threads *all) {
  for (int i = 0; i < all->threads; i++) pthread_join(all->all[i], NULL);
  int64_t called = all->called;
  free(all);
  return called;
}

static struct { pthread_mutex_t lock; pthread_cond_t turn; int inside, over; pthread_t thread; call c; } held = {.lock = PTHREAD_MUTEX_INITIALIZER, .turn = PTHREAD_COND_INITIALIZER};
void later_hold(later_ask ask, void *with, int64_t n) {
  held.c = (call){ask, with, n, 0}, held.inside = held.over = 0;
  if (pthread_create(&held.thread, NULL, run, &held.c)) abort();
  pthread_mutex_lock(&held.lock);
  while (!held.inside) pthread_cond_wait(&held.turn, &held.lock);
  pthread_mutex_unlock(&held.lock);
}
void later_inside(void) {
  pthread_mutex_lock(&held.lock);
  held.inside = 1;
  pthread_cond_broadcast(&held.turn);
  while (!held.over) pthread_cond_wait(&held.turn, &held.lock);
  pthread_mutex_unlock(&held.lock);
}
void later_rest(int64_t millis) { usleep((useconds_t)millis * 1000); }
int64_t later_let_go(void) {
  pthread_mutex_lock(&held.lock);
  held.over = 1;
  pthread_cond_broadcast(&held.turn);
  pthread_mutex_unlock(&held.lock);
  pthread_join(held.thread, NULL);
  return held.c.got;
}
