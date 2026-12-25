// What it takes to wake a thread that sleeps, and to be woken by it again: half a round trip. macOS only.
//   cc -O2 wake.c -o wake && ./wake cond && ./wake kqueue; go run wake.go; go run wake.go locked
// Nanoseconds of three runs on an Apple M2 Pro, load 9 to 12, so a trial:
//   cond 2795 2823 2914; kqueue 2449 2136 2141; go 150 140 131; go with both bound to a thread 17306 16911 16603
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/event.h>
#include <time.h>
enum { ROUNDS = 100000 };
typedef struct { pthread_mutex_t lock; pthread_cond_t more; int kq; _Atomic long given; long taken; _Atomic int sleeps; } side;
static side a = {.lock = PTHREAD_MUTEX_INITIALIZER, .more = PTHREAD_COND_INITIALIZER}, b = {.lock = PTHREAD_MUTEX_INITIALIZER, .more = PTHREAD_COND_INITIALIZER};
static int by_kqueue;
static void give(side *s) {
  s->given++;
  if (!atomic_exchange(&s->sleeps, 0)) return;
  if (by_kqueue) { struct kevent e; EV_SET(&e, 0, EVFILT_USER, 0, NOTE_TRIGGER, 0, 0); kevent(s->kq, &e, 1, 0, 0, 0); return; }
  pthread_mutex_lock(&s->lock); pthread_cond_signal(&s->more); pthread_mutex_unlock(&s->lock);
}
static void take(side *s) {
  while (s->given == s->taken) {
    if (by_kqueue) {
      s->sleeps = 1;
      if (s->given != s->taken) { s->sleeps = 0; break; }
      struct kevent e; kevent(s->kq, 0, 0, &e, 1, 0);
    } else {
      pthread_mutex_lock(&s->lock);
      s->sleeps = 1;
      while (s->given == s->taken) pthread_cond_wait(&s->more, &s->lock);
      s->sleeps = 0;
      pthread_mutex_unlock(&s->lock);
    }
  }
  s->taken++;
}
static void *other(void *u) { for (int i = 0; i < ROUNDS; i++) take(&b), give(&a); return u; }
int main(int n, char **v) {
  by_kqueue = !strcmp(v[1], "kqueue");
  side *both[] = {&a, &b};
  for (int i = 0; i < 2; i++) { both[i]->kq = kqueue(); struct kevent e; EV_SET(&e, 0, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, 0); kevent(both[i]->kq, &e, 1, 0, 0, 0); }
  pthread_t t; pthread_create(&t, 0, other, 0);
  struct timespec x, y; clock_gettime(CLOCK_MONOTONIC, &x);
  for (int i = 0; i < ROUNDS; i++) give(&b), take(&a);
  clock_gettime(CLOCK_MONOTONIC, &y); pthread_join(t, 0);
  printf("%s %.0f ns\n", v[1], ((y.tv_sec - x.tv_sec) * 1e9 + (y.tv_nsec - x.tv_nsec)) / ROUNDS / 2);
}
