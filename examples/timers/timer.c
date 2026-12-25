#include "timer.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <time.h>

struct timer { int64_t millis; void (*on)(void *, int64_t); void *with; atomic_bool stopped; };

static void *ticks(void *p) {
  timer *t = p;
  for (int64_t before = 0;; before++) {
    nanosleep(&(struct timespec){t->millis / 1000, t->millis % 1000 * 1000000}, NULL);
    bool last = atomic_load(&t->stopped);
    t->on(t->with, before);
    if (last) return free(t), NULL;
  }
}
timer *timer_start(int64_t millis, void (*on)(void *, int64_t), void *with) {
  timer *t = malloc(sizeof *t);
  pthread_t thread;
  if (!t) abort();
  t->millis = millis, t->on = on, t->with = with;
  atomic_init(&t->stopped, false);
  if (pthread_create(&thread, NULL, ticks, t)) abort();
  pthread_detach(thread);
  return t;
}
void timer_stop(timer *t) { atomic_store(&t->stopped, true); }
