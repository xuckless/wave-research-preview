#include "calls.h"
#include <pthread.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
double calls_with(int64_t (*ask)(void *, int64_t), void *with, int64_t times) {
  double from = now();
  for (int64_t i = 0; i < times; i++) ask(with, i & 1);
  return (now() - from) / (double)times;
}
double calls_alone(int64_t (*ask)(int64_t), int64_t times) {
  double from = now();
  for (int64_t i = 0; i < times; i++) ask(i & 1);
  return (now() - from) / (double)times;
}
typedef struct { int64_t (*ask)(void *, int64_t); void *with; int64_t times; } part;
static void *run(void *p) { part *a = p; return calls_with(a->ask, a->with, a->times), p; }
double calls_on(int64_t (*ask)(void *, int64_t), void *with, int64_t times, int64_t threads) {
  pthread_t all[16];
  part a = {ask, with, times};
  double from = now();
  for (int64_t i = 0; i < threads && i < 16; i++) pthread_create(&all[i], 0, run, &a);
  for (int64_t i = 0; i < threads && i < 16; i++) pthread_join(all[i], 0);
  return (now() - from) / (double)times;
}
