// What a call of an export costs, against the same function in C, both compiled alone at -O3. `cost.sh` runs it.
#include "stats.h"
#include <stdio.h>
#include <time.h>

int64_t plain_add(int64_t a, int64_t b);
int32_t plain_mean(const double *v, int64_t v_len, double *out);
void plain_shift(stats_point *p, const stats_point *by);
stats_counter *plain_counter_new(void);
void plain_counter_free(stats_counter *c);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
enum { ROUNDS = 15, CALLS = 5000000 };
/// The best round, in nanoseconds a call. The two take turns, so that whatever else runs slows both.
#define COMPARE(NAME, WAVE, PLAIN) do { \
  double wave = 1e9, plain = 1e9; \
  for (int r = 0; r < ROUNDS; r++) { \
    double t0 = now(); \
    for (int64_t i = 0; i < CALLS; i++) { WAVE; } \
    double t1 = now(); \
    for (int64_t i = 0; i < CALLS; i++) { PLAIN; } \
    double t2 = now(); \
    if (t1 - t0 < wave) wave = t1 - t0; \
    if (t2 - t1 < plain) plain = t2 - t1; \
  } \
  printf("%-25s %6.2f ns, in C %6.2f ns\n", NAME, wave / CALLS, plain / CALLS); \
} while (0)

int main(void) {
  int64_t sum = 0;
  static double many[1000];
  double v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, out;
  stats_point p = {0, 0}, by = {1e-9, 1e-9};
  COMPARE("two numbers", sum = stats_add(sum, 1), sum = plain_add(sum, 1));
  // `sum` adds in eight lanes, so this compares two ways to add as well.
  COMPARE("the mean of 1000 doubles", stats_mean(many, 1000, &out), plain_mean(many, 1000, &out));
  COMPARE("the mean of 8 doubles", stats_mean(v, 8, &out), plain_mean(v, 8, &out));
  COMPARE("two structs", stats_shift(&p, &by), plain_shift(&p, &by));
  COMPARE("one made and freed", stats_counter_free(stats_counter_new()), plain_counter_free(plain_counter_new()));
  return sum == 0;
}
