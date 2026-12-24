// Works as C and as C++.
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "stats.h"
#ifdef __cplusplus
extern "C"
#endif
int64_t plain_add(int64_t a, int64_t b);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
#define TIME(out, f) do { out = 1e18; for (int r = 0; r < 7; r++) { int64_t t = 0; double s = now(); for (int64_t i = 0; i < N; i++) { t = f(t, i); __asm__ volatile("" : "+r"(t)); } double e = (now() - s) / N; if (e < out) out = e; } } while (0)
int main(int argc, char **argv) {
  double v[] = {1, 2, 6}, m = 0; stats_point p = {1, 1}, q = {2, 3}; stats_counter *c = stats_counter_new();
  if (argc > 1 && !strcmp(argv[1], "trap")) { stats_add(INT64_MAX, 1); return 0; }
  int ok = stats_mean(v, 3, &m) == 0 && m == 3 && stats_mean(v, 0, &m) == stats_err_empty; stats_shift(&p, &q); ok &= p.x == 3 && p.y == 4;
  stats_counter_add(c, 5); ok &= stats_counter_add(c, 7) == 12; stats_counter_free(c);
  enum { N = 100000000 }; double a, b; TIME(a, plain_add); TIME(b, stats_add);
  printf("%s   call to plain C %.2f ns, call to the export %.2f ns\n", ok ? "ok" : "WRONG", a, b); return !ok;
}
