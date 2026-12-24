// What Wave would emit for a call into C: the real header is included and the function is called directly.
#include <stdio.h>
#include <time.h>
#include "lib.h"
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
int main(void) {
  enum { N = 200000000 }; double best = 1e18, bn = 1e18; int64_t t = 0; double d = 0;
  for (int r = 0; r < 5; r++) {
    double s = now(); for (int64_t i = 0; i < N; i++) { t = lib_add(t, i); __asm__ volatile("" : "+r"(t)); } double e = now() - s; if (e < best) best = e;
    point p = {1, 2}; s = now(); for (int64_t i = 0; i < N; i++) { p.x += 1; d += lib_norm(&p); __asm__ volatile("" : "+w"(d)); } e = now() - s; if (e < bn) bn = e;
  }
  printf("scalar call %.2f ns   struct by pointer %.2f ns   (%lld %.0f)\n", best / N, bn / N, (long long)t, d > 0 ? 1.0 : 0.0);
}
