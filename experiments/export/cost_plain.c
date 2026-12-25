// What `stats.wave` does, written in C. It looks for an overflow as Wave does, and not for a null pointer.
#include "stats.h"
#include <stdlib.h>

int64_t plain_add(int64_t a, int64_t b) {
  int64_t sum;
  if (__builtin_expect(__builtin_add_overflow(a, b, &sum), 0)) abort();
  return sum;
}
int32_t plain_mean(const double *v, int64_t v_len, double *out) {
  if (v_len == 0) return stats_err_empty;
  double sum = 0;
  for (int64_t i = 0; i < v_len; i++) sum += v[i];
  *out = sum / (double)v_len;
  return stats_ok;
}
void plain_shift(stats_point *p, const stats_point *by) { p->x += by->x, p->y += by->y; }
stats_counter *plain_counter_new(void) { return calloc(1, 16); }
void plain_counter_free(stats_counter *c) { free(c); }
