// Hand-written: the C that Wave would emit for stats.src.
#include <stdio.h>
#include <stdlib.h>
#include "stats.h"
#define API __attribute__((visibility("default")))
typedef struct { int stop; } ctx;
static ctx host;   // C has no task context, so exports use this one; its address is a link-time constant
__attribute__((noreturn, cold, noinline)) static void trap(const char *w) { fprintf(stderr, "wave trap: %s\n", w); abort(); }
static inline int64_t add(ctx *c, int64_t a, int64_t b) { (void)c; int64_t r; if (__builtin_expect(__builtin_add_overflow(a, b, &r), 0)) trap("integer overflow"); return r; }
struct stats_counter { int64_t total, calls; };
API int64_t stats_add(int64_t a, int64_t b) { return add(&host, a, b); }
API int32_t stats_mean(const double *v, int64_t n, double *out) {
  if (__builtin_expect(n < 0 || (!v && n), 0)) trap("bad slice from C");
  if (n == 0) return stats_err_empty;
  double t = 0; for (int64_t i = 0; i < n; i++) t += v[i];
  *out = t / (double)n; return stats_ok;
}
API void stats_shift(stats_point *restrict p, const stats_point *restrict by) { p->x += by->x; p->y += by->y; }
API stats_counter *stats_counter_new(void) { stats_counter *c = malloc(sizeof *c); if (!c) trap("out of memory"); *c = (stats_counter){0, 0}; return c; }
API int64_t stats_counter_add(stats_counter *c, int64_t n) { c->total = add(&host, c->total, n); c->calls = add(&host, c->calls, 1); return c->total; }
API void stats_counter_free(stats_counter *c) { free(c); }
