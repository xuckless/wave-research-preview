#include <stdint.h>
#include <stdlib.h>
typedef struct { const int *stop; uint32_t at; const void *ring[16]; } ctx;
static const int never = 0;
struct stats_counter { int64_t total, calls; };
__attribute__((noinline)) static int64_t body(ctx *x, struct stats_counter *c, int64_t n) { if (*x->stop) abort(); int64_t r; if (__builtin_add_overflow(c->total, n, &r)) abort(); return c->total = r; }
static ctx host = { &never };
int64_t add_fixed(struct stats_counter *c, int64_t n) { return body(&host, c, n); }
int64_t add_stack(struct stats_counter *c, int64_t n) { ctx x; x.stop = &never; x.at = 0; return body(&x, c, n); }
int64_t add_inline(int64_t a, int64_t b) { ctx x; x.stop = &never; x.at = 0; (void)x; int64_t r; if (__builtin_add_overflow(a, b, &r)) abort(); return r; }
