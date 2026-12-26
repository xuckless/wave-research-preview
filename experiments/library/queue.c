// The queue as a ring, for whole numbers.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef struct { int64_t *data; int64_t cap, start, count; } ring;
static void grow(ring *r) { int64_t *n = malloc(2 * r->cap * 8); for (int64_t i = 0; i < r->count; i++) { int64_t at = r->start + i; n[i] = r->data[at < r->cap ? at : at - r->cap]; } free(r->data); r->data = n; r->cap *= 2; r->start = 0; }
static inline void push(ring *r, int64_t x) { if (r->count == r->cap) grow(r); int64_t at = r->start + r->count; r->data[at < r->cap ? at : at - r->cap] = x; r->count++; }
static inline int pop(ring *r, int64_t *x) { if (!r->count) return 0; *x = r->data[r->start]; if (++r->start == r->cap) r->start = 0; r->count--; return 1; }
int main(int c, char **v) { int64_t keep = atoll(v[1]); ring r = {malloc(64), 8, 0, 0}; struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
 for (int64_t i = 0; i < keep; i++) push(&r, i); uint64_t sum = 0; int64_t x; for (int64_t i = 0; i < 100000000; i++) { push(&r, i); if (pop(&r, &x)) sum = sum * 31 + x; }
 clock_gettime(CLOCK_MONOTONIC, &b); printf("%lld %lld %lld us\n", (long long)sum, (long long)r.count, (long long)((b.tv_sec - a.tv_sec) * 1000000 + (b.tv_nsec - a.tv_nsec) / 1000)); }
