// The same ring for a number and a text of 32 bytes together, which is freed when it owns something.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef struct { int64_t due; char *text; int64_t len, cap; } T;
typedef struct { T *data; int64_t cap, start, count; } ring;
static void grow(ring *r) { T *n = malloc(2 * r->cap * sizeof(T)); for (int64_t i = 0; i < r->count; i++) { int64_t at = r->start + i; n[i] = r->data[at < r->cap ? at : at - r->cap]; } free(r->data); r->data = n; r->cap *= 2; r->start = 0; }
static inline void push(ring *r, T x) { if (r->count == r->cap) grow(r); int64_t at = r->start + r->count; r->data[at < r->cap ? at : at - r->cap] = x; r->count++; }
static inline int pop(ring *r, T *x) { if (!r->count) return 0; *x = r->data[r->start]; if (++r->start == r->cap) r->start = 0; r->count--; return 1; }
int main(int c, char **v) { int64_t keep = atoll(v[1]); ring r = {malloc(8 * sizeof(T)), 8, 0, 0}; struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
 for (int64_t i = 0; i < keep; i++) push(&r, (T){i, "", 0, 0}); uint64_t sum = 0; T x; for (int64_t i = 0; i < 100000000; i++) { push(&r, (T){i, "", 0, 0}); if (pop(&r, &x)) sum = sum * 31 + x.due, free(x.cap ? x.text : 0); }
 clock_gettime(CLOCK_MONOTONIC, &b); printf("%lld %lld %lld us\n", (long long)sum, (long long)r.count, (long long)((b.tv_sec - a.tv_sec) * 1000000 + (b.tv_nsec - a.tv_nsec) / 1000)); }
