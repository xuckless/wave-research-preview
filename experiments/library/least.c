// The same queue with the hole that others move into, for an i64 or, with -DBIG, a number and a text of 24 bytes.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef BIG
typedef struct { int64_t due; char *text; int64_t len, cap; } T;
static inline int cmp(const T *a, const T *b) { if (a->due != b->due) return a->due < b->due ? -1 : 1; int64_t n = a->len < b->len ? a->len : b->len; int c = memcmp(a->text, b->text, n); return c ? c : a->len < b->len ? -1 : a->len > b->len; }
static inline int le(const T *a, const T *b) { return cmp(a, b) <= 0; }
static inline T make(uint64_t x) { return (T){x >> 20, "name", 4, 0}; }
#define KEY(x) (x).due
#else
typedef int64_t T;
static inline int le(const T *a, const T *b) { return *a <= *b; }
static inline T make(uint64_t x) { return x >> 20; }
#define KEY(x) (x)
#endif
typedef struct { T *data; int64_t len, cap; } heap;
static void push(heap *h, T x) { if (h->len == h->cap) h->data = realloc(h->data, (h->cap = h->cap * 2 + 4) * sizeof(T)); int64_t i = h->len++; T *v = h->data;
 while (i > 0) { int64_t up = (i - 1) / 2; if (le(&v[up], &x)) break; v[i] = v[up]; i = up; } v[i] = x; }
static int pop(heap *h, T *out) { if (!h->len) return 0; T *v = h->data, last = v[--h->len]; if (!h->len) { *out = last; return 1; } *out = v[0]; int64_t i = 0;
 while (2 * i + 1 < h->len) { int64_t k = 2 * i + 1; if (k + 1 < h->len && !le(&v[k], &v[k + 1])) k++; if (le(&last, &v[k])) break; v[i] = v[k]; i = k; } v[i] = last; return 1; }
int main(int c, char **a) { int64_t keep = atoll(a[1]); struct timespec s, e; clock_gettime(CLOCK_MONOTONIC, &s); heap h = {0}; uint64_t x = 1, sum = 0;
 for (int64_t i = 0; i < keep; i++) { x = x * 6364136223846793005u + 1442695040888963407u; push(&h, make(x)); }
 for (int64_t i = 0; i < 20000000; i++) { x = x * 6364136223846793005u + 1442695040888963407u; push(&h, make(x)); T y; if (pop(&h, &y)) sum = sum * 31 + KEY(y); }
 clock_gettime(CLOCK_MONOTONIC, &e); printf("%lld %lld %lld us\n", (long long)sum, (long long)h.len, (long long)((e.tv_sec - s.tv_sec) * 1000000 + (e.tv_nsec - s.tv_nsec) / 1000)); }
