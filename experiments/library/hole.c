// What a hole would gain `heap`, before it is built: least.c with the checks that safe code needs. Prints as least.c does.
//   -DV=1 swaps, as src/std/heap.wave does   -DV=2 a hole whose place is known to be inside   -DBIG as in least.c
//   for v in 1 2; do clang -O3 -w -march=x86-64-v3 -DV=$v hole.c -o hole$v && ./hole$v 1000; done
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

#include <stdlib.h>
#define CK(i,n) do { if (__builtin_expect((uint64_t)(i) >= (uint64_t)(n), 0)) abort(); } while (0)
static inline int64_t ad(int64_t a,int64_t b){int64_t r; if(__builtin_expect(__builtin_add_overflow(a,b,&r),0))abort(); return r;}
static inline int64_t mu(int64_t a,int64_t b){int64_t r; if(__builtin_expect(__builtin_mul_overflow(a,b,&r),0))abort(); return r;}
#if V == 1 /* swaps, checked */
#define MOVE(v,n,i,k) do { CK(i,n); CK(k,n); T t_ = v[i]; v[i] = v[k]; v[k] = t_; } while (0)
#define SELF(v,n,i) (CKE(i,n), &v[i])
#else      /* a hole, checked: its place is known to be inside */
#define MOVE(v,n,i,k) do { CK(k,n); v[i] = v[k]; } while (0)
#define SELF(v,n,i) (&held)
#endif
static inline int CKE(int64_t i, int64_t n) { CK(i,n); return 0; }
static void push(heap *h, T x) { if (h->len == h->cap) h->data = realloc(h->data, (h->cap = h->cap * 2 + 4) * sizeof(T)); int64_t i = h->len++, n = h->len; T *v = h->data, held = x; if (V == 1) v[i] = x;
 while (i > 0) { int64_t up = (i - 1) / 2; CK(up, n); if (le(&v[up], SELF(v, n, i))) break; MOVE(v, n, i, up); i = up; } if (V == 2) v[i] = held; }
static int pop(heap *h, T *out) { if (!h->len) return 0; T *v = h->data, held = v[--h->len]; int64_t n = h->len; if (!n) { *out = held; return 1; } *out = v[0]; if (V == 1) v[0] = held; int64_t i = 0;
 while (ad(mu(2, i), 1) < n) { int64_t k = ad(mu(2, i), 1); if (ad(k, 1) < n) { CK(k + 1, n); CK(k, n); if (!le(&v[k], &v[k + 1])) k++; } CK(k, n); if (le(SELF(v, n, i), &v[k])) break; MOVE(v, n, i, k); i = k; } if (V == 2) v[i] = held; return 1; }
int main(int c, char **a) { int64_t keep = atoll(a[1]); struct timespec s, e; clock_gettime(CLOCK_MONOTONIC, &s); heap h = {0}; uint64_t x = 1, sum = 0;
 for (int64_t i = 0; i < keep; i++) { x = x * 6364136223846793005u + 1442695040888963407u; push(&h, make(x)); }
 for (int64_t i = 0; i < 20000000; i++) { x = x * 6364136223846793005u + 1442695040888963407u; push(&h, make(x)); T y; if (pop(&h, &y)) sum = sum * 31 + KEY(y); }
 clock_gettime(CLOCK_MONOTONIC, &e); printf("%lld %lld %lld us\n", (long long)sum, (long long)h.len, (long long)((e.tv_sec - s.tv_sec) * 1000000 + (e.tv_nsec - s.tv_nsec) / 1000)); }
