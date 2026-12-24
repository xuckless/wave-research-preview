// What the compiler would emit for ten kernels, three ways:
//   plain  ordinary C, no checks
//   naive  overflow, bounds and stop-flag checks written where they occur
//   block  the same guarantees, with checks moved to the edges of 1,024-iteration blocks where legal
// cc -O3 -fno-strict-aliasing -ffp-contract=off kernels.c stop.c -o kernels && ./kernels
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef int64_t i64; typedef int32_t i32; typedef uint64_t u64; typedef uint8_t u8; typedef double f64;
extern int stop_flag;                       // defined in stop.c, so the load cannot be folded away
__attribute__((noreturn, noinline, cold)) void trap(void) { puts("trap"); exit(2); }
__attribute__((noreturn, noinline, cold)) void stopped(void) { exit(3); }
#define POLL() do { if (__builtin_expect(__atomic_load_n(&stop_flag, __ATOMIC_RELAXED), 0)) stopped(); } while (0)
#define CHK(c) do { if (__builtin_expect(!(c), 0)) trap(); } while (0)
#define AT(p, n, i) (*({ i64 _i = (i); CHK((u64)_i < (u64)(n)); &(p)[_i]; }))
static inline i64 add(i64 a, i64 b) { i64 r; if (__builtin_expect(__builtin_add_overflow(a, b, &r), 0)) trap(); return r; }
static inline i64 mul(i64 a, i64 b) { i64 r; if (__builtin_expect(__builtin_mul_overflow(a, b, &r), 0)) trap(); return r; }
static inline i32 add32(i32 a, i32 b) { i32 r; if (__builtin_expect(__builtin_add_overflow(a, b, &r), 0)) trap(); return r; }
#define NI __attribute__((noinline))
#define B 1024
#define MIN(a, b) ((a) < (b) ? (a) : (b))

// 1 sum of i64
NI i64 sum_plain(const i64 *restrict v, i64 n) { i64 t = 0; for (i64 i = 0; i < n; i++) t = (i64)((u64)t + (u64)v[i]); return t; }
NI i64 sum_naive(const i64 *restrict v, i64 n) { i64 t = 0; for (i64 i = 0; i < n; i++) { if (!(i & (B - 1))) POLL(); t = add(t, AT(v, n, i)); } return t; }
// If every |x| < 2^52 and |t| < 2^62, no order of 1,024 additions can overflow. Otherwise go one by one.
NI i64 sum_block(const i64 *restrict v, i64 n) {
  i64 t = 0;
  for (i64 s = 0; s < n; s += B) {
    POLL(); i64 e = MIN(s + B, n); u64 w = 0, m = 0;
    for (i64 i = s; i < e; i++) { w += (u64)v[i]; m |= (u64)(v[i] ^ (v[i] >> 63)); }
    if (__builtin_expect(m < (1ull << 52) && (u64)t + (1ull << 62) < (1ull << 63), 1)) t += (i64)w;
    else for (i64 i = s; i < e; i++) t = add(t, v[i]);
  }
  return t;
}
// 2 c = a + b, i32
NI void vadd_plain(i32 *restrict c, const i32 *restrict a, const i32 *restrict b, i64 n) { for (i64 i = 0; i < n; i++) c[i] = (i32)((uint32_t)a[i] + (uint32_t)b[i]); }
NI void vadd_naive(i32 *restrict c, const i32 *restrict a, const i32 *restrict b, i64 n) { for (i64 i = 0; i < n; i++) { if (!(i & (B - 1))) POLL(); AT(c, n, i) = add32(AT(a, n, i), AT(b, n, i)); } }
NI void vadd_block(i32 *restrict c, const i32 *restrict a, const i32 *restrict b, i64 n) {
  for (i64 s = 0; s < n; s += B) {
    POLL(); i64 e = MIN(s + B, n); i32 f = 0;
    for (i64 i = s; i < e; i++) { i32 r = (i32)((uint32_t)a[i] + (uint32_t)b[i]); f |= (a[i] ^ r) & (b[i] ^ r); c[i] = r; }
    if (__builtin_expect(f < 0, 0)) trap();
  }
}
// 3 count a byte
NI i64 count_plain(const u8 *restrict v, i64 n, u8 x) { i64 t = 0; for (i64 i = 0; i < n; i++) t += v[i] == x; return t; }
NI i64 count_naive(const u8 *restrict v, i64 n, u8 x) { i64 t = 0; for (i64 i = 0; i < n; i++) { if (!(i & (B - 1))) POLL(); if (AT(v, n, i) == x) t = add(t, 1); } return t; }
NI i64 count_block(const u8 *restrict v, i64 n, u8 x) {   // t <= n, so the count cannot overflow
  i64 t = 0; for (i64 s = 0; s < n; s += B) { POLL(); i64 e = MIN(s + B, n); uint16_t k = 0; for (i64 i = s; i < e; i++) k += v[i] == x; t += k; } return t;
}
// 4 dot product, f64. plain and naive add in source order; block is the library's order-free reduction
NI f64 dot_plain(const f64 *restrict a, const f64 *restrict b, i64 n) { f64 t = 0; for (i64 i = 0; i < n; i++) t += a[i] * b[i]; return t; }
NI f64 dot_naive(const f64 *restrict a, const f64 *restrict b, i64 n) { f64 t = 0; for (i64 i = 0; i < n; i++) { if (!(i & (B - 1))) POLL(); t += AT(a, n, i) * AT(b, n, i); } return t; }
NI f64 dot_block(const f64 *restrict a, const f64 *restrict b, i64 n) {   // eight fixed lanes, so the answer is the same on every chip
  f64 l[8] = {0}; i64 m = n & ~7ll;
  for (i64 s = 0; s < m; s += B) { POLL(); i64 e = MIN(s + B, m); for (i64 i = s; i < e; i += 8) for (int k = 0; k < 8; k++) l[k] += a[i + k] * b[i + k]; }
  for (i64 i = m; i < n; i++) l[i - m] += a[i] * b[i];
  return ((l[0] + l[4]) + (l[2] + l[6])) + ((l[1] + l[5]) + (l[3] + l[7]));
}
// 5 matrix product, f64, n x n
NI void mat_plain(f64 *restrict c, const f64 *restrict a, const f64 *restrict b, i64 n) {
  memset(c, 0, n * n * 8); for (i64 i = 0; i < n; i++) for (i64 k = 0; k < n; k++) { f64 x = a[i * n + k]; for (i64 j = 0; j < n; j++) c[i * n + j] += x * b[k * n + j]; }
}
NI void mat_naive(f64 *restrict c, const f64 *restrict a, const f64 *restrict b, i64 n) {
  i64 N = mul(n, n); memset(c, 0, N * 8);
  for (i64 i = 0; i < n; i++) for (i64 k = 0; k < n; k++) { f64 x = AT(a, N, add(mul(i, n), k)); POLL(); for (i64 j = 0; j < n; j++) { i64 p = add(mul(i, n), j); AT(c, N, p) += x * AT(b, N, add(mul(k, n), j)); } }
}
NI void mat_block(f64 *restrict c, const f64 *restrict a, const f64 *restrict b, i64 n) {   // rows are slices: one bounds check each
  i64 N = mul(n, n); memset(c, 0, N * 8);
  for (i64 i = 0; i < n; i++) { i64 ri = mul(i, n); CHK(ri >= 0 && add(ri, n) <= N); f64 *restrict cr = c + ri; const f64 *restrict ar = a + ri;
    for (i64 k = 0; k < n; k++) { i64 rk = mul(k, n); CHK(rk >= 0 && add(rk, n) <= N); const f64 *restrict br = b + rk; f64 x = ar[k];
      for (i64 s = 0; s < n; s += B) { POLL(); i64 e = MIN(s + B, n); for (i64 j = s; j < e; j++) cr[j] += x * br[j]; } } }
}
// 6 prime sieve
NI i64 sieve_plain(u8 *restrict v, i64 n) { memset(v, 1, n); i64 t = 0; for (i64 i = 2; i < n; i++) if (v[i]) { t++; for (i64 j = i * i; j < n; j += i) v[j] = 0; } return t; }
NI i64 sieve_naive(u8 *restrict v, i64 n) { memset(v, 1, n); i64 t = 0; for (i64 i = 2; i < n; i++) { if (!(i & (B - 1))) POLL(); if (AT(v, n, i)) { t = add(t, 1); i64 c = 0; for (i64 j = mul(i, i); j < n; j = add(j, i)) { if (!(c++ & (B - 1))) POLL(); AT(v, n, j) = 0; } } } return t; }
#define sieve_block sieve_naive              // nothing to move: each step depends on the last
// 7 heapsort
#define SIFT(AT_, ADD_, MUL_) for (;;) { i64 l = ADD_(MUL_(2, r), 1); if (l >= e) break; if (l + 1 < e && AT_(v, n, l) < AT_(v, n, l + 1)) l++; if (AT_(v, n, r) >= AT_(v, n, l)) break; i64 x = AT_(v, n, r); AT_(v, n, r) = AT_(v, n, l); AT_(v, n, l) = x; r = l; }
#define RAW(p, n, i) (p)[i]
#define WA(a, b) ((a) + (b))
#define WM(a, b) ((a) * (b))
NI void heap_plain(i64 *restrict v, i64 n) { for (i64 s = n / 2 - 1; s >= 0; s--) { i64 r = s, e = n; SIFT(RAW, WA, WM) } for (i64 e = n - 1; e > 0; e--) { i64 t = v[0]; v[0] = v[e]; v[e] = t; i64 r = 0; SIFT(RAW, WA, WM) } }
NI void heap_naive(i64 *restrict v, i64 n) { for (i64 s = n / 2 - 1; s >= 0; s--) { if (!(s & (B - 1))) POLL(); i64 r = s, e = n; SIFT(AT, add, mul) } for (i64 e = n - 1; e > 0; e--) { if (!(e & (B - 1))) POLL(); i64 t = AT(v, n, 0); AT(v, n, 0) = AT(v, n, e); AT(v, n, e) = t; i64 r = 0; SIFT(AT, add, mul) } }
#define heap_block heap_naive
// 8 n-body, five bodies
typedef struct { f64 x, y, z, vx, vy, vz, m; } body;
#define NBODY(AT_, POLL_) for (i64 s = 0; s < steps; s++) { if (!(s & (B - 1))) POLL_; for (i64 i = 0; i < n; i++) for (i64 j = i + 1; j < n; j++) { body *p = &AT_(b, n, i), *q = &AT_(b, n, j); f64 dx = p->x - q->x, dy = p->y - q->y, dz = p->z - q->z, d = dx * dx + dy * dy + dz * dz, g = 0.01 / (d * sqrt(d)); p->vx -= dx * q->m * g; p->vy -= dy * q->m * g; p->vz -= dz * q->m * g; q->vx += dx * p->m * g; q->vy += dy * p->m * g; q->vz += dz * p->m * g; } for (i64 i = 0; i < n; i++) { body *p = &AT_(b, n, i); p->x += 0.01 * p->vx; p->y += 0.01 * p->vy; p->z += 0.01 * p->vz; } }
NI void nbody_plain(body *restrict b, i64 n, i64 steps) { NBODY(RAW, (void)0) }
NI void nbody_naive(body *restrict b, i64 n, i64 steps) { NBODY(AT, POLL()) }
#define nbody_block nbody_naive
// 9 integer map: 1M distinct keys into 2M slots, open addressing, 3 lookups each. The hash is seeded in every version.
typedef struct { u64 k; i64 v; } slot;
extern u64 seed;
static inline u64 hash(u64 k) { __uint128_t p = (__uint128_t)(k ^ seed) * 0x9E3779B97F4A7C15ull; return (u64)p ^ (u64)(p >> 64); }
#define MAP(AT_, ADD_, POLL_) i64 M = N - 1, t = 0; memset(m, 0, N * sizeof(slot)); for (int r = 0; r < 4; r++) for (i64 i = 0; i < n; i++) { if (!(i & (B - 1))) POLL_; u64 k = AT_(ks, n, i); i64 h = (i64)(hash(k) & (u64)M); while (AT_(m, N, h).k != 0 && AT_(m, N, h).k != k) h = (h + 1) & M; AT_(m, N, h).k = k; AT_(m, N, h).v = ADD_(AT_(m, N, h).v, 1); t = ADD_(t, AT_(m, N, h).v); } return t;
NI i64 map_plain(slot *restrict m, i64 N, const u64 *restrict ks, i64 n) { MAP(RAW, WA, (void)0) }
NI i64 map_naive(slot *restrict m, i64 N, const u64 *restrict ks, i64 n) { MAP(AT, add, POLL()) }
#define map_block map_naive
// 10 build and walk binary trees: plain mallocs nodes, the language uses a store with 4-byte ids
typedef struct tn { struct tn *l, *r; } tn; typedef struct { i32 l, r; } sn; typedef struct { sn *d; i64 n, cap; } store;
static tn *tmk(int d) { tn *t = malloc(sizeof *t); t->l = d ? tmk(d - 1) : 0; t->r = d ? tmk(d - 1) : 0; return t; }
static i64 tct(tn *t) { return t->l ? 1 + tct(t->l) + tct(t->r) : 1; } static void tfr(tn *t) { if (t->l) { tfr(t->l); tfr(t->r); } free(t); }
NI i64 tree_plain(int d, int reps) { i64 t = 0; for (int i = 0; i < reps; i++) { tn *r = tmk(d); t += tct(r); tfr(r); } return t; }
static i32 sadd(store *s, i32 l, i32 r) { if (__builtin_expect(s->n == s->cap, 0)) { s->cap = s->cap ? 2 * s->cap : 16; s->d = realloc(s->d, s->cap * sizeof(sn)); CHK(s->d); } CHK(s->n < INT32_MAX); s->d[s->n] = (sn){l, r}; return (i32)s->n++; }
static i32 smk(store *s, int d) { POLL(); i32 l = d ? smk(s, d - 1) : -1, r = d ? smk(s, d - 1) : -1; return sadd(s, l, r); }
static i64 sct(const store *s, i32 i) { POLL(); sn x = AT(s->d, s->n, i); return x.l >= 0 ? add(add(1, sct(s, x.l)), sct(s, x.r)) : 1; }
NI i64 tree_naive(int d, int reps) { i64 t = 0; for (int i = 0; i < reps; i++) { store s = {0}; i32 r = smk(&s, d); t = add(t, sct(&s, r)); free(s.d); } return t; }
#define tree_block tree_naive

static f64 now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
#define BEST(out, prep, code) do { out = 1e9; for (int _r = 0; _r < R; _r++) { prep; f64 _s = now(); code; f64 _e = now() - _s; if (_e < out) out = _e; } } while (0)
#define ROW(name, prep, P, Nv, Bl, res) do { f64 _p, _q, _b; BEST(_p, prep, P); f64 _1 = (f64)(res); BEST(_q, prep, Nv); f64 _2 = (f64)(res); BEST(_b, prep, Bl); f64 _3 = (f64)(res); \
  printf("%-14s %9.3f %9.3f %9.3f   %5.2fx %5.2fx%s\n", name, _p, _q, _b, _q / _p, _b / _p, _1 == _2 && fabs(_2 - _3) <= 1e-9 * fabs(_2) ? "" : "  RESULTS DIFFER"); } while (0)
int main(void) {
  enum { R = 11 }; i64 n = 16384; u64 z = 88172645463325252ull;
#define RND (z ^= z << 13, z ^= z >> 7, z ^= z << 17)
  i64 *v = malloc(n * 8), x = 0; i32 *a = malloc(n * 4), *b = malloc(n * 4), *c = malloc(n * 4); f64 *fa = malloc(n * 8), *fb = malloc(n * 8), y = 0; u8 *t = malloc(1 << 20);
  for (i64 i = 0; i < n; i++) { v[i] = (i64)(RND % 2000001) - 1000000; a[i] = RND % 1000000; b[i] = RND % 1000000; fa[i] = (RND % 1000) / 7.0; fb[i] = (RND % 1000) / 3.0; }
  for (i64 i = 0; i < 1 << 20; i++) t[i] = RND % 64;
#define REP(k, s) for (int _k = 0; _k < k; _k++) { s; __asm__ volatile("" :: "r"(v), "r"(a), "r"(b), "r"(c), "r"(fa), "r"(fb), "r"(t) : "memory"); }  // the data may have changed, so every repeat really runs
  printf("%-14s %9s %9s %9s   %6s %6s   (ms, best of %d)\n", "", "plain C", "naive", "block", "naive", "block", R);
  ROW("sum i64", , REP(400, x = sum_plain(v, n)), REP(400, x = sum_naive(v, n)), REP(400, x = sum_block(v, n)), x);
  ROW("add i32 arrays", , REP(400, vadd_plain(c, a, b, n)), REP(400, vadd_naive(c, a, b, n)), REP(400, vadd_block(c, a, b, n)), c[n - 1]);
  ROW("count bytes", , REP(20, x = count_plain(t, 1 << 20, 7)), REP(20, x = count_naive(t, 1 << 20, 7)), REP(20, x = count_block(t, 1 << 20, 7)), x);
  ROW("dot f64", , REP(200, y = dot_plain(fa, fb, n)), REP(200, y = dot_naive(fa, fb, n)), REP(200, y = dot_block(fa, fb, n)), y);
  i64 mn = 256; f64 *ma = malloc(mn * mn * 8), *mb = malloc(mn * mn * 8), *mc = malloc(mn * mn * 8); for (i64 i = 0; i < mn * mn; i++) { ma[i] = (RND % 100) / 9.0; mb[i] = (RND % 100) / 11.0; }
  ROW("matrix 256", , mat_plain(mc, ma, mb, mn), mat_naive(mc, ma, mb, mn), mat_block(mc, ma, mb, mn), mc[777]);
  i64 sn_ = 5000000; u8 *sv = malloc(sn_);
  ROW("sieve 5M", , x = sieve_plain(sv, sn_), x = sieve_naive(sv, sn_), x = sieve_block(sv, sn_), x);
  i64 hn = 300000; i64 *h0 = malloc(hn * 8), *h = malloc(hn * 8); for (i64 i = 0; i < hn; i++) h0[i] = (i64)(RND >> 2);
  ROW("heapsort 300K", memcpy(h, h0, hn * 8), heap_plain(h, hn), heap_naive(h, hn), heap_block(h, hn), h[1000]);
  body b0[5] = {{0, 0, 0, 0, 0, 0, 39}, {4.8, -1.1, -.1, .6, 2.8, -.02, .03}, {8.3, 4.1, -.4, -1, 1.8, .008, .01}, {12, -15, -.2, 1, .8, -.01, .001}, {15, -25, .17, .9, .5, -.03, .002}}, bs[5];
  ROW("n-body", memcpy(bs, b0, sizeof b0), nbody_plain(bs, 5, 300000), nbody_naive(bs, 5, 300000), nbody_block(bs, 5, 300000), bs[0].x);
  i64 kn = 1000000, KN = 1 << 21; u64 *ks = malloc(kn * 8); slot *sl = malloc(KN * sizeof(slot)); for (i64 i = 0; i < kn; i++) ks[i] = RND | 1;
  ROW("integer map", , x = map_plain(sl, KN, ks, kn), x = map_naive(sl, KN, ks, kn), x = map_block(sl, KN, ks, kn), x);
  ROW("trees", , x = tree_plain(16, 8), x = tree_naive(16, 8), x = tree_block(16, 8), x);
}
