// The loop of src/std/bytes.wave, and the same byte by byte.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint8_t lanes __attribute__((vector_size(16)));
static int64_t find(const uint8_t *v, int64_t n, const uint8_t *set, int64_t m) { int64_t i = 0;
 for (; i + 16 <= n; i += 16) { lanes x, hit = {0}; memcpy(&x, v + i, 16); for (int64_t k = 0; k < m; k++) hit |= (lanes)(x == set[k]); uint64_t h[2]; memcpy(h, &hit, 16);
  if (h[0]) return i + __builtin_ctzll(h[0]) / 8; if (h[1]) return i + 8 + __builtin_ctzll(h[1]) / 8; }
 for (; i < n; i++) for (int64_t k = 0; k < m; k++) if (v[i] == set[k]) return i; return -1; }
static int64_t plain(const uint8_t *v, int64_t n, const uint8_t *set, int64_t m) { for (int64_t i = 0; i < n; i++) for (int64_t k = 0; k < m; k++) if (v[i] == set[k]) return i; return -1; }
static int64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000 + t.tv_nsec; }
int main(int c, char **a) { int64_t gap = atoll(a[1]), n = 1000000; uint8_t *v = malloc(n); for (int64_t i = 0; i < n; i++) v[i] = i % gap == gap - 1 ? '"' : 97 + i % 26; uint8_t set[] = {'"', '\\', '\n'};
 for (int way = 0; way < 2; way++) { int64_t s = now(), found = 0; for (int r = 0; r < 100; r++) for (int64_t at = 0;;) { int64_t k = way ? plain(v + at, n - at, set, 3) : find(v + at, n - at, set, 3); if (k < 0) break; found += k; at += k + 1; } printf("%d %lld %lld\n", way, (long long)found, (long long)(now() - s) / 1000); } }
