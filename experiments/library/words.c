// The steps of bits, utf8, numbers, text and lists. `fixed` is `snprintf`, which does the same exactly.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef int64_t I; typedef uint8_t B;
static I now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000LL + t.tv_nsec; }
static I size_at(const B *v, I n, I i) { B a = v[i]; if (a < 0x80) return 1; if (a < 0xc2 || a >= 0xf5) return 0; I size = a < 0xe0 ? 2 : a < 0xf0 ? 3 : 4; if (i + size > n) return 0;
 B b = v[i + 1], low = a == 0xe0 ? 0xa0 : a == 0xf0 ? 0x90 : 0x80, high = a == 0xed ? 0x9f : a == 0xf4 ? 0x8f : 0xbf; if (b < low || b > high) return 0; for (I k = 2; k < size; k++) if ((v[i + k] & 0xc0) != 0x80) return 0; return size; }
__attribute__((noinline)) static uint64_t parse(const char *s, I n, I base) { uint64_t x = 0; for (I i = 0; i < n; i++) { B b = s[i], letter = b | 32; b = b <= '9' ? b - '0' : letter - 'a' + 10; if (b >= base || letter == '`' || __builtin_mul_overflow(x, base, &x) || __builtin_add_overflow(x, b, &x)) return 0; } return x; }
__attribute__((noinline)) static char *in_base(uint64_t y, uint64_t base, I *n) { char room[64], *o; I at = 64; do room[--at] = "0123456789abcdefghijklmnopqrstuvwxyz"[y % base], y /= base; while (y); *n = 64 - at; o = malloc(*n); memcpy(o, room + at, *n); return o; }
static void sink(I *v, I n, I at) { while (2 * at + 1 < n) { I b = 2 * at + 1; if (b + 1 < n && v[b] < v[b + 1]) b++; if (v[b] <= v[at]) return; I t = v[at]; v[at] = v[b]; v[b] = t; at = b; } }
static void least(I *v, I n, I k) { for (I i = k / 2; i-- > 0;) sink(v, k, i); for (I i = k; i < n; i++) if (v[i] < v[0]) { I t = v[0]; v[0] = v[i]; v[i] = t; sink(v, k, 0); } for (I i = 1; i < k; i++) { I x = v[i], j = i; for (; j && x < v[j - 1]; j--) v[j] = v[j - 1]; v[j] = x; } }
static I quoted(const B *s, I n) { char *o = malloc(2 * n + 2); I k = 0, from = 0; o[k++] = '"'; for (I i = 0; i < n; i++) if (s[i] < 0x20 || s[i] == 0x7f || s[i] == '"' || s[i] == '\\' || s[i] == '{') { memcpy(o + k, s + from, i - from); k += i - from; o[k++] = '\\'; o[k++] = s[i]; from = i + 1; } memcpy(o + k, s + from, n - from); k += n - from; o[k++] = '"'; __asm__("" : : "r"(o) : "memory"); free(o); return k; }
int main(int c, char **q) { I n = atoll(q[1]), times = 2000000 / n, *v = malloc(n * 8); uint64_t x = 1, sum = 0; for (I i = 0; i < n; i++) v[i] = x = x * 6364136223846793005u + 1442695040888963407u;
 const char *one = "añb☺c "; I w = strlen(one), len = n * w; B *s = malloc(len); for (I i = 0; i < n; i++) memcpy(s + i * w, one, w);
 I t0 = now(); for (I r = 0; r < times; r++) for (I i = 0; i < n; i++) { uint64_t y = v[i] & 0xffffffff, z = y + r; sum += __builtin_popcountll(y) + (z ? __builtin_clzll(z) : 64); }
 I t1 = now(); for (I r = 0; r < times; r++) { I k = 0; for (I i = 0; i < len; i++) k += (s[i] & 0xc0) != 0x80; sum += k; __asm__("" : : : "memory"); }
 I t2 = now(); for (I r = 0; r < times; r++) for (I i = 0; i < len;) { uint32_t a = s[i]; if (a < 0x80) sum += a, i++; else if (a < 0xe0) sum += (a & 31) << 6 | (s[i + 1] & 63), i += 2; else if (a < 0xf0) sum += (a & 15) << 12 | (s[i + 1] & 63) << 6 | (s[i + 2] & 63), i += 3; else sum += (a & 7) << 18 | (s[i + 1] & 63) << 12 | (s[i + 2] & 63) << 6 | (s[i + 3] & 63), i += 4; }
 I t3 = now(); for (I r = 0; r < times; r++) { I i = 0; while (i < len) { I k = size_at(s, len, i); if (!k) break; i += k; } sum += i; __asm__("" : : : "memory"); }
 I t4 = now(); for (I r = 0; r < times; r++) for (I i = 0; i < n; i++) { I k; char *o = in_base(v[i] & 0xffffffff, 16, &k); sum += parse(o, k, 16); free(o); }
 I t5 = now(); for (I r = 0; r < times; r++) for (I i = 0; i < n; i++) { char room[400]; sum += snprintf(room, sizeof room, "%.2f", (v[i] & 0xffffffff) / 1000.0); }
 I t6 = now(); for (I r = 0; r < times; r++) { I *o = malloc(n * 8); memcpy(o, v, n * 8); least(o, n, n < 10 ? n : 10); sum += o[0]; free(o); }
 I t7 = now(); for (I r = 0; r < times; r++) sum += quoted(s, len);
 I t8 = now();
 printf("%lld bits %lld count %lld chars %lld valid %lld hex %lld fixed %lld least %lld quoted %lld\n", (I)sum, (t1 - t0) / 1000, (t2 - t1) / 1000, (t3 - t2) / 1000, (t4 - t3) / 1000, (t5 - t4) / 1000, (t6 - t5) / 1000, (t7 - t6) / 1000, (t8 - t7) / 1000); }
