// The loops of filled.wave with the room taken at once, as one writes it in C.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef int64_t I; typedef struct { I x, y; double weight; } spot; typedef struct { char *data; I len, cap; } text;
static I now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000LL + t.tv_nsec; }
#define FILL(NAME, T, FROM, X) __attribute__((noinline)) static T *NAME(const FROM *v, I n) { T *out = malloc(n * sizeof(T)); for (I i = 0; i < n; i++) { FROM x = v[i]; out[i] = X; } return out; }
static text copy(text x) { text t = {malloc(x.len), x.len, x.len}; memcpy(t.data, x.data, x.len); return t; }
FILL(numbers, I, I, (I)((uint64_t)(x ^ (x >> 7)) * 6364136223846793005u))
FILL(fractions, double, I, x * 0.5 + 1.0)
FILL(spots, spot, I, ((spot){x, x ^ 5, x}))
FILL(texts, text, text, copy(x))
#define TIME(K, ...) from = now(); for (I k = 0; k < times; k++) { __VA_ARGS__ } if (now() - from < best[K]) best[K] = now() - from;
int main(int c, char **q) {
  I n = atoll(q[1]), times = 20000 / (n ? n : 1), rounds = 20000000 / (n ? n : 1), best[4] = {1e12, 1e12, 1e12, 1e12}, from; uint64_t sum = 0;
  if (times < 1) times = 1;
  rounds = rounds > 200 ? 200 : rounds < 5 ? 5 : rounds;
  I *v = malloc(n * 8); text *t = malloc(n * sizeof *t); char s[40];
  for (I i = 0; i < n; i++) { v[i] = i * 7919; I len = snprintf(s, sizeof s, "a text for the heap, %d", (int)(i % 10)); t[i] = copy((text){s, len, len}); }
  while (rounds--) {
    TIME(0, I *o = numbers(v, n); sum += n ? o[n - 1] : 0; free(o);)
    TIME(1, double *o = fractions(v, n); sum += n; __asm__ volatile("" :: "r"(o) : "memory"); free(o);)
    TIME(2, spot *o = spots(v, n); sum += n; __asm__ volatile("" :: "r"(o) : "memory"); free(o);)
    TIME(3, text *o = texts(t, n); sum += n; for (I i = 0; i < n; i++) free(o[i].data); free(o);)
  }
  printf("%lld\nnumbers %lld fractions %lld spots %lld texts %lld\n", (I)sum, best[0] / 1000, best[1] / 1000, best[2] / 1000, best[3] / 1000);
}
