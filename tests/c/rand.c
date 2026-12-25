// The numbers of `tests/run/random.wave`, worked out without the runtime: splitmix64.c and xoshiro256starstar.c of David
// Blackman and Sebastiano Vigna (https://prng.di.unimi.it, public domain), and the plainest range that rejects as Lemire's
// "Fast Random Integer Generation in an Interval" (2019) does.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t x; /* The state can be seeded with any value. */
static uint64_t splitmix(void) {
  uint64_t z = (x += 0x9e3779b97f4a7c15);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
  z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
  return z ^ (z >> 31);
}

static inline uint64_t rotl(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t s[4];
static uint64_t next(void) {
  const uint64_t result = rotl(s[1] * 5, 7) * 9;
  const uint64_t t = s[1] << 17;
  s[2] ^= s[0];
  s[3] ^= s[1];
  s[1] ^= s[2];
  s[0] ^= s[3];
  s[2] ^= t;
  s[3] = rotl(s[3], 45);
  return result;
}

/// Numbers whose product has too small a lower half are thrown away, so that each result is left with as many.
static int64_t range(int64_t from, int64_t to) {
  unsigned __int128 count = (unsigned __int128)((__int128)to - from), spare = ((unsigned __int128)1 << 64) % count, product;
  do product = next() * count; while ((uint64_t)product < spare);
  return (int64_t)(from + (__int128)(product >> 64));
}

int main(void) {
  // What others publish for these: the first of SplitMix64 from 1234567, and of xoshiro256** from the state 1, 2, 3, 4.
  x = 1234567;
  if (splitmix() != 6457827717110365317u || splitmix() != 3203168211198807973u) return puts("splitmix64 is wrong"), 1;
  s[0] = 1, s[1] = 2, s[2] = 3, s[3] = 4;
  if (next() != 11520 || next() != 0 || next() != 1509978240 || next() != 1215971899390074240) return puts("xoshiro256** is wrong"), 1;

  const int64_t seeds[] = {0, 1, 7, -1, INT64_MIN};
  const int64_t ranges[][2] = {{0, INT64_C(1) << 62}, {0, 6}, {-10, 10}, {INT64_MIN, INT64_MAX}, {0, INT64_C(3) << 61}, {5, 6}};
  for (int i = 0; i < 5; i++) {
    x = (uint64_t)seeds[i];
    for (int k = 0; k < 4; k++) s[k] = splitmix();
    for (int k = 0; k < 6; k++) {
      printf("%" PRId64 " %" PRId64 ":", ranges[k][0], ranges[k][1]);
      for (int n = 0; n < 40; n++) printf(" %" PRId64, range(ranges[k][0], ranges[k][1]));
      puts("");
    }
    // As a whole number, since every fraction is one of 2^53 steps.
    for (int n = 0; n < 10; n++) printf("%" PRIu64 "\n", next() >> 11);
    int64_t v[20];
    for (int n = 0; n < 20; n++) v[n] = n;
    for (int n = 19; n > 0; n--) {
      int64_t j = range(0, n + 1), was = v[n];
      v[n] = v[j], v[j] = was;
    }
    for (int n = 0; n < 20; n++) printf("%" PRId64 "%c", v[n], n < 19 ? ' ' : '\n');
  }
}
