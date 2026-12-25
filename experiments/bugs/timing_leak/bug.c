// Rack, CVE-2013-0263: the session HMAC was compared with `==`, which stops at the first differing byte, so the time
// of a refusal tells how much of a guess was right. Timed here for a guess wrong at the first and at the last byte.
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { N = 4000 };

__attribute__((noinline)) static int same(const char *secret, const char *guess) {
  for (int i = 0; i < N; i++) if (secret[i] != guess[i]) return 0;
  return 1;
}

static double timed(const char *secret, const char *guess) {
  double best = 1e9;
  for (int run = 0; run < 3; run++) {
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    volatile int hits = 0;
    for (int r = 0; r < 20000; r++) hits += same(secret, guess);
    clock_gettime(CLOCK_MONOTONIC, &b);
    double t = (b.tv_sec - a.tv_sec) + (b.tv_nsec - a.tv_nsec) / 1e9;
    if (t < best) best = t;
  }
  return best;
}

int main(void) {
  static char secret[N], early[N], late[N];
  memset(secret, 's', N), memset(early, 's', N), memset(late, 's', N);
  early[0] = 'x', late[N - 1] = 'x';
  double ratio = timed(secret, late) / timed(secret, early);
  printf("a guess right up to the last byte takes %.0f times as long: %s\n", ratio, ratio > 3 ? "the time leaks the prefix" : "no leak seen");
  return 0;
}
