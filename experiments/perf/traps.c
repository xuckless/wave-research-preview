// Does block checking trap exactly when naive checking does? Extreme values, every position near block edges.
// cc -O3 traps.c stop.c -o traps && ./traps
#include <setjmp.h>
#include <unistd.h>
#define main bench_main
#include "kernels.c"
#undef main
#include <sys/wait.h>
static int dies(int which, i64 *v, i32 *a, i32 *b, i32 *c, i64 n, i64 *out) {   // run in a child, since a trap ends it
  int fd[2]; pipe(fd); fflush(stdout); pid_t p = fork();
  if (!p) { freopen("/dev/null", "w", stdout); i64 r = 0; if (which == 0) r = sum_naive(v, n); if (which == 1) r = sum_block(v, n); if (which == 2) { vadd_naive(c, a, b, n); r = c[n - 1]; } if (which == 3) { vadd_block(c, a, b, n); r = c[n - 1]; } write(fd[1], &r, 8); _exit(0); }
  int st; waitpid(p, &st, 0); close(fd[1]); *out = 0; if (!WEXITSTATUS(st)) read(fd[0], out, 8); close(fd[0]); return WEXITSTATUS(st);
}
int main(void) {
  u64 z = 1234567; int traps = 0, bad = 0, T = 3000; static i64 v[5000]; static i32 a[5000], b[5000], c[5000];
  i64 big[] = {INT64_MAX, INT64_MIN, INT64_MAX - 1, 1, -1, 1ll << 52, (1ll << 52) - 1, 1ll << 62, -(1ll << 62), 0};
  for (int k = 0; k < T; k++) {
    i64 n = 1 + RND % 3000; for (i64 i = 0; i < n; i++) { v[i] = (i64)(RND % 7) - 3; a[i] = RND % 100; b[i] = RND % 100; }
    int m = RND % 6; for (int j = 0; j < m; j++) { v[RND % n] = big[RND % 10]; i64 q = RND % n; a[q] = RND % 2 ? INT32_MAX - (i32)(RND % 100) : INT32_MIN; b[q] = (i32)(RND % 200) - 100; }
    i64 r0, r1, r2, r3; int d0 = dies(0, v, a, b, c, n, &r0), d1 = dies(1, v, a, b, c, n, &r1), d2 = dies(2, v, a, b, c, n, &r2), d3 = dies(3, v, a, b, c, n, &r3);
    traps += (d0 != 0) + (d2 != 0); bad += d0 != d1 || r0 != r1 || d2 != d3 || r2 != r3;
  }
  printf("%d cases, %d trapped, %d disagreements\n", 2 * T, traps, bad); return bad != 0;
}
