// How long one touch of memory may take with pages of 2 MiB and without them, on Linux.
//   waits touch ROUNDS HUGE     touches 64 MB so many times, each page once: the middle, the slowest, and the longest single touch
//   waits hold GB               takes memory in pages of 4 KiB, gives every other one back and stays: no 2 MiB in there are free
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static long stat_of(const char *name) { char k[80]; long v; FILE *f = fopen("/proc/vmstat", "r"); while (fscanf(f, "%79s %ld", k, &v) == 2) if (!strcmp(k, name)) { fclose(f); return v; } fclose(f); return -1; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int c, char **a) {
  if (!strcmp(a[1], "hold")) {
    size_t n = (size_t)atoi(a[2]) << 30; char *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 1;
    madvise(p, n, MADV_NOHUGEPAGE);
    for (size_t i = 0; i < n; i += 4096) p[i] = 1;
    for (size_t i = 0; i < n; i += 8192) madvise(p + i, 4096, MADV_DONTNEED);
    puts("scattered"); fflush(stdout); sleep(600); return 0;
  }
  int rounds = atoi(a[2]), huge = atoi(a[3]); size_t n = 64 << 20; double *all = malloc(rounds * sizeof *all), most = 0;
  long s = stat_of("compact_stall"), f = stat_of("thp_fault_alloc"), b = stat_of("thp_fault_fallback");
  char *kept[64];
  for (int r = 0; r < rounds; r++) {
    char *p = mmap(NULL, n + (2 << 20), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); if (p == MAP_FAILED) return 1;
    if (huge) madvise(p, n + (2 << 20), MADV_HUGEPAGE);
    double t = now(), last = t;
    for (size_t i = 0; i < n; i += 4096) { p[i] = 1; double x = now(); if (x - last > most) most = x - last; last = x; }
    all[r] = last - t; if (r < 32) kept[r] = p; else { munmap(kept[r % 32], n + (2 << 20)); kept[r % 32] = p; }
  }
  qsort(all, rounds, sizeof *all, cmp);
  printf("%s: 64 MB touched in %.1f ms (middle), %.1f (slowest); longest single wait %.2f ms; compact_stall +%ld, huge pages +%ld, fallen back +%ld\n", huge ? "huge " : "never", all[rounds / 2] / 1e3, all[rounds - 1] / 1e3, most / 1e3, stat_of("compact_stall") - s, stat_of("thp_fault_alloc") - f, stat_of("thp_fault_fallback") - b);
}
