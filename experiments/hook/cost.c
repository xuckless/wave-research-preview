#include "hook.h"
#include <stdio.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
__attribute__((noinline)) static long raw(void *p, long x) { return *(long *)p += x; }
__attribute__((noinline)) static long viahook(void *c, long x) { long *p = hook_enter((uint64_t)c, 1); if (!p) return 0; long r = *p += x; hook_leave((uint64_t)c, 1); return r; }
int main(void) { long *s = calloc(1, 8); void *id = (void *)hook_new(s, free); long (*volatile f)(void *, long); const long N = 50000000;
    for (int k = 0; k < 2; k++) { double best = 1e9; f = k ? viahook : raw; void *a = k ? id : (void *)s;
        for (int r = 0; r < 5; r++) { double t = now(); for (long i = 0; i < N; i++) f(a, i); t = (now() - t) / N; if (t < best) best = t; }
        printf("%s %.2f ns\n", k ? "hook" : "raw pointer", best); } }
