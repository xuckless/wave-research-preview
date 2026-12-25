// The loops of work.wave in plain C: threads that take pieces from one counter, started for each loop and joined after it.
//   clang -O3 work.c && ./a.out KERNEL THREADS
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int threads;
static int64_t now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000LL + t.tv_nsec;
}

typedef struct { void (*piece)(int64_t); int64_t count; _Atomic int64_t next; } loop;
static void *work(void *p) {
  loop *l = p;
  for (int64_t i; (i = atomic_fetch_add(&l->next, 1)) < l->count;) l->piece(i);
  return 0;
}
static void parallel(int64_t count, void (*piece)(int64_t)) {
  loop l = {piece, count, 0};
  pthread_t t[64];
  int more = count < threads ? (int)count - 1 : threads - 1;
  for (int i = 0; i < more; i++) if (pthread_create(&t[i], 0, work, &l)) abort();
  work(&l);
  for (int i = 0; i < more; i++) pthread_join(t[i], 0);
}

enum { SUMMED = 16000000, SCALED = 32000000, N = 512, UNEVEN = 16000 };
static double *v, *parts, *a, *b, *c;
static float *f, by;
static _Atomic int64_t found;

static void sum_piece(int64_t p) {
  int64_t to = (p + 1) * 65536 < SUMMED ? (p + 1) * 65536 : SUMMED;
  double s = 0;
  for (int64_t i = p * 65536; i < to; i++) s += v[i];
  parts[p] = s;
}
static void scale_piece(int64_t p) {
  int64_t to = (p + 1) * 4096 < SCALED ? (p + 1) * 4096 : SCALED;
  for (int64_t i = p * 4096; i < to; i++) f[i] *= by;
}
static void product_piece(int64_t i) {
  double *restrict row = c + i * N;
  memset(row, 0, N * sizeof *row);
  for (int k = 0; k < N; k++) for (int j = 0; j < N; j++) row[j] += a[i * N + k] * b[k * N + j];
}
static void uneven_piece(int64_t i) {
  int64_t x = i;
  for (int64_t j = 0; j < i; j++) x = (int64_t)((uint64_t)(x ^ (x >> 7)) * 6364136223846793005u + (uint64_t)j);
  if (x & 1) found++;
}
static void empty_piece(int64_t i) { (void)i; }

int main(int argc, char **argv) {
  const char *name = argv[1];
  threads = atoi(argv[2]);
  int64_t best = INT64_MAX, n = strncmp(name, "empty", 5) ? 0 : atoi(name + 5);
  double came = 0;
  v = malloc(SUMMED * 8), parts = malloc(8 * 300), f = malloc(SCALED * 4), a = malloc(N * N * 8), b = malloc(N * N * 8), c = malloc(N * N * 8);
  if (!strcmp(name, "sum")) for (int64_t i = 0; i < SUMMED; i++) v[i] = i % 1000 * 0.5;
  if (!strcmp(name, "scale")) for (int64_t i = 0; i < SCALED; i++) f[i] = i % 1000;
  if (!strcmp(name, "product")) for (int i = 0; i < N * N; i++) a[i] = i % 7, b[i] = i % 5;
  for (int r = 0; r < 15; r++) {
    int64_t from = now(), took;
    if (!strcmp(name, "sum")) {
      parallel((SUMMED + 65535) / 65536, sum_piece);
      came = 0;
      for (int p = 0; p < (SUMMED + 65535) / 65536; p++) came += parts[p];
    } else if (!strcmp(name, "scale")) by = r % 2 ? 0.5f : 2, parallel((SCALED + 4095) / 4096, scale_piece), came = f[999];
    else if (!strcmp(name, "product")) parallel(N, product_piece), came = c[100 * N + 100];
    else if (!strcmp(name, "uneven")) found = 0, parallel(UNEVEN, uneven_piece), came = found;
    else for (int t = 0; t < 2000; t++) parallel(n, empty_piece);
    took = now() - from;
    if (n) took /= 2;
    if (took < best) best = took;
  }
  printf("%s %lld %g\n", name, (long long)best / 1000, came);
}
