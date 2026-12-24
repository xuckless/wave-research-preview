// What do memory order and sharing cost? cc -O3 atomics.c -o atomics && ./atomics
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
enum { N = 20000000, T = 4, M = 3000000 };
static _Alignas(128) _Atomic uint64_t near[T]; static struct { _Alignas(128) _Atomic uint64_t v; } far[T];
#define ONE(name, op) do { double b = 1e18; for (int r = 0; r < 5; r++) { double s = now(); for (int i = 0; i < N; i++) { op; } double e = (now() - s) / N; if (e < b) b = e; } printf("%-44s %6.2f ns\n", name, b); } while (0)
static int mode; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static uint64_t plain;
static void *work(void *p) { intptr_t k = (intptr_t)p; for (int i = 0; i < M; i++) { if (mode == 0) atomic_fetch_add(&near[0], 1); else if (mode == 1) atomic_fetch_add(&near[k], 1); else if (mode == 2) atomic_fetch_add(&far[k].v, 1); else { pthread_mutex_lock(&mu); plain++; pthread_mutex_unlock(&mu); } } return 0; }
int main(void) {
  _Atomic uint64_t a = 0; volatile uint64_t sink; (void)sink;
  ONE("load, relaxed", sink = atomic_load_explicit(&a, memory_order_relaxed)); ONE("load, sequentially consistent", sink = atomic_load(&a));
  ONE("store, relaxed", atomic_store_explicit(&a, i, memory_order_relaxed)); ONE("store, sequentially consistent", atomic_store(&a, i));
  ONE("add, relaxed", atomic_fetch_add_explicit(&a, 1, memory_order_relaxed)); ONE("add, sequentially consistent", atomic_fetch_add(&a, 1));
  const char *n[] = {"4 threads, one shared counter", "4 threads, own counters side by side", "4 threads, own counters 128 bytes apart", "4 threads, one mutex"};
  for (mode = 0; mode < 4; mode++) { double b = 1e18; for (int r = 0; r < 3; r++) { pthread_t t[T]; double s = now(); for (intptr_t k = 0; k < T; k++) pthread_create(&t[k], 0, work, (void *)k); for (int k = 0; k < T; k++) pthread_join(t[k], 0); double e = (now() - s) / M; if (e < b) b = e; } printf("%-44s %6.2f ns per add per thread\n", n[mode], b); }
}
