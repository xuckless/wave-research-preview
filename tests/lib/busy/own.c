// C that the library brings with it. `../busy.c`, which calls the library, has functions of the same names.
#include "own.h"
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>

int64_t busy_there(int64_t n);
int64_t back(int64_t n) { return busy_there(n); }
int32_t busy_stops_in_item(int64_t n);
void busy_traps_in_item(int64_t n);
int64_t in_c(int how, void (*f)(int64_t)) { return how == 0 ? busy_stops_in_item(1) : (how == 1 ? busy_traps_in_item(63) : f(63), 7); }
bool is_somewhere(const uint8_t *p, int64_t n) { return (void)n, p != NULL; }

// This asks to be seen, and is not.
__attribute__((visibility("default"))) atomic_long count;
__attribute__((visibility("default"))) long counted(void) { return ++count; }

typedef struct { int64_t (*ask)(void *, int64_t); void *with; int64_t n, got; } asked;
static void *asks(void *p) {
  asked *a = p;
  for (int64_t i = 0; i < a->n; i++) a->got += a->ask(a->with, i) >= 0;
  return NULL;
}
int64_t from_three(int64_t (*ask)(void *, int64_t), void *with, int64_t n) {
  asked of[3] = {{ask, with, n, 0}, {ask, with, n, 0}, {ask, with, n, 0}};
  pthread_t two[2];
  for (int i = 0; i < 2; i++) if (pthread_create(&two[i], NULL, asks, &of[i])) abort();
  asks(&of[2]);
  for (int i = 0; i < 2; i++) pthread_join(two[i], NULL);
  return of[0].got + of[1].got + of[2].got;
}

static struct { int64_t (*ask)(void *, int64_t); void *with; } kept;
int64_t asks_again(void) { return kept.ask(kept.with, 5); }
int64_t keeps(int64_t (*ask)(void *, int64_t), void *with) { return kept.ask = ask, kept.with = with, asks_again(); }
