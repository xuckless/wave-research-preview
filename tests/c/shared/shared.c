#include "shared.h"
#include <pthread.h>
#include <stdlib.h>

struct gate { pthread_barrier_t two; int taken; };

gate *gate_new(void) {
    gate *g = calloc(1, sizeof *g);
    if (!g || pthread_barrier_init(&g->two, 0, 2)) abort();
    return g;
}
void gate_free(gate *gone) { pthread_barrier_destroy(&gone->two); free(gone); }
// Comes back only when another call is in here too.
int gate_meet(const gate *g) { pthread_barrier_wait((pthread_barrier_t *)&g->two); return 1; }
// Without a lock of its own, which the thread sanitizer would see if two were in it.
int gate_take(gate *g) { return ++g->taken; }
