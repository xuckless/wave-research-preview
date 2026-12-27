#include "shared.h"
#include <pthread.h>
#include <stdlib.h>

// No pthread_barrier: macOS has none.
struct gate { pthread_mutex_t lock; pthread_cond_t both; int here, taken; };

gate *gate_new(void) {
    gate *g = calloc(1, sizeof *g);
    if (!g || pthread_mutex_init(&g->lock, 0) || pthread_cond_init(&g->both, 0)) abort();
    return g;
}
void gate_free(gate *gone) {
    pthread_cond_destroy(&gone->both);
    pthread_mutex_destroy(&gone->lock);
    free(gone);
}
// Comes back only when another call is in here too.
int gate_meet(const gate *shared) {
    gate *g = (gate *)shared;
    pthread_mutex_lock(&g->lock);
    if (++g->here == 2) pthread_cond_broadcast(&g->both);
    while (g->here < 2) pthread_cond_wait(&g->both, &g->lock);
    pthread_mutex_unlock(&g->lock);
    return 1;
}
// Without a lock of its own, which the thread sanitizer would see if two were in it.
int gate_take(gate *g) { return ++g->taken; }
