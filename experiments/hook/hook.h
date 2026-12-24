/* What the trusted runtime would provide for `hook[s]`. C is given `id`, a number, never a pointer.
   word = generation:40 | closed:1 | writer:1 | readers:22. Slots are never returned to the system, so
   an old id can only ever read a slot, see the wrong generation, and be refused. */
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <pthread.h>
#ifndef BUG
#define BUG 0            /* 1: ignore the generation, 2: free at close, 3: ignore the writer, 4: leave never frees */
#endif
#define H_CLOSED (1ull << 23)
#define H_WRITER (1ull << 22)
#define H_HELD   (H_CLOSED - 1)                       /* writer bit and reader count */
#define H_SLOTS  1024
typedef struct { _Atomic uint64_t word; void *state; void (*drop)(void *); uint32_t next; } h_slot;
static h_slot h_tab[H_SLOTS];
static uint32_t h_free, h_used;                       /* slot 0 is never handed out */
static pthread_mutex_t h_lock = PTHREAD_MUTEX_INITIALIZER;
static _Atomic long h_refused;

static uint64_t hook_new(void *state, void (*drop)(void *)) {
    pthread_mutex_lock(&h_lock);
    uint32_t i = h_free;
    if (i) h_free = h_tab[i].next;
    else { i = ++h_used; if (i >= H_SLOTS) abort(); atomic_store(&h_tab[i].word, 1ull << 24 | H_CLOSED); }
    pthread_mutex_unlock(&h_lock);
    h_slot *s = &h_tab[i];
    s->state = state; s->drop = drop;
    uint64_t gen = atomic_load(&s->word) >> 24;
    atomic_store(&s->word, gen << 24);                /* open: the state is in place first */
    return gen << 24 | i;
}
static void h_destroy(h_slot *s, uint64_t w) {        /* reached by exactly one thread per generation */
    s->drop(s->state); s->state = NULL;
    uint64_t gen = (w >> 24) + 1;
    atomic_store(&s->word, gen << 24 | H_CLOSED);
    if (gen >> 40) return;                            /* generations used up: retire the slot */
    pthread_mutex_lock(&h_lock); s->next = h_free; h_free = (uint32_t)(s - h_tab); pthread_mutex_unlock(&h_lock);
}
/* NULL means: dead, or in use in a way that conflicts. The caller then answers with its `else` value. */
static inline void *hook_enter(uint64_t id, int mut) {
    h_slot *s = &h_tab[(id & 0xffffff) % H_SLOTS];
    uint64_t w = atomic_load(&s->word);
    for (;;) {
        if ((BUG != 1 && w >> 24 != id >> 24) || (w & H_CLOSED) || (BUG != 3 && (w & H_WRITER)) || (mut && BUG != 3 && (w & H_HELD))
            || (w & (H_WRITER - 1)) == H_WRITER - 1) { atomic_fetch_add_explicit(&h_refused, 1, memory_order_relaxed); return NULL; }
        if (atomic_compare_exchange_weak(&s->word, &w, mut && BUG != 3 ? w | H_WRITER : w + 1)) return s->state;
    }
}
static inline void hook_leave(uint64_t id, int mut) {
    h_slot *s = &h_tab[(id & 0xffffff) % H_SLOTS];
    uint64_t d = mut && BUG != 3 ? H_WRITER : 1, w = atomic_fetch_sub(&s->word, d) - d;
    if (BUG != 4 && BUG != 2 && (w & H_CLOSED) && !(w & H_HELD)) h_destroy(s, w);
}
static void hook_close(uint64_t id) {                 /* never waits: the last one out frees */
    h_slot *s = &h_tab[(id & 0xffffff) % H_SLOTS];
    uint64_t w = atomic_fetch_or(&s->word, H_CLOSED);
    if (BUG == 2 || !(w & H_HELD)) h_destroy(s, w);
}
