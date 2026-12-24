/* Foreign threads keep firing ids, new and old, while the owner opens, uses and closes hooks. */
#include "hook.h"
#include <stdio.h>
#include <string.h>
typedef struct { long magic, a, b; uint64_t id; } st;
static _Atomic uint64_t ids[8]; static _Atomic int stop; static _Atomic long made, dropped, ran, torn, wrong;
static void drop(void *p) { ((st *)p)->magic = 0; free(p); atomic_fetch_add(&dropped, 1); }
static long on_event(uint64_t id, long want) {        /* what the compiler emits for a `mut` handler */
    st *s = hook_enter(id, 1); if (!s) return -1;
    if (s->magic != 42) atomic_fetch_add(&wrong, 1);
    if (s->id && s->id != id) atomic_fetch_add(&wrong, 1);           /* an old id reached someone else's state */
    if (want == 1 && hook_enter(id, 1)) atomic_fetch_add(&wrong, 1);   /* re-entry must be refused */
    s->a++; for (volatile int i = 0; i < 20; i++) {} s->b++;
    if (s->a != s->b) atomic_fetch_add(&torn, 1);
    atomic_fetch_add_explicit(&ran, 1, memory_order_relaxed); long r = s->a; hook_leave(id, 1); return r;
}
static void *foreign(void *arg) {
    uint64_t old[8] = {0}; unsigned x = (unsigned)(uintptr_t)arg * 7919 + 1;
    while (!atomic_load(&stop)) { x = x * 1103515245 + 12345; int k = x >> 16 & 7;
        uint64_t id = (x >> 20 & 3) ? atomic_load(&ids[k]) : old[k]; if (id) { on_event(id, x >> 24 & 1); old[k] = id; } }
    return 0;
}
int main(int c, char **v) {
    long rounds = c > 1 ? atol(v[1]) : 200000; pthread_t t[4];
    for (long i = 0; i < 4; i++) pthread_create(&t[i], 0, foreign, (void *)(i + 1));
    for (long r = 0; r < rounds; r++) { int k = r & 7; uint64_t id = atomic_load(&ids[k]);
        if (id) { st *s = hook_enter(id, 1); if (s) { s->a++; s->b++; hook_leave(id, 1); } hook_close(id); }
        st *s = malloc(sizeof *s); *s = (st){42, 0, 0, 0}; atomic_fetch_add(&made, 1); uint64_t n = hook_new(s, drop);
        if ((s = hook_enter(n, 1))) { s->id = n; hook_leave(n, 1); } atomic_store(&ids[k], n); }
    atomic_store(&stop, 1); for (int i = 0; i < 4; i++) pthread_join(t[i], 0);
    for (int k = 0; k < 8; k++) hook_close(ids[k]);
    printf("made %ld dropped %ld ran %ld refused %ld torn %ld wrong %ld\n", made, dropped, ran, h_refused, torn, wrong);
    return made != dropped || torn || wrong;
}
