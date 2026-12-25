// How to hand out the items of a `par for`: five ways behind one pool of helpers, on six loads.
//   cc -O2 -pthread schedule.c -o schedule && ./schedule [THREADS] [HOGS] [ROUNDS]
// one    each hand takes the next item from a shared counter
// runs   the same counter, but a hand takes as many neighbours as it does in 100 to 400 microseconds, and never more than
//        its share of a quarter of what is left
// even   every hand gets one piece, decided at the start
// steal  even, and who is done takes half of what the fullest hand has left; hands take runs of their own piece
// alone  one thread, for scale
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { MOST = 64, SHORT = 100000, LONG = 400000, WIDEST = 1 << 14 };
enum way { ONE, RUNS, EVEN, STEAL, ALONE, WAYS };
static const char *NAMES[] = {"one", "runs", "even", "steal", "alone"};
typedef void body(void *env, int64_t from, int64_t to);
typedef struct { _Alignas(128) _Atomic uint64_t left; } piece;
typedef struct loop {
    body *run;
    void *env;
    int64_t count;
    _Alignas(128) _Atomic int64_t next;
    _Atomic int hands;
    int inside;
    piece *pieces;
    struct loop *older;
} loop;

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t more = PTHREAD_COND_INITIALIZER, less = PTHREAD_COND_INITIALIZER;
static loop *newest;
static int threads = 10;
static enum way way;

static int64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}

static uint64_t pack(int64_t from, int64_t to) { return (uint64_t)from << 32 | (uint64_t)to; }
static int64_t from_of(uint64_t p) { return (int64_t)(p >> 32); }
static int64_t to_of(uint64_t p) { return (int64_t)(p & 0xffffffff); }

static int64_t grown(int64_t run, int64_t spent) {
    return spent < SHORT && run < WIDEST ? run * 2 : spent > LONG && run > 1 ? run / 2 : run;
}

static bool left(loop *l) {
    if (way != STEAL) return atomic_load(&l->next) < (way == EVEN ? threads : l->count);
    for (int i = 0; i < threads; i++) {
        uint64_t p = atomic_load(&l->pieces[i].left);
        if (from_of(p) < to_of(p)) return true;
    }
    return false;
}

static void work(loop *l) {
    int64_t run = 1;
    if (way == ONE) {
        for (int64_t i; (i = atomic_fetch_add(&l->next, 1)) < l->count;) l->run(l->env, i, i + 1);
    } else if (way == EVEN) {
        for (int64_t i; (i = atomic_fetch_add(&l->next, 1)) < threads;) l->run(l->env, l->count * i / threads, l->count * (i + 1) / threads);
    } else if (way == RUNS) {
        int64_t at = now();
        while (true) {
            int64_t fair = (l->count - atomic_load(&l->next)) / (4 * threads) + 1;
            if (run > fair) run = fair;
            int64_t i = atomic_fetch_add(&l->next, run);
            if (i >= l->count) return;
            l->run(l->env, i, i + run < l->count ? i + run : l->count);
            int64_t then = now();
            run = grown(run, then - at);
            at = then;
        }
    } else {
        piece *mine = &l->pieces[atomic_fetch_add(&l->hands, 1) % threads];
        int64_t at = now();
        while (true) {
            uint64_t p = atomic_load(&mine->left);
            int64_t from = from_of(p), to = to_of(p);
            if (from < to) {
                int64_t end = from + run < to ? from + run : to;
                if (!atomic_compare_exchange_strong(&mine->left, &p, pack(end, to))) continue;
                l->run(l->env, from, end);
                int64_t then = now();
                run = grown(run, then - at);
                at = then;
                continue;
            }
            piece *full = NULL;
            int64_t most = 0;
            for (int i = 0; i < threads; i++) {
                uint64_t q = atomic_load(&l->pieces[i].left);
                if (to_of(q) - from_of(q) > most) most = to_of(q) - from_of(q), full = &l->pieces[i], p = q;
            }
            if (!full) return;
            int64_t half = to_of(p) - (most + 1) / 2;
            if (atomic_compare_exchange_strong(&full->left, &p, pack(from_of(p), half))) atomic_store(&mine->left, pack(half, to_of(p)));
        }
    }
}

static void *help(void *none) {
    (void)none;
    pthread_mutex_lock(&lock);
    while (true) {
        loop *found = NULL;
        for (loop *l = newest; l; l = l->older) if (left(l)) found = l;
        if (!found) {
            pthread_cond_wait(&more, &lock);
            continue;
        }
        found->inside++;
        pthread_cond_signal(&more);
        pthread_mutex_unlock(&lock);
        work(found);
        pthread_mutex_lock(&lock);
        if (!--found->inside) pthread_cond_broadcast(&less);
    }
    return NULL;
}

static void par(body *run, void *env, int64_t count) {
    if (way == ALONE) {
        run(env, 0, count);
        return;
    }
    piece pieces[MOST];
    loop l = {.run = run, .env = env, .count = count, .pieces = pieces};
    if (way == STEAL) for (int i = 0; i < threads; i++) atomic_store(&pieces[i].left, pack(count * i / threads, count * (i + 1) / threads));
    pthread_mutex_lock(&lock);
    l.older = newest;
    newest = &l;
    pthread_cond_signal(&more);
    pthread_mutex_unlock(&lock);
    work(&l);
    pthread_mutex_lock(&lock);
    for (loop **at = &newest; ; at = &(*at)->older) if (*at == &l) { *at = l.older; break; }
    while (l.inside) pthread_cond_wait(&less, &lock);
    pthread_mutex_unlock(&lock);
}

// ---- loads

static double spin(int64_t steps) {
    double x = 1;
    for (int64_t i = 0; i < steps; i++) x = x * 1.0000001 + 0.1;
    return x;
}
static double *cells;
static void tiny(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) cells[from] = cells[from] * 1.5 + 1; }
static void large(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) cells[from] = spin(2000000); }
// One item in 64 takes 200 times as long as the others.
static void uneven(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) cells[from] = spin(from * 2654435761u % 64 ? 300 : 60000); }
// All the work is at the end, where the runs have grown long.
static void late(void *env, int64_t from, int64_t to) { int64_t n = *(int64_t *)env; for (; from < to; from++) cells[from] = spin(from > n - n / 32 ? 10000 : 5); }
static void inner(void *env, int64_t from, int64_t to) { double *row = env; for (; from < to; from++) row[from] = spin(500); }
static void outer(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) par(inner, cells + from * 1000, 1000); }
static void small(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) cells[from] = spin(100); }
static void often(void *env, int64_t from, int64_t to) { (void)env; for (; from < to; from++) par(small, NULL, 1000); }

static const struct { const char *name; body *run; int64_t count; bool plain; } LOADS[] = {
    {"tiny, 20M", tiny, 20000000, false}, {"large, 23", large, 23, false}, {"uneven, 40k", uneven, 40000, false},
    {"late, 200k", late, 200000, false}, {"nested, 40 x 1000", outer, 40, false}, {"1000 small, 200 times", often, 200, true},
};

static void *hog(void *none) { volatile double x = 0; while (true) x += spin(1000000); return none; }
static int order(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
    if (argc > 1) threads = atoi(argv[1]);
    int hogs = argc > 2 ? atoi(argv[2]) : 0, rounds = argc > 3 ? atoi(argv[3]) : 9;
    pthread_t t;
    for (int i = 1; i < threads; i++) pthread_create(&t, NULL, help, NULL);
    for (int i = 0; i < hogs; i++) pthread_create(&t, NULL, hog, NULL);
    cells = calloc(20000000, sizeof *cells);
    double load[3];
    getloadavg(load, 3);
    printf("%d threads, %d hogs, load %.1f; least and middle of %d, in ms\n%-22s", threads, hogs, load[0], rounds, "");
    for (int w = 0; w < WAYS; w++) printf("%16s", NAMES[w]);
    puts("");
    for (size_t k = 0; k < sizeof LOADS / sizeof *LOADS; k++) {
        double took[WAYS][64];
        for (int r = 0; r < rounds; r++) for (int w = 0; w < WAYS; w++) {
            way = w;
            int64_t n = LOADS[k].count, at = now();
            if (LOADS[k].plain) LOADS[k].run(&n, 0, n); else par(LOADS[k].run, &n, n);
            took[w][r] = (now() - at) / 1e6;
        }
        printf("%-22s", LOADS[k].name);
        for (int w = 0; w < WAYS; w++) {
            qsort(took[w], rounds, sizeof(double), order);
            printf("%8.2f%8.2f", took[w][0], took[w][rounds / 2]);
        }
        puts("");
    }
    return 0;
}
