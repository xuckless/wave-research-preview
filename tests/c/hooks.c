// Runs src/hook.h on its own, as programs have it: `hooks NAME` runs one of the rows at the end. hooks.py starts it, with and
// without sanitizers, and with mistakes that it must notice.
#include <pthread.h>
#define WAVE_HOOKS
#define WAVE_BY_PLACE
#define WAVE_THREADS
#include "runtime.h"
/// What another thread does just before an exchange. So too before a sum into `word`, which a mistake may put in its place.
static void (*meanwhile)(void);
static void *word;
static void do_that(void) {
  void (*it)(void) = meanwhile;
  if (it) meanwhile = NULL, it();
}
#undef atomic_compare_exchange_weak_explicit
#define atomic_compare_exchange_weak_explicit(at, was, now, good, bad) (do_that(), __c11_atomic_compare_exchange_weak(at, was, now, good, bad))
#undef atomic_fetch_add
#define atomic_fetch_add(at, by) ((void *)(at) == word ? do_that() : (void)0, __c11_atomic_fetch_add(at, by, __ATOMIC_SEQ_CST))
#include "hook.h"
#include "crash.h"

#define CHECK(c) ((c) ? (void)0 : (printf("%s:%d: %s\n", __FILE__, __LINE__, #c), fflush(stdout), _Exit(3)))
#if __has_feature(thread_sanitizer) || __has_feature(address_sanitizer)
enum { ROUNDS = 4000, CALLERS = 4, FORKS = 200 };
#else
enum { ROUNDS = 60000, CALLERS = 6, FORKS = 500 };
#endif

/// `a` and `b` are alike whenever nobody is changing them. Neither is atomic.
typedef struct { uint64_t alive; int64_t a, b, id; uint8_t *text; } state;
enum { ALIVE = 0x57a7e, SHOWN = 16, KIND = 3 };
static _Atomic int64_t opened, dropped, went_in, refused;

static void state_drop(void *p) {
  state *s = p;
  CHECK(s->alive == ALIVE && s->a == s->b);
  s->alive = 0;
  wave_free(s->text, 1, 40);
  atomic_fetch_add(&dropped, 1);
}
static uint64_t state_new(void) {
  state s = {.alive = ALIVE, .id = atomic_fetch_add(&opened, 1), .text = memset(wave_alloc(1, 40), 7, 40)};
  return wave_hook_new(&s, state_drop, sizeof s, KIND, false);
}
static void state_change(state *s) {
  CHECK(s->alive == ALIVE && s->a == s->b);
  s->a++, s->text[s->a % 40] ^= 1;
  if (s->a % 64 == 0) sched_yield();
  s->b++;
}
static void state_look(const state *s) { CHECK(s->alive == ALIVE && s->a == s->b && s->text[0] < 8); }

/// What is lent for a call.
static state on_stack = {.alive = ALIVE};

static uint32_t draw(uint32_t *seed) { return *seed = *seed * 1664525 + 1013904223, *seed >> 8; }
static pthread_t start(void *(*run)(void *), void *with) {
  pthread_t t;
  CHECK(!pthread_create(&t, NULL, run, with));
  return t;
}
/// As a handler does.
static bool call(uint64_t number, wave_overlap how) {
  wave_hook *h = wave_handler_enter((void *)number, KIND, how, 0);
  if (!h) return atomic_fetch_add_explicit(&refused, 1, memory_order_relaxed), false;
  how == ALONE ? state_change(h->state) : state_look(h->state);
  wave_hook_leave(h, number, how);
  return atomic_fetch_add_explicit(&went_in, 1, memory_order_relaxed), true;
}

/// The numbers that C has. Only hook.h makes sure that whoever reads one also sees the state.
static _Atomic uint64_t shown[SHOWN];
static _Atomic bool over;
static void *callers(void *seeded) {
  uint32_t seed = (uint32_t)(uintptr_t)seeded;
  uint64_t old[64] = {0};
  while (!atomic_load_explicit(&over, memory_order_relaxed)) {
    uint32_t n = draw(&seed);
    uint64_t *mine = &old[n % 64];
    // What it calls with is often closed by now, and its place in use by another.
    if (n & 1 << 20) *mine = atomic_load_explicit(&shown[n >> 8 & (SHOWN - 1)], memory_order_relaxed);
    call(*mine, n & 1 << 21 ? ALONE : TOGETHER);
  }
  return NULL;
}
static void *owners(void *seeded) {
  uint32_t seed = (uint32_t)(uintptr_t)seeded;
  uint64_t mine[SHOWN / 2];
  _Atomic uint64_t *show = &shown[seed % 2 * (SHOWN / 2)];
  for (int i = 0; i < SHOWN / 2; i++) atomic_store_explicit(&show[i], mine[i] = state_new(), memory_order_relaxed);
  // On a busy machine these may be done before anybody else has begun, so they go on until a caller came too late.
  for (int round = 0; round < ROUNDS || !atomic_load_explicit(&refused, memory_order_relaxed); round++) {
    uint32_t i = draw(&seed) % (SHOWN / 2);
    call(mine[i], ALONE);
    wave_hook_shut(mine[i]);
    CHECK(!wave_hook_enter(mine[i], TOGETHER));
    atomic_store_explicit(&show[i], mine[i] = state_new(), memory_order_relaxed);
  }
  for (int i = 0; i < SHOWN / 2; i++) wave_hook_shut(mine[i]);
  return NULL;
}
static void all_are_gone(void) {
  wave_hooks_end();
  CHECK(atomic_load(&opened) == atomic_load(&dropped));
#ifdef WAVE_CHECKED
  CHECK(!wave_live);
#endif
}
/// Many hooks are closed and opened while others call them, also with old numbers.
static void many(void) {
  pthread_t of[CALLERS], two[2];
  for (int i = 0; i < CALLERS; i++) of[i] = start(callers, (void *)(uintptr_t)(i + 7));
  for (int i = 0; i < 2; i++) two[i] = start(owners, (void *)(uintptr_t)(i + 40));
  for (int i = 0; i < 2; i++) pthread_join(two[i], NULL);
  atomic_store(&over, true);
  for (int i = 0; i < CALLERS; i++) pthread_join(of[i], NULL);
  all_are_gone();
  CHECK(atomic_load(&went_in) && atomic_load(&refused));
  // Places were used again.
  CHECK(atomic_load(&wave_hooks.used) < 200);
}

/// Three threads that do something at the same moment, again and again.
static _Atomic int came[3];
static void meet(int who, int round) {
  atomic_store_explicit(&came[who], round, memory_order_relaxed);
  for (int i = 0; i < 3; i++) while (atomic_load_explicit(&came[i], memory_order_relaxed) < round) sched_yield();
}
static _Atomic uint64_t common;
static void *leaves(void *who) {
  for (int round = 1; round <= ROUNDS; round++) {
    meet((int)(uintptr_t)who, 2 * round);
    uint64_t number = atomic_load_explicit(&common, memory_order_relaxed);
    wave_overlap how = round % 2 ? ALONE : TOGETHER;
    wave_hook *h = wave_hook_enter(number, how);
    meet((int)(uintptr_t)who, 2 * round + 1);
    if (h) how == ALONE ? state_change(h->state) : state_look(h->state), wave_hook_leave(h, number, how);
  }
  return NULL;
}
/// It is closed just as those who are inside leave, so any of the three is the last.
static void at_once(void) {
  pthread_t two[2] = {start(leaves, (void *)1), start(leaves, (void *)2)};
  for (int round = 1; round <= ROUNDS; round++) {
    uint64_t number = state_new();
    atomic_store_explicit(&common, number, memory_order_relaxed);
    meet(0, 2 * round);
    meet(0, 2 * round + 1);
    wave_hook_shut(number);
  }
  pthread_join(two[0], NULL), pthread_join(two[1], NULL);
  all_are_gone();
}

/// What each step says, one after the other.
static void in_turn(void) {
  uint64_t n = state_new();
  wave_hook *h = wave_hook_enter(n, TOGETHER);
  CHECK(h && wave_hook_enter(n, TOGETHER) == h && !wave_hook_enter(n, ALONE));
  wave_hook_leave(h, n, TOGETHER), wave_hook_leave(h, n, TOGETHER);
  CHECK(wave_hook_enter(n, ALONE) == h && !wave_hook_enter(n, ALONE) && !wave_hook_enter(n, TOGETHER));
  // Closed while it is in use, it is freed when that is over, and nobody else comes in.
  CHECK(wave_hook_shut(n) && !wave_hook_enter(n, TOGETHER) && !atomic_load(&dropped));
  state_change(h->state);
  wave_hook_leave(h, n, ALONE);
  CHECK(atomic_load(&dropped) == 1);
  // The place is used again, under another number.
  uint64_t m = state_new();
  CHECK(HOOK_SLOT(m) == HOOK_SLOT(n) && m != n && !wave_hook_enter(n, TOGETHER));
  wave_hook_shut(m);
  // Numbers that nobody was given.
  for (uint64_t made_up = 0; made_up < 1 << 26; made_up += 4093) CHECK(!wave_hook_enter(made_up, TOGETHER));
  CHECK(!wave_hook_enter(UINT64_MAX, TOGETHER));
  all_are_gone();
}

/// As many inside as the word can count.
static void crowded(void) {
  uint64_t n = state_new();
  wave_hook *h = wave_hook_enter(n, TOGETHER);
  for (int i = 1; i < HOOK_TOGETHER; i++) CHECK(wave_hook_enter(n, TOGETHER));
  CHECK(!wave_hook_enter(n, TOGETHER) && !wave_hook_enter(n, ALONE));
  for (int i = 0; i < HOOK_TOGETHER; i++) wave_hook_leave(h, n, TOGETHER);
  CHECK(wave_hook_enter(n, ALONE));
  wave_hook_leave(h, n, ALONE), wave_hook_shut(n);
  all_are_gone();
}

/// It is closed, and its place taken again, between the look of one who comes and its coming in.
static uint64_t looked_at, taken;
static void close_it(void) { wave_hook_shut(looked_at), taken = state_new(); }
static void between(void) {
  looked_at = state_new();
  meanwhile = close_it, word = &wave_hook_at(HOOK_SLOT(looked_at))->word;
  CHECK(!wave_hook_enter(looked_at, TOGETHER));
  CHECK(taken && HOOK_SLOT(taken) == HOOK_SLOT(looked_at));
  wave_hook_shut(taken);
  all_are_gone();
}

/// After its last generation a place is used no more, since a number would come again.
static void worn_out(void) {
  uint64_t first = state_new();
  wave_hook_shut(first);
  uint32_t slot = HOOK_SLOT(first);
  atomic_store(&wave_hook_at(slot)->word, ((UINT64_C(1) << (64 - SLOT_BITS)) - 1) << SLOT_BITS);
  uint64_t last = state_new();
  CHECK(HOOK_SLOT(last) == slot && call(last, ALONE));
  wave_hook_shut(last);
  CHECK(!call(last, ALONE) && !call(slot, ALONE) && !call(first, ALONE));
  CHECK(HOOK_SLOT(state_new()) != slot);
}

/// While somebody takes the first free place, others take the first two and give back the first.
static uint64_t second;
static void take_two(void) {
  uint64_t first = state_new();
  second = state_new();
  wave_hook_shut(first);
}
static void swapped(void) {
  uint64_t n[3];
  for (int i = 0; i < 3; i++) n[i] = state_new();
  for (int i = 0; i < 3; i++) wave_hook_shut(n[i]);
  meanwhile = take_two;
  n[0] = state_new(), n[1] = state_new();
  CHECK(second && HOOK_SLOT(n[0]) != HOOK_SLOT(second) && HOOK_SLOT(n[1]) != HOOK_SLOT(second));
  wave_hook_shut(n[0]), wave_hook_shut(n[1]), wave_hook_shut(second);
  all_are_gone();
}

/// The child has only the thread that forked. What was there before is refused and never freed, but for what that thread has
/// lent, and new ones work.
static void forked(void) {
  uint64_t used = state_new(), free = state_new();
  void *own = wave_lent_open(&on_stack, KIND);
  wave_hook *h = wave_hook_enter(used, ALONE);
  pid_t child = fork();
  if (!child) {
    alarm(60);
    CHECK(!call(used, ALONE) && !call(free, ALONE) && !call(free, TOGETHER));
    // This thread was in the one, and comes out of it.
    wave_hook_leave(h, used, ALONE);
    CHECK(wave_hook_shut(used) && wave_hook_shut(free) && !atomic_load(&dropped));
    uint64_t new = state_new();
    // The parent may have given out more places of that chunk since, whose numbers must not come again.
    CHECK(HOOK_SLOT(new) / HOOK_CHUNK > HOOK_SLOT(free) / HOOK_CHUNK);
    CHECK(wave_lent_enter(own, KIND, 0)), wave_hook_give_back((uint64_t)own), wave_lent_close(own, 0);
    CHECK(call(new, TOGETHER) && !wave_hook_shut(new) && atomic_load(&dropped) == 1);
    wave_hooks_end();
    _exit(9);
  }
  int how;
  CHECK(waitpid(child, &how, 0) == child && WIFEXITED(how) && WEXITSTATUS(how) == 9);
  wave_hook_leave(h, used, ALONE);
  wave_lent_close(own, 0);
  CHECK(call(used, ALONE) && call(free, ALONE));
  wave_hook_shut(used), wave_hook_shut(free);
  all_are_gone();
}

/// The program is over, and waits for a handler that is not.
static void *takes_its_time(void *number) {
  usleep(200000);
  state_change(wave_hook_at(HOOK_SLOT((uint64_t)number))->state);
  wave_hook_give_back((uint64_t)number);
  return NULL;
}
static void late(void) {
  uint64_t n = state_new();
  CHECK(wave_hook_enter(n, ALONE) && wave_hook_shut(n));
  pthread_t other = start(takes_its_time, (void *)n);
  all_are_gone();
  pthread_join(other, NULL);
}
static void never(void) {
  uint64_t n = state_new();
  CHECK(wave_hook_enter(n, ALONE) && wave_hook_shut(n));
  wave_hooks_end();
}

// ---- a context that is lent for a call

static void *lent;
static void *uses(void *number) { return wave_lent_enter(number, KIND, 0)->state; }
static void lent_well(void) {
  void *first = wave_lent_open(&on_stack, KIND), *second = wave_lent_open(&on_stack, KIND + 1);
  for (int i = 0; i < 3; i++) CHECK(uses(first) == &on_stack), wave_hook_give_back((uint64_t)first);
  wave_lent_close(second, 0), wave_lent_close(first, 0);
  CHECK(on_stack.alive == ALIVE && !atomic_load(&wave_hooks.states));
}
/// The system copies the memory of a child page by page, while other threads of the parent go on. So the child may see an
/// older list of free places beside newer places.
static _Atomic bool enough;
static void *lends(void *with) {
  while (!atomic_load(&enough)) {
    uint64_t n[5];
    for (int i = 0; i < 5; i++) n[i] = (uint64_t)wave_lent_open(&on_stack, KIND), CHECK(wave_hook_enter(n[i], ALONE));
    for (int i = 0; i < 5; i++) wave_hook_give_back(n[i]), wave_hook_shut(n[i]);
  }
  return with;
}
static void copied(void) {
  pthread_t others[3];
  for (int i = 0; i < 3; i++) others[i] = start(lends, NULL);
  for (int k = 0; k < FORKS; k++) {
    pid_t child = fork();
    if (!child) {
      alarm(60);
      uint64_t n[40];
      for (int i = 0; i < 40; i++) {
        n[i] = (uint64_t)wave_lent_open(&on_stack, KIND);
        if (!wave_hook_enter(n[i], ALONE)) _exit(4);
        for (int j = 0; j < i; j++) if (HOOK_SLOT(n[i]) == HOOK_SLOT(n[j])) _exit(5);
      }
      _exit(0);
    }
    int how = 0;
    CHECK(waitpid(child, &how, 0) == child);
    if (how) printf("fork %d: the child ended with %x\n", k, how), fflush(stdout), _Exit(3);
  }
  atomic_store(&enough, true);
  for (int i = 0; i < 3; i++) pthread_join(others[i], NULL);
}
static void lent_late(void) { lent = wave_lent_open(&on_stack, KIND), wave_lent_close(lent, 0), uses(lent); }
static void lent_twice(void) { uses(lent = wave_lent_open(&on_stack, KIND)), uses(lent); }
static void lent_elsewhere(void) { pthread_join(start(uses, wave_lent_open(&on_stack, KIND)), NULL); }
static void lent_kept(void) { uses(lent = wave_lent_open(&on_stack, KIND)), wave_lent_close(lent, 0); }
static void lent_other(void) { uses(wave_lent_open(&on_stack, KIND + 1)); }
static void made_up(void) { uses((void *)UINT64_C(0x123456789)); }

static const struct { const char *name; void (*run)(void); } rows[] = {
  {"in_turn", in_turn}, {"between", between}, {"many", many}, {"at_once", at_once}, {"crowded", crowded}, {"worn_out", worn_out}, {"swapped", swapped}, {"forked", forked}, {"copied", copied}, {"late", late}, {"never", never},
  {"lent_well", lent_well}, {"lent_late", lent_late}, {"lent_twice", lent_twice}, {"lent_elsewhere", lent_elsewhere}, {"lent_kept", lent_kept}, {"lent_other", lent_other}, {"made_up", made_up},
};
int main(int count, char **args) {
  wave_paths = (const char *const[]){"t"};
  wave_hooks_first();
  for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) if (count == 2 && !strcmp(args[1], rows[i].name)) return rows[i].run(), 0;
  return 2;
}
