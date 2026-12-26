// What C is given of a `hook`, copied behind the rest of the runtime into programs with functions that C calls back.
//
// C gets a number, never a pointer: a slot in a table and a generation. It may keep the number for ever, and call with it
// from any thread. The slot has one word, and whoever comes or goes changes that in one atomic step. proofs/Hook.lean
// proves of these steps that no state is used after it was freed, that nobody shares one with somebody who changes it, and
// that each is freed once. [name] says which step of the proof a line is.
//
//   word    generation:40 | open:1 | alone:1 | together:22
//   number  generation:40 | slot:24
//
// A slot is never given back to the system, so an old number finds a word there with a newer generation, and is refused.
_Static_assert(sizeof(void *) == 8, "a number of 64 bits goes where C has a `void *`");

#define HOOK_SLOT(number) ((uint32_t)(number) & ((1 << SLOT_BITS) - 1))
enum { SLOT_BITS = 24, HOOK_CHUNK = 256, HOOK_CHUNKS = (1 << SLOT_BITS) / HOOK_CHUNK, HOOK_TOGETHER = (1 << 22) - 1, HOOK_ALONE = 1 << 22, HOOK_OPEN = 1 << 23 };
#define HOOK_HELD (HOOK_ALONE | HOOK_TOGETHER)
#define HOOK_GENERATION(w) ((w) >> SLOT_BITS)

/// How whoever is inside has the state. The value is what that adds to the word.
typedef enum { TOGETHER = 1, ALONE = HOOK_ALONE } wave_overlap;

/// A word of zeros is one that is not open. The others are only touched before it opens and by whoever is last out.
typedef struct {
  _Alignas(64) _Atomic uint64_t word;
  void *state;
  void (*drop)(void *);
  size_t size;               // of the state, or zero when it is lent for a call
  uint32_t kind;             // which type the state has
  _Atomic uint32_t next;     // among the free slots
  bool sends;                // the state has an end of a channel
  pthread_t lender;          // who lends it for a call
} wave_hook;

static struct {
  /// A chunk comes when it is needed, and stays where it is.
  _Atomic(wave_hook *) chunks[HOOK_CHUNKS];
  /// The first free slot below a count of how many came on the list, so that nobody takes it for the one it was before. Slot 0
  /// ends the list, and is never handed out, so no number is a null pointer.
  _Alignas(64) _Atomic uint64_t free;
  _Atomic uint32_t used;
  _Atomic int64_t states;    // that are not freed yet
} wave_hooks = {.used = 1};

/// Null for a number that never was one.
static inline wave_hook *wave_hook_at(uint32_t slot) {
  wave_hook *chunk = atomic_load_explicit(&wave_hooks.chunks[slot / HOOK_CHUNK], memory_order_acquire);
  return chunk ? &chunk[slot % HOOK_CHUNK] : NULL;
}

/// The system copies the memory of a child piece by piece, while other threads of the parent go on. So a list of free slots
/// may be older than the slots are, and a state be half changed. The child touches none of it: what C knows from before is
/// refused, stays in use, and is never freed. New hooks go into chunks of their own. Only what the thread that forked has
/// lent stays, since nobody else ever is in that.
static void wave_hooks_forget(void) {
  uint32_t chunks = 0;
  for (uint32_t c = 0; c < HOOK_CHUNKS; c++) {
    wave_hook *chunk = atomic_load(&wave_hooks.chunks[c]);
    if (!chunk) continue;
    chunks = c + 1;
    for (wave_hook *h = chunk; h < chunk + HOOK_CHUNK; h++) {
      uint64_t word = atomic_load(&h->word);
      if (word & HOOK_OPEN && !h->size && pthread_equal(h->lender, pthread_self())) continue;
      // One more is inside, who never leaves. This thread may be in it as well, and does.
      atomic_store(&h->word, (word & ~(uint64_t)HOOK_OPEN) + TOGETHER);
    }
  }
  atomic_store(&wave_hooks.free, 0);
  atomic_store(&wave_hooks.used, chunks ? chunks * HOOK_CHUNK : 1);
  atomic_store(&wave_hooks.states, 0);
#ifdef WAVE_ACROSS
  atomic_store(&wave_outside, 0);
#endif
}
/// A program does this before it has a second thread, and a library before its first hook.
static void wave_hooks_first(void) {
  if (pthread_atfork(NULL, NULL, wave_hooks_forget)) wave_trap(0, "out of memory");
}

/// A slot that never was used.
static uint32_t wave_hook_fresh(void) {
#ifdef WAVE_LIBRARY
  static wave_first once = WAVE_FIRST;
  wave_once(&once, wave_hooks_first);
#endif
  uint32_t slot = atomic_fetch_add(&wave_hooks.used, 1);
  if (UNLIKELY(slot >= HOOK_CHUNKS * HOOK_CHUNK)) wave_trap(0, "there are too many hooks: %u are open", slot);
  _Atomic(wave_hook *) *chunk = &wave_hooks.chunks[slot / HOOK_CHUNK];
  if (!atomic_load_explicit(chunk, memory_order_acquire)) {
    // Not counted with what the program allocates, since it is never freed.
    void *new = NULL;
    if (posix_memalign(&new, _Alignof(wave_hook), HOOK_CHUNK * sizeof(wave_hook))) wave_trap(0, "out of memory");
    memset(new, 0, HOOK_CHUNK * sizeof(wave_hook));
    wave_hook *none = NULL;
    if (!atomic_compare_exchange_strong(chunk, &none, new)) free(new);
  }
  // Generations begin with 1.
  atomic_store_explicit(&wave_hook_at(slot)->word, UINT64_C(1) << SLOT_BITS, memory_order_relaxed);
  return slot;
}
static uint32_t wave_hook_slot(void) {
  uint64_t first = atomic_load_explicit(&wave_hooks.free, memory_order_acquire);
  uint32_t slot;
  uint64_t rest;
  do {
    slot = HOOK_SLOT(first);
    if (!slot) return wave_hook_fresh();
    // Somebody else may have taken it meanwhile. Then this is wrong, and the exchange fails.
    rest = atomic_load_explicit(&wave_hook_at(slot)->next, memory_order_relaxed);
  } while (!atomic_compare_exchange_weak_explicit(&wave_hooks.free, &first, first - slot + rest, memory_order_acquire, memory_order_acquire));
  return slot;
}

/// The number for a state that is in place from here on.
static uint64_t wave_hook_open(void *state, void (*drop)(void *), size_t size, uint32_t kind, bool sends) {
  uint32_t slot = wave_hook_slot();
  wave_hook *h = wave_hook_at(slot);
  h->state = state, h->drop = drop, h->size = size, h->kind = kind, h->sends = sends, h->lender = pthread_self(); // [init]
  uint64_t word = atomic_load_explicit(&h->word, memory_order_relaxed);
  // Whoever comes in sees the state, since it sees this.
  atomic_store_explicit(&h->word, word | HOOK_OPEN, memory_order_release); // [opens]
  return HOOK_GENERATION(word) << SLOT_BITS | slot;
}

/// Null when the hook is closed, or in use by somebody who is not to be met. Nobody ever waits here.
static inline wave_hook *wave_hook_enter(uint64_t number, wave_overlap how) {
  wave_hook *h = wave_hook_at(HOOK_SLOT(number));
  if (UNLIKELY(!h)) return NULL;
  uint64_t word = atomic_load_explicit(&h->word, memory_order_relaxed);
  do {
    if (UNLIKELY(HOOK_GENERATION(word) != HOOK_GENERATION(number) || !(word & HOOK_OPEN) || word & (how == ALONE ? HOOK_HELD : HOOK_ALONE))) return NULL;
    if (UNLIKELY((word & HOOK_TOGETHER) == HOOK_TOGETHER)) return NULL;
    // It sees all that was done to the state by those who left.
  } while (!atomic_compare_exchange_weak_explicit(&h->word, &word, word + how, memory_order_acquire, memory_order_relaxed)); // [enterR] [enterW]
  return h;
}

#ifdef WAVE_ACROSS
/// Threads of C may wake a task as long as a hook has an end of a channel, so meanwhile no wait is a deadlock.
static void wave_hook_sends(int by) {
  if (atomic_fetch_add(&wave_outside, by) + by) return;
  // Those who counted on it look again, unless the main task has ended and they are going.
  pthread_mutex_lock(&wave_threads.lock);
  for (int i = 0; wave_threads.all[0] && i < wave_threads.count; i++) wave_ring(wave_threads.all[i]);
  pthread_mutex_unlock(&wave_threads.lock);
}
#endif

/// Nobody is inside and nobody comes any more. One thread gets here for each generation.
__attribute__((noinline)) static void wave_hook_last(wave_hook *h, uint32_t slot, uint64_t word) {
  // Whoever gets the slot next writes these, so nothing reads them once it is on the list.
  bool kept = h->size;
  if (kept) { // [free]
    h->drop(h->state);
    wave_free(h->state, 1, h->size);
    // This may be a thread of C, which nobody tells that it ends.
    wave_thread_over();
#ifdef WAVE_ACROSS
    if (h->sends) wave_hook_sends(-1);
#endif
  }
  uint64_t next = HOOK_GENERATION(word) + 1;
  atomic_store_explicit(&h->word, next << SLOT_BITS, memory_order_release); // [publish]
  // After the last generation the word is zero again. No number has that one, and the slot is used no more.
  if (next < UINT64_C(1) << (64 - SLOT_BITS)) {
    uint64_t first = atomic_load_explicit(&wave_hooks.free, memory_order_relaxed);
    do atomic_store_explicit(&h->next, HOOK_SLOT(first), memory_order_relaxed);
    while (!atomic_compare_exchange_weak_explicit(&wave_hooks.free, &first, ((first >> SLOT_BITS) + 1) << SLOT_BITS | slot, memory_order_release, memory_order_relaxed));
  }
  if (kept) atomic_fetch_sub(&wave_hooks.states, 1);
}

/// Of those who leave a closed hook, and the one who closes it, exactly one finds it empty. Whatever the others did to the
/// state comes before that.
static inline void wave_hook_leave(wave_hook *h, uint64_t number, wave_overlap how) {
  uint64_t word = atomic_fetch_sub_explicit(&h->word, how, memory_order_acq_rel) - how; // [leaveR] [leaveW]
  if (UNLIKELY(!(word & (HOOK_OPEN | HOOK_HELD)))) wave_hook_last(h, HOOK_SLOT(number), word);
}
/// What `hook.state` had.
static void wave_hook_give_back(uint64_t number) { wave_hook_leave(wave_hook_at(HOOK_SLOT(number)), number, ALONE); }
/// Says whether somebody was still inside.
static bool wave_hook_shut(uint64_t number) {
  uint32_t slot = HOOK_SLOT(number);
  wave_hook *h = wave_hook_at(slot);
  uint64_t word = atomic_fetch_and_explicit(&h->word, ~(uint64_t)HOOK_OPEN, memory_order_acq_rel); // [close]
  if (word & HOOK_HELD) return true;
  wave_hook_last(h, slot, word);
  return false;
}

#ifdef WAVE_TESTS
/// The child in which a test runs has the thread that forked.
static void wave_called_in_test(wave_at at) {
  if (!pthread_equal(pthread_self(), wave_tests_on)) wave_trap(at, "C called this on a thread of its own, and a test has only one");
}
#endif

// ---- `hook`

/// Moves a state of `size` bytes from `from`.
static uint64_t wave_hook_new(const void *from, void (*drop)(void *), size_t size, uint32_t kind, bool sends) {
  void *state = memcpy(wave_alloc(1, size), from, size);
  atomic_fetch_add(&wave_hooks.states, 1);
#ifdef WAVE_ACROSS
  if (sends) wave_hook_sends(1);
#endif
  return wave_hook_open(state, drop, size, kind, sends);
}

/// For a handler, which C calls with whatever number it has.
static inline wave_hook *wave_handler_enter(void *number, uint32_t kind, wave_overlap how, wave_at at) {
  wave_hook *h = wave_hook_enter((uint64_t)number, how);
  // Nobody changes it before the last one is out.
  if (h && UNLIKELY(h->kind != kind)) wave_trap(at, "C called this with the number of a hook that has another state");
  return h;
}

#ifndef WAVE_LIBRARY
/// The program has closed every hook. What still runs in one ends, for so long as a cleanup may take.
static void wave_hooks_end(void) {
  enum { SECONDS = 5, LOOKS_A_SECOND = 1000 };
  for (int looks = 0; atomic_load(&wave_hooks.states); looks++) {
    if (looks == SECONDS * LOOKS_A_SECOND) wave_trap(0, "the program has ended, and C is still inside a handler of a closed `hook` after 5 seconds");
    nanosleep(&(struct timespec){0, 1000000000 / LOOKS_A_SECOND}, NULL);
  }
}
#endif

// ---- what a caller lends for one call

/// Such a context has a slot too, so C cannot use it after the call, nor while it is in use.
static void *wave_lent_open(void *context, uint32_t kind) { return (void *)wave_hook_open(context, NULL, 0, kind, false); }
static void wave_lent_close(void *number, wave_at at) {
  if (UNLIKELY(wave_hook_shut((uint64_t)number))) wave_trap(at, "C came back, and is still inside a function that it was lent a context for");
}
static inline wave_hook *wave_lent_enter(void *number, uint32_t kind, wave_at at) {
  wave_hook *h = wave_handler_enter(number, kind, ALONE, at);
  if (UNLIKELY(!h)) wave_trap(at, "C called this while its context was in use, or after the call was over that lent it");
  if (UNLIKELY(!pthread_equal(h->lender, pthread_self()))) wave_trap(at, "C called this on another thread than that of the call that lent its context");
  return h;
}
