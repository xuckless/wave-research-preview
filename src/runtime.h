// The runtime of compiled Wave, copied to the top of every emitted C file.
//
// Two rules hold everywhere. A value of all zero bytes owns nothing, so dropping it does nothing. A `string` or `vec`
// with `cap` 0 and a `blob` without `copies` do not own their data, which is a literal or `wave_nowhere`; a data pointer
// is never null.
//
// WAVE_CHECKED counts allocations and fails the program if one is left. WAVE_TESTS keeps files in memory and prints nothing.
#include <dirent.h>
#ifdef __APPLE__
#include <dlfcn.h>
#endif
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
// Not with C that the program calls: glibc would tell it the limits of the first stack.
#if defined(__GLIBC__) && !defined(WAVE_CALLS_C) && !__has_feature(address_sanitizer) && !__has_feature(thread_sanitizer)
#define WAVE_SWITCHES_STACK
#include <malloc.h>
#include <ucontext.h>
#endif

typedef __int128 big;
typedef unsigned __int128 ubig;
typedef uint8_t unit;
/// Where a place stands in the tables that `Emit::close` makes, or 0.
typedef uint64_t wave_at;
typedef struct { const uint8_t *data; int64_t len; } str;
/// Text keeps a zero after its last byte.
typedef struct { uint8_t *data; int64_t len, cap; } string;
typedef struct { uint32_t index, generation; } handle;
/// What the checker takes a type to be, in `src/size.rs`.
#ifdef WAVE_CHECKED
#define WAVE_SIZED(T, N) _Static_assert(sizeof(struct T) == N, "the size of " #T)
#else
#define WAVE_SIZED(T, N) _Static_assert(1, "")
#endif
/// What every `vec` and `store` looks like when its element type does not matter.
typedef struct { void *data; int64_t len, cap; } wave_list;

#define UNLIKELY(c) __builtin_expect(!!(c), 0)
#define INLINE __attribute__((always_inline))
#ifdef WAVE_MEASURED
/// `wave facts` looks for the place of each trap in what Clang leaves, so none may be built into the function that traps.
#define COLD __attribute__((noreturn, noinline, cold, used))
#else
#define COLD __attribute__((noreturn, noinline, cold))
#endif
/// A C function under the name it has there.
#define C_NAME(name) __asm__(C_NAME_OF(__USER_LABEL_PREFIX__) name)
#define C_NAME_OF(prefix) C_NAME_TEXT(prefix)
#define C_NAME_TEXT(prefix) #prefix
/// Dropping and copying what owns nothing.
#define NOTHING(p) ((void)(p))
#define PLAIN(p) (*(p))
/// Where crash.h finds by which functions Wave begins, on a thread or in an export, and what C called back. The linker puts
/// sections of one name together, so those of a library have an ending of its own.
#ifndef WAVE_WHOSE
#define WAVE_WHOSE ""
#endif
#define WAVE_BEGINS "w_own" WAVE_WHOSE
#define WAVE_BACK "w_back" WAVE_WHOSE
#ifdef __APPLE__
#define WAVE_CODE(name) __attribute__((noinline, section("__TEXT," name ",regular,pure_instructions")))
#else
#define WAVE_CODE(name) __attribute__((noinline, section(name)))
#endif
#define TEXT(s) ((str){(const uint8_t *)(s), sizeof(s) - 1})

static _Alignas(16) uint8_t wave_nowhere[16];
/// The files of the program, that of `main` first.
static const char *const *wave_paths;
#define wave_file (*wave_paths)
#ifndef WAVE_PLACE
#define WAVE_PLACE(at) ((at) ? *(const uint64_t *)(at) : 0)
#endif
/// The parts of a place, as `Parts::tables` puts them together.
#define WAVE_PATH(at) (wave_paths[WAVE_PLACE(at) >> 20 & 0xFFFFF])
#define WAVE_LINE(at) ((unsigned)(WAVE_PLACE(at) >> 40))
#define WAVE_COL(at) ((unsigned)WAVE_PLACE(at) & 0xFFFFF)

// ---- traps

enum { TRAPPED = 101, LEAKED = 99, LOST = 1 };
/// How deep calls may go: `calls` in `wave.toml`, which stands above all this where it says another number.
#ifndef MAX_CALLS
#define MAX_CALLS 10000
#endif
#define WAVE_SETS_CALLS "`calls` in wave.toml sets how many"

#ifdef WAVE_THREADS
/// Two threads may stop the program at the same time. Only the first gets to say why.
static atomic_flag wave_said = ATOMIC_FLAG_INIT;
static void wave_last_words(void) {
  if (atomic_flag_test_and_set(&wave_said)) while (true) pause();
}
#else
#define wave_last_words() ((void)0)
#endif
#ifdef WAVE_THREADS
/// One for each thread, and a count that goes up and down on several.
#define WAVE_OWN _Thread_local
#define COUNT_UP(n) ((void)__atomic_fetch_add(n, 1, __ATOMIC_RELAXED))
#define COUNT_DOWN(n) __atomic_sub_fetch(n, 1, __ATOMIC_ACQ_REL)
#else
#define WAVE_OWN
#define COUNT_UP(n) ((void)++*(n))
#define COUNT_DOWN(n) (--*(n))
#endif

#ifdef WAVE_ISOLATES
#include <setjmp.h>
/// The one that this thread works in. A trap in there ends that work alone. See alloc.h and isolate.h.
typedef struct wave_isolate wave_isolate;
static WAVE_OWN wave_isolate *wave_in;
/// A moment that has passed when some isolate should have ended before it, or zero.
static _Atomic int64_t wave_passed;
/// Whether anybody is to look at that. Each round of a loop asks this, or each block of them. A function that may recurse
/// compares its depth with `wave_most_calls`, which is zero in that case, since a second branch there costs a quarter of a
/// small function. All threads pay for the answer, so it is not yes all the time that somebody is late. See isolate.h.
#ifdef WAVE_AWAY
/// This thread tries work that may begin again elsewhere, and so nobody may hear of it before it is over. See away.h.
static WAVE_OWN bool wave_tries_first, wave_thrown;
/// The isolate around that work, if any.
static WAVE_OWN wave_isolate *wave_tried_in;
COLD static void wave_try_over(void);
#define WAVE_HEARD if (UNLIKELY(wave_tries_first)) wave_try_over()
#endif
static _Atomic bool wave_tries;
static _Atomic int wave_most_calls = MAX_CALLS;
#define WAVE_MOST_CALLS atomic_load_explicit(&wave_most_calls, memory_order_relaxed)
/// Called where it almost never is, so it saves the registers and not the loop.
#define WAVE_SELDOM __attribute__((cold, noinline, preserve_most))
WAVE_SELDOM static void wave_late(wave_at at);
#define WAVE_LOOK(at) if (UNLIKELY(atomic_load_explicit(&wave_tries, memory_order_relaxed))) wave_late(at)
/// Behind what may take long, so that work which does nothing else is not missed by all the tries.
#define WAVE_LOOK_BEHIND(at) if (UNLIKELY(atomic_load_explicit(&wave_passed, memory_order_relaxed))) wave_late(at)
COLD static void wave_isolate_ends(void);
#endif
#ifdef WAVE_LIBRARY
#include "library.h"
#else
#ifdef WAVE_PROC
/// A trap leaves no child behind. See proc.h.
static void wave_children_end(void);

#endif
COLD static void wave_trap(wave_at at, const char *message, ...) {
#ifdef WAVE_ISOLATES
#ifdef WAVE_TESTS
  if (wave_in) wave_isolate_ends();
#endif
  if (!wave_in) wave_last_words();
  flockfile(stderr);
#else
  wave_last_words();
#endif
  fflush(stdout);
  if (at) fprintf(stderr, "%s:%u:%u: trap: ", WAVE_PATH(at), WAVE_LINE(at), WAVE_COL(at));
  else fprintf(stderr, "%s: trap: ", wave_file);
  va_list parts;
  va_start(parts, message);
  vfprintf(stderr, message, parts);
  va_end(parts);
  fputc('\n', stderr);
#ifdef WAVE_ISOLATES
  funlockfile(stderr);
  if (wave_in) wave_isolate_ends();
#endif
#ifdef WAVE_PROC
  wave_children_end();
#endif
  _Exit(TRAPPED);
}

#define wave_thread_start pthread_create
typedef pthread_once_t wave_first;
#define WAVE_FIRST PTHREAD_ONCE_INIT
#define wave_once pthread_once
#endif
#ifdef WAVE_BY_PLACE
#include "stack.h"
#else
COLD static void trap_depth(const char *name, wave_at at) { wave_trap(at, "the stack is full: %d calls deep, in `%s`; " WAVE_SETS_CALLS, MAX_CALLS, name); }
/// How many calls deep a function is.
typedef int wave_deep;
#define WAVE_FULL(depth, most) ((depth) >= (most))
#define WAVE_ON_THIS(depth) (depth)
#endif
/// How every function begins, so it is short.
#define DEEP(most) if (UNLIKELY(WAVE_FULL(depth, most)))

/// Room for the 39 digits, the sign and the end.
typedef struct { char text[48]; } wave_digits;

static wave_digits wave_decimal(big n) {
  wave_digits out;
  ubig left = n < 0 ? -(ubig)n : (ubig)n;
  int i = sizeof out.text - 1;
  out.text[i] = 0;
  do out.text[--i] = (char)('0' + (int)(left % 10)); while (left /= 10);
  if (n < 0) out.text[--i] = '-';
  memmove(out.text, out.text + i, sizeof out.text - (size_t)i);
  return out;
}
#define DECIMAL(n) (wave_decimal(n).text)

COLD static void trap_fit(big a, const char *op, big b, const char *type, wave_at at) { wave_trap(at, "%s %s %s does not fit in `%s`", DECIMAL(a), op, DECIMAL(b), type); }
COLD static void trap_one(const char *before, big n, const char *after, const char *type, wave_at at) { wave_trap(at, "%s%s%s does not fit in `%s`", before, DECIMAL(n), after, type); }
COLD static void trap_zero(big a, const char *op, wave_at at) { wave_trap(at, "%s %s 0 divides by zero", DECIMAL(a), op); }
COLD static void trap_shift(big a, const char *op, big b, int bits, wave_at at) { wave_trap(at, "%s %s %s shifts a %d-bit number too far", DECIMAL(a), op, DECIMAL(b), bits); }
COLD static void trap_index(const char *what, big i, const char *of, int64_t len, wave_at at) { wave_trap(at, "%s%s is outside %s of %lld", what, DECIMAL(i), of, (long long)len); }
COLD static void trap_range(big a, big b, int64_t len, wave_at at) { wave_trap(at, "%s..%s is outside a length of %lld", DECIMAL(a), DECIMAL(b), (long long)len); }
COLD static void trap_cut(int64_t a, int64_t b, wave_at at) { wave_trap(at, "%lld..%lld cuts a character in half", (long long)a, (long long)b); }
COLD static void trap_false(const char *what, wave_at at) { wave_trap(at, "%s", what); }
COLD static void trap_sides(const char *what, big a, big b, wave_at at) { wave_trap(at, "%s: the sides are %s and %s", what, DECIMAL(a), DECIMAL(b)); }
COLD static void trap_stale(wave_at at) { wave_trap(at, "this handle is stale: its element was removed"); }

// ---- memory

#ifndef WAVE_ISOLATES
#define wave_no_memory() wave_trap(0, "out of memory")
#endif
/// For what is asked of the system once, at the beginning.
static inline void wave_must(const char *what, int error) {
  if (UNLIKELY(error)) wave_trap(0, "the system refused %s: %s", what, strerror(error));
}
#include "alloc.h"
#include "mutex.h"

static void *wave_check(void *p) {
  if (UNLIKELY(!p)) wave_no_memory();
  return p;
}
static size_t wave_bytes(int64_t count, size_t size) {
  size_t bytes;
  if (UNLIKELY(__builtin_mul_overflow(count, size, &bytes))) wave_no_memory();
  return bytes;
}
__attribute__((noinline)) static void *wave_alloc_any(size_t bytes) { return wave_check(wave_get(bytes)); }
__attribute__((noinline)) static void wave_free_any(void *p, size_t bytes) { wave_put_back(p, bytes); }
/// Neither number is ever zero. Where Clang knows the size it knows the class too, and little is left to do in place.
static INLINE inline void *wave_alloc(int64_t count, size_t size) {
  size_t bytes = wave_bytes(count, size);
  return __builtin_constant_p(bytes) ? wave_check(wave_get(bytes)) : wave_alloc_any(bytes);
}
/// `count` times `size` is what it was for `wave_alloc`, where it had room.
static INLINE inline void wave_free(void *p, int64_t count, size_t size) {
  size_t bytes = (size_t)count * size;
  if (__builtin_constant_p(bytes)) wave_put_back(p, bytes); else wave_free_any(p, bytes);
}
static void *wave_resize(void *p, int64_t old, int64_t count, size_t size) { return wave_check(wave_get_more(p, (size_t)old * size, wave_bytes(count, size))); }
/// Moves a list to where `cap` elements have room.
static void wave_move(wave_list *v, int64_t cap, size_t size) {
  void *data = v->cap ? wave_resize(v->data, v->cap, cap, size) : wave_alloc(cap, size);
  if (!v->cap && v->len) memcpy(data, v->data, (size_t)v->len * size);
  v->data = data;
  v->cap = cap;
}
/// Leaves a list as many places as it has elements, in constant time.
static void wave_fill(wave_list *v, size_t size) {
  if (v->cap == v->len) return;
  size_t old = (size_t)v->cap * size, bytes = (size_t)v->len * size;
  if (!v->len) wave_free(v->data, v->cap, size), v->data = (void *)wave_nowhere;
  else v->data = wave_check(wave_get_less(v->data, old, bytes));
  v->cap = v->len;
}
/// Makes room for one more element.
__attribute__((noinline)) static void wave_grow(wave_list *v, size_t size) { wave_move(v, v->cap ? v->cap * 2 : 4, size); }
/// The same for a full list that C may keep in registers, so nobody is told where it lies.
__attribute__((noinline)) static void *wave_grown(void *data, int64_t cap, size_t size) {
  wave_list v = {data, cap, cap};
  wave_grow(&v, size);
  return v.data;
}
/// Longer lists grow as they go. A sanitizer ends the program that asks it for too much.
#ifdef WAVE_CHECKED
#define MOST_AHEAD ((uint64_t)1 << 30)
#else
#define MOST_AHEAD ((uint64_t)1 << 38)
#endif
/// The bytes for a list that is about to get longer by a loop, or null where it has to grow as it goes: when there is not
/// so much memory, and in an isolate, as room.rs says.
__attribute__((noinline, malloc)) static void *wave_ahead(size_t bytes) {
#ifdef WAVE_ISOLATES
  if (wave_in) return NULL;
#endif
  return wave_get(bytes);
}
__attribute__((noinline)) static void *wave_longer(void *p, size_t old, size_t bytes) {
#ifdef WAVE_ISOLATES
  if (wave_in) return NULL;
#endif
  return wave_get_more(p, old, bytes);
}
/// How many numbers a loop from `a` up to `b` goes over.
#define WAVE_ROUNDS(a, b) ((a) < (b) ? (uint64_t)(b) - (uint64_t)(a) : 0)
/// Puts the bytes of `count` elements behind those that are there. It grows as if they came one by one.
static void wave_append(wave_list *v, const void *from, int64_t count, size_t size) {
  if (!count) return;
  int64_t cap = v->cap ? v->cap : 4;
  while (cap - v->len < count) cap *= 2;
  if (cap > v->cap) wave_move(v, cap, size);
  memcpy((uint8_t *)v->data + (size_t)v->len * size, from, (size_t)count * size);
  v->len += count;
}

/// Drops what owns nothing, where a function is asked for.
static void wave_nothing(void *p) { (void)p; }

// What may nest is freed by a loop, which takes neither a stack nor memory, however deep it goes. A block is looked through
// once: what is in it and cannot nest is dropped, and for each block that hangs in it a row is written to its start, over
// what was looked at already. A row is never longer than the box, list, map, pool or `dyn` that it is for, so it never
// reaches what still counts. Then the loop goes into the blocks of the rows, one after the other. The way back is written
// over the row for the block that it goes into.

/// How the blocks of one kind are looked through: it writes the rows and gives the place behind them.
typedef uint64_t *wave_sift(void *data, int64_t len, uint64_t *found);
/// How many words a row has. The last one holds this too, in its two lowest bits. For a `dyn` it points to the table that
/// says the rest, and for all that have a length it is how many elements the block has room for.
enum { BOX_ROW = 1, DYN_ROW, LIST_ROW };
typedef struct { wave_sift *look; size_t size; int64_t words; } wave_kind;
typedef struct { size_t size; wave_sift *look; } wave_dyn_kind;
/// The linker puts all of them together, so that the lowest bits of an address tell which one it is. They stand above the
/// 48 bits that an address has, and the three below it are free too.
#ifdef __APPLE__
#define WAVE_KIND __attribute__((section("__DATA,wave_kinds"), aligned(32), no_sanitize("address")))
#else
#define WAVE_KIND __attribute__((section("wave_kinds"), aligned(32), no_sanitize("address")))
#endif
static WAVE_KIND wave_kind wave_any_kind = {NULL, 0, DYN_ROW};
enum { LAST_ROW = 4 };
#define WAVE_ADDRESS(word) ((void *)(uintptr_t)((word) & 0xFFFFFFFFFFF8))
static inline uint64_t wave_kind_bits(const wave_kind *k) { return (uint64_t)((uintptr_t)k >> 5) << 48; }
static inline const wave_kind *wave_kind_of(uint64_t word) {
  uintptr_t near = (uintptr_t)&wave_any_kind;
  return (const wave_kind *)(near + (uintptr_t)((int64_t)(int16_t)((uint16_t)(word >> 48) - (uint16_t)(near >> 5)) * 32));
}
static inline uint64_t wave_row(const wave_kind *k, const void *p) {
  // A program with more than 32,768 of them would need another way.
  if (UNLIKELY(wave_kind_of(wave_kind_bits(k)) != k)) wave_trap(0, "this program has too many types that nest");
#ifdef WAVE_CHECKED
  if ((uintptr_t)p & ~(uintptr_t)0xFFFFFFFFFFF8) wave_trap(0, "a mistake in `wave`: an address does not fit into a row");
#endif
  return (uintptr_t)p | wave_kind_bits(k);
}
static inline uint64_t *wave_found_box(uint64_t *found, const wave_kind *k, const void *p) {
  *found = wave_row(k, p) | BOX_ROW;
  return found + BOX_ROW;
}
static inline uint64_t *wave_found_dyn(uint64_t *found, const void *self, const void *of) {
  found[0] = wave_row(&wave_any_kind, self), found[1] = (uintptr_t)of | DYN_ROW;
  return found + DYN_ROW;
}
static inline uint64_t *wave_found_list(uint64_t *found, const wave_kind *k, const void *data, int64_t len, int64_t cap) {
  found[0] = wave_row(k, data), found[1] = (uint64_t)len, found[2] = (uint64_t)cap << 2 | LIST_ROW;
  return found + LIST_ROW;
}

/// Where the row ends whose block the loop went into.
static inline const uint64_t *wave_behind_row(const uint64_t *in) { return in + (in[0] & 3 ? in[0] & 3 : in[1]); }
/// Frees a block, whose row ends before `row_end`. That of a box says nothing more, and nobody asks for its end.
static inline void wave_free_found(const wave_kind *kind, void *data, const uint64_t *row_end) {
  size_t bytes = kind->size;
  if (kind->words != BOX_ROW) bytes = kind->words == DYN_ROW ? ((const wave_dyn_kind *)WAVE_ADDRESS(row_end[-1]))->size : bytes * (size_t)(row_end[-1] >> 2);
  wave_put_back(data, bytes);
}
/// Frees the block of the only row in `own`, and all that hangs in it.
///
/// The first word of a block that was left has where it hangs, its kind, whether its last row was reached, and which word
/// is behind that row. This is 1 or 2, or else the second word says it, which then belongs to no row any more.
__attribute__((noinline)) static void wave_drop_deep(uint64_t *own) {
  uint64_t *in = own, back = 0, row = own[0] | LAST_ROW;
  const wave_kind *around = NULL;
  int64_t at = 0;
  while (true) {
    const wave_kind *kind = wave_kind_of(row);
    uint64_t *data = WAVE_ADDRESS(row);
    bool last = row & LAST_ROW;
    at += kind->words;
    wave_sift *look = kind->look;
    int64_t len = 1;
    if (kind->words == LIST_ROW) len = (int64_t)in[at - 2];
    else if (kind->words == DYN_ROW) look = ((const wave_dyn_kind *)WAVE_ADDRESS(in[at - 1]))->look;
    uint64_t *end = look(data, len, data);
    if (end != data) {
      if (last && in != own && (kind->words == BOX_ROW || around->words != BOX_ROW)) {
        // Nothing is left here, so the block that hangs in this one takes its place. A chain is freed from its beginning on,
        // and no block is fetched again on the way back. All that freeing one asks of its row is the last word, which a box
        // does not have.
        uint64_t *row_end = around->words == BOX_ROW ? NULL : (uint64_t *)wave_behind_row(WAVE_ADDRESS(back)), says = in[at - 1];
        wave_free_found(around, in, row_end);
        if (kind->words != BOX_ROW) row_end[-1] = says;
      } else {
        if (at > 2) in[1] = (uint64_t)at;
        in[0] = back | (last ? LAST_ROW : 0) | (uint64_t)(at > 2 ? 0 : at);
        back = (uintptr_t)in;
      }
      back = (uintptr_t)WAVE_ADDRESS(back) | wave_kind_bits(kind);
      in = data, around = kind, at = 0;
      if (end == data + 1) row = data[0] | LAST_ROW;
      else end[-(int64_t)(end[-1] & 3)] |= LAST_ROW, row = data[0];
      continue;
    }
    while (true) {
      wave_free_found(kind, data, in + at);
      if (!last) break;
      if (in == own) return;
      kind = around, data = in, in = WAVE_ADDRESS(back);
      back = in[0] & ~(uint64_t)7, last = in[0] & LAST_ROW, at = wave_behind_row(in) - in;
      around = wave_kind_of(back);
    }
    row = in[at];
  }
}

#define WAVE_LEAST(a, b) ((a) < (b) ? (a) : (b))

// ---- atomics

/// Lines of a cache are this wide or half of it. A struct that ends in PADDED - 1 unused bytes shares none with the next.
enum { PADDED = 128 };
/// The bits of a truth value, which C has no operation on.
#define WAVE_BITS(p) _Generic((p), bool *: (uint8_t *)(p), default: (p))
/// An atomic that this chip only has with a lock inside would hide that lock.
#define NO_LOCK(A) _Static_assert(__atomic_always_lock_free(sizeof(struct A), 0), "this chip has no such atomic without a lock");

// ---- numbers

#define WAVE_FIT(N, T) \
  static inline T fit_##N(big n, wave_at at) { \
    T r = (T)n; \
    if (UNLIKELY((big)r != n)) trap_one("", n, "", #N, at); \
    return r; \
  }

/// Overflow, division and shifts for one type. `U` is as wide as `T` and unsigned.
#define WAVE_INT(N, T, U, BITS, MIN) \
  WAVE_FIT(N, T) \
  static inline T add_##N(T a, T b, wave_at at) { T r; if (UNLIKELY(__builtin_add_overflow(a, b, &r))) trap_fit(a, "+", b, #N, at); return r; } \
  static inline T sub_##N(T a, T b, wave_at at) { T r; if (UNLIKELY(__builtin_sub_overflow(a, b, &r))) trap_fit(a, "-", b, #N, at); return r; } \
  static inline T mul_##N(T a, T b, wave_at at) { T r; if (UNLIKELY(__builtin_mul_overflow(a, b, &r))) trap_fit(a, "*", b, #N, at); return r; } \
  static inline T neg_##N(T a, wave_at at) { T r; if (UNLIKELY(__builtin_sub_overflow((T)0, a, &r))) trap_one("-(", a, ")", #N, at); return r; } \
  static inline bool try_add_##N(T a, T b, T *r) { return !__builtin_add_overflow(a, b, r); } \
  static inline bool try_sub_##N(T a, T b, T *r) { return !__builtin_sub_overflow(a, b, r); } \
  static inline bool try_mul_##N(T a, T b, T *r) { return !__builtin_mul_overflow(a, b, r); } \
  static inline T abs_##N(T a, wave_at at) { T r; if (a >= 0) return a; if (UNLIKELY(__builtin_sub_overflow((T)0, a, &r))) trap_one("abs(", a, ")", #N, at); return r; } \
  static inline T div_##N(T a, T b, wave_at at) { \
    if (UNLIKELY(b == 0)) trap_zero(a, "/", at); \
    if (UNLIKELY((MIN) < 0 && a == (MIN) && b == (T)-1)) trap_fit(a, "/", b, #N, at); \
    return (T)(a / b); \
  } \
  static inline T rem_##N(T a, T b, wave_at at) { \
    if (UNLIKELY(b == 0)) trap_zero(a, "%", at); \
    if (UNLIKELY((MIN) < 0 && a == (MIN) && b == (T)-1)) trap_fit(a, "%", b, #N, at); \
    return (T)(a % b); \
  } \
  static inline T shl_##N(big a, big b, wave_at at) { if (UNLIKELY(b < 0 || b >= BITS)) trap_shift(a, "<<", b, BITS, at); return (T)((ubig)a << (int)b); } \
  static inline T shr_##N(T a, big b, wave_at at) { if (UNLIKELY(b < 0 || b >= BITS)) trap_shift(a, ">>", b, BITS, at); return (T)(a >> (int)b); } \
  static inline T add_wrap_##N(big a, big b) { return (T)((U)a + (U)b); } \
  static inline T sub_wrap_##N(big a, big b) { return (T)((U)a - (U)b); } \
  static inline T mul_wrap_##N(big a, big b) { return (T)((uint64_t)a * (uint64_t)b); } \
  static inline T min_##N(T a, T b) { return b < a ? b : a; } \
  static inline T max_##N(T a, T b) { return b > a ? b : a; } \
  /* Both ends are exact as a double when the upper one is written as one past the largest number. */ \
  static inline T from_float_##N(double x, wave_at at) { \
    if (UNLIKELY(!(x == trunc(x) && x >= (double)(MIN) && x < 2.0 * (double)((U)1 << (BITS - ((MIN) < 0 ? 2 : 1)))))) wave_trap_whole(x, #N, at); \
    return (T)x; \
  }

COLD static void wave_trap_whole(double x, const char *type, wave_at at);

WAVE_INT(i8, int8_t, uint8_t, 8, INT8_MIN)
WAVE_INT(i16, int16_t, uint16_t, 16, INT16_MIN)
WAVE_INT(i32, int32_t, uint32_t, 32, INT32_MIN)
WAVE_INT(i64, int64_t, uint64_t, 64, INT64_MIN)
WAVE_INT(u8, uint8_t, uint8_t, 8, 0)
WAVE_INT(u16, uint16_t, uint16_t, 16, 0)
WAVE_INT(u32, uint32_t, uint32_t, 32, 0)
WAVE_INT(u64, uint64_t, uint64_t, 64, 0)

/// Whether `r` is not the whole sum or difference, in ways that Clang makes vector code of, as it does not of
/// `__builtin_add_overflow`. ARM has sums that stop at the edge of their type, and those differ from `r` exactly then.
/// x86 has them only up to 16 bits, and what is left is fastest by order, or for 64 signed bits by the signs.
#ifdef __aarch64__
#define WRAPS_ADD_order(a, b, r) (r != __builtin_elementwise_add_sat(a, b))
#define WRAPS_SUB_order(a, b, r) (r != __builtin_elementwise_sub_sat(a, b))
#define WRAPS_ADD_signs WRAPS_ADD_order
#define WRAPS_SUB_signs WRAPS_SUB_order
#else
#define WRAPS_ADD_order(a, b, r) ((b < 0) != (r < a))
#define WRAPS_SUB_order(a, b, r) ((b < 0) != (r > a))
#define WRAPS_ADD_signs(a, b, r) (((a ^ r) & (b ^ r)) < 0)
#define WRAPS_SUB_signs(a, b, r) (((a ^ b) & (a ^ r)) < 0)
#endif
/// For the first try at a loop, which src/emit/quick.rs writes: the sum wraps, and says so.
#define WAVE_SURE(N, T, U, W, BY) \
  static inline T sure_add_##N(T a, T b, bool *wrapped) { T r = (T)((U)a + (U)b); *wrapped |= WRAPS_ADD_##BY(a, b, r); return r; } \
  static inline T sure_sub_##N(T a, T b, bool *wrapped) { T r = (T)((U)a - (U)b); *wrapped |= WRAPS_SUB_##BY(a, b, r); return r; } \
  static inline T sure_mul_##N(T a, T b, bool *wrapped) { W w = (W)a * (W)b; *wrapped |= w != (W)(T)w; return (T)w; }
_Static_assert(sizeof(__builtin_elementwise_add_sat((int8_t)0, (int8_t)0)) == 1, "this Clang widens small numbers first");
WAVE_SURE(i8, int8_t, uint8_t, int32_t, order)
WAVE_SURE(i16, int16_t, uint16_t, int32_t, order)
WAVE_SURE(i32, int32_t, uint32_t, int64_t, order)
WAVE_SURE(i64, int64_t, uint64_t, big, signs)
WAVE_SURE(u8, uint8_t, uint8_t, uint32_t, order)
WAVE_SURE(u16, uint16_t, uint16_t, uint32_t, order)
WAVE_SURE(u32, uint32_t, uint32_t, uint64_t, order)
WAVE_SURE(u64, uint64_t, uint64_t, ubig, order)
static inline int64_t sure_add(int64_t a, int64_t b, bool *sure) { int64_t r; if (__builtin_add_overflow(a, b, &r)) *sure = false; return r; }
static inline int64_t sure_sub(int64_t a, int64_t b, bool *sure) { int64_t r; if (__builtin_sub_overflow(a, b, &r)) *sure = false; return r; }
static inline int64_t sure_mul(int64_t a, int64_t b, bool *sure) { int64_t r; if (__builtin_mul_overflow(a, b, &r)) *sure = false; return r; }
static inline void sure_in(int64_t i, int64_t len, bool *sure) { if ((uint64_t)i >= (uint64_t)len) *sure = false; }
/// Says at the end of a block whether every number was from -2^50 to 2^50 - 1, as `wave_adds` does.
static inline int64_t sure_small(int64_t n, uint64_t *bits) { *bits |= (uint64_t)n + (1ull << 50); return n; }
#define SURE_SMALL(bits) (!((bits) >> 51))
/// What a block of src/emit/quick.rs has changed, as it was. No two blocks need it at the same time on one thread.
static WAVE_OWN uint64_t wave_old[1024];
/// Whether a counter may still go 2^62 either way.
static inline bool sure_room(int64_t n) { return (uint64_t)n + (1ull << 62) < 1ull << 63; }

// Inside a contract clause. The smallest 128-bit number is out of reach of 64-bit operands except through products.
#define WIDE "128 bits"
static inline big add_big(big a, big b, wave_at at) { big r; if (UNLIKELY(__builtin_add_overflow(a, b, &r))) trap_fit(a, "+", b, WIDE, at); return r; }
static inline big sub_big(big a, big b, wave_at at) { big r; if (UNLIKELY(__builtin_sub_overflow(a, b, &r))) trap_fit(a, "-", b, WIDE, at); return r; }
static inline big mul_big(big a, big b, wave_at at) { big r; if (UNLIKELY(__builtin_mul_overflow(a, b, &r))) trap_fit(a, "*", b, WIDE, at); return r; }
static inline big neg_big(big a, wave_at at) { return sub_big(0, a, at); }
static inline big abs_big(big a, wave_at at) { return a < 0 ? neg_big(a, at) : a; }
static inline big div_big(big a, big b, wave_at at) { if (UNLIKELY(b == 0)) trap_zero(a, "/", at); return b == -1 ? neg_big(a, at) : a / b; }
/// `min` is the smallest number of the operands' own type: it has no remainder by -1, as outside a clause.
static inline big rem_big(big a, big b, big min, wave_at at) {
  if (UNLIKELY(b == 0)) trap_zero(a, "%", at);
  if (UNLIKELY(b == -1 && a == min && a < 0)) trap_fit(a, "%", b, WIDE, at);
  return b == -1 ? 0 : a % b;
}
static inline big shr_big(big a, big b, int bits, wave_at at) { if (UNLIKELY(b < 0 || b >= bits)) trap_shift(a, ">>", b, bits, at); return a >> (int)b; }
static inline big min_big(big a, big b) { return b < a ? b : a; }
static inline big max_big(big a, big b) { return b > a ? b : a; }

/// Every double has a place in this order, also a zero with a sign. What is not a number comes last, whatever its sign:
/// 0.0 / 0.0 has one on x86-64 and none on ARM64.
static inline int64_t wave_total(double x) {
  int64_t bits;
  if (x != x) return INT64_MAX;
  memcpy(&bits, &x, 8);
  return bits ^ (int64_t)((uint64_t)(bits >> 63) >> 1);
}
static inline double abs_f64(double x, wave_at at) { (void)at; return fabs(x); }
static inline float abs_f32(float x, wave_at at) { (void)at; return fabsf(x); }
#define WAVE_TRY(N, T) \
  static inline bool try_add_##N(T a, T b, T *r) { *r = a + b; return true; } \
  static inline bool try_sub_##N(T a, T b, T *r) { *r = a - b; return true; } \
  static inline bool try_mul_##N(T a, T b, T *r) { *r = a * b; return true; }
WAVE_TRY(f64, double)
WAVE_TRY(f32, float)
static inline double min_f64(double a, double b) { return wave_total(a) > wave_total(b) ? b : a; }
static inline double max_f64(double a, double b) { return wave_total(a) < wave_total(b) ? b : a; }
static inline float min_f32(float a, float b) { return wave_total(a) > wave_total(b) ? b : a; }
static inline float max_f32(float a, float b) { return wave_total(a) < wave_total(b) ? b : a; }

/// Fractions are added in eight lanes, so vectors give the same bits as the interpreter.
#define WAVE_LANES(T, LEN, TERM) \
  T lanes[8] = {0}; \
  int64_t whole = (LEN) & ~(int64_t)7; \
  for (int64_t i = 0; i < whole; i += 8) \
    for (int64_t k = 0; k < 8; k++) lanes[k] += TERM(i + k); \
  for (int64_t i = whole; i < (LEN); i++) lanes[i - whole] += TERM(i); \
  return ((lanes[0] + lanes[1]) + (lanes[2] + lanes[3])) + ((lanes[4] + lanes[5]) + (lanes[6] + lanes[7]));
#define WAVE_TERM_ONE(i) a[i]
#define WAVE_TERM_TWO(i) (a[i] * b[i])
static double sum_f64(const double *a, int64_t n) { WAVE_LANES(double, n, WAVE_TERM_ONE) }
static float sum_f32(const float *a, int64_t n) { WAVE_LANES(float, n, WAVE_TERM_ONE) }
static double dot_f64(const double *a, const double *b, int64_t n) { WAVE_LANES(double, n, WAVE_TERM_TWO) }
static float dot_f32(const float *a, const float *b, int64_t n) { WAVE_LANES(float, n, WAVE_TERM_TWO) }

/// Adds the numbers of a list to `t`, one by one.
#define WAVE_TOTAL(N, T) static T total_##N(T t, const T *v, int64_t n, wave_at at) { for (int64_t i = 0; i < n; i++) t = add_##N(t, v[i], at); return t; }
WAVE_TOTAL(i8, int8_t)
WAVE_TOTAL(i16, int16_t)
WAVE_TOTAL(i32, int32_t)
WAVE_TOTAL(u8, uint8_t)
WAVE_TOTAL(u16, uint16_t)
WAVE_TOTAL(u32, uint32_t)
WAVE_TOTAL(u64, uint64_t)
/// The numbers of C, whose sizes are up to the target.
#define WAVE_C_INT(N, T, U, MIN) typedef T N; WAVE_INT(N, T, U, (int)(sizeof(T) * 8), MIN) WAVE_TOTAL(N, T)
WAVE_C_INT(c_char, char, unsigned char, CHAR_MIN)
WAVE_C_INT(c_short, short, unsigned short, SHRT_MIN)
WAVE_C_INT(c_ushort, unsigned short, unsigned short, 0)
WAVE_C_INT(c_int, int, unsigned, INT_MIN)
WAVE_C_INT(c_uint, unsigned, unsigned, 0)
WAVE_C_INT(c_long, long, unsigned long, LONG_MIN)
WAVE_C_INT(c_ulong, unsigned long, unsigned long, 0)
WAVE_C_INT(c_longlong, long long, unsigned long long, LLONG_MIN)
WAVE_C_INT(c_ulonglong, unsigned long long, unsigned long long, 0)
WAVE_C_INT(c_size, size_t, size_t, 0)
/// Adds up `n` numbers, a multiple of 4 and at most 1,024, and says whether they are so small that no step of it can
/// overflow when it starts within 2^62. proofs/Blocks.lean shows that the limits below are right.
#if defined(__AARCH64EL__) && defined(__ARM_FEATURE_QRDMX) && !defined(WAVE_MEASURED)
/// Clang never picks `sqrdmlah`, which adds a size of four numbers in one step: twice the square of each upper half,
/// without its lower 32 bits. No size is below zero, and a sum of them that is full stays full.
static bool wave_adds(const int64_t *v, int64_t n, int64_t *out) {
  typedef uint64_t two __attribute__((vector_size(16)));
  typedef int32_t four __attribute__((vector_size(16)));
  two sum[8] = {0};
  four size[4] = {0};
  int64_t i = 0;
#define WAVE_ADD_FOUR(k) do { \
    two a, b; \
    memcpy(&a, v + i + 4 * (k), 16), memcpy(&b, v + i + 4 * (k) + 2, 16); \
    four upper = __builtin_shufflevector((four)a, (four)b, 1, 3, 5, 7); \
    sum[2 * (k)] += a, sum[2 * (k) + 1] += b; \
    __asm__("sqrdmlah %0.4s, %1.4s, %1.4s" : "+w"(size[k]) : "w"(upper)); \
  } while (0)
  for (; i + 16 <= n; i += 16) for (int k = 0; k < 4; k++) WAVE_ADD_FOUR(k);
  for (; i < n; i += 4) WAVE_ADD_FOUR(0);
  for (int k = 1; k < 8; k++) sum[0] += sum[k];
  for (int k = 1; k < 4; k++) size[0] = __builtin_elementwise_add_sat(size[0], size[k]);
  *out = (int64_t)(sum[0][0] + sum[0][1]);
  return (int64_t)size[0][0] + size[0][1] + size[0][2] + size[0][3] < (1 << 19) - 512;
}
#else
/// Clang turns this into vector code, and `wave facts` asks it how wide.
static bool wave_adds(const int64_t *v, int64_t n, int64_t *out) {
  // -2^52 .. 2^52 - 1 becomes 0 .. 2^53 - 1, which has no bit above the lowest 53. Any smaller number wraps round to at
  // least 2^63, and any larger one becomes at least 2^53, so each has such a bit, and an `or` loses none.
  uint64_t sum = 0, bits = 0;
  /* loop total_i64 */ for (int64_t i = 0; i < n; i++) sum += (uint64_t)v[i], bits |= (uint64_t)v[i] + (1ull << 52);
  *out = (int64_t)sum;
  return !(bits >> 53);
}
#endif
/// `total_i64`, with one check for each block. When it does not hold, the block runs again one by one, so a trap says the
/// same.
static int64_t total_i64(int64_t t, const int64_t *v, int64_t n, wave_at at) {
  while (n > 0) {
    int64_t len = n < 4 ? n : n < 1024 ? n & ~(int64_t)3 : 1024, sum;
    if (len >= 4 && wave_adds(v, len, &sum) && (uint64_t)t + (1ull << 62) < 1ull << 63) t += sum;
    else for (int64_t i = 0; i < len; i++) t = add_i64(t, v[i], at);
    v += len, n -= len;
  }
  return t;
}

// ---- match

/// What the last arm of a `match` asks. The checker made sure that it holds. A tested build looks.
#ifdef WAVE_CHECKED
#define last_arm(...) do { if (!(__VA_ARGS__)) wave_trap(0, "a mistake in `wave`: no arm of this `match` fits"); } while (0)
#else
#define last_arm(...) ((void)0)
#endif

// ---- indexes

static inline void index_in(int64_t i, int64_t len, wave_at at) { if (UNLIKELY((uint64_t)i >= (uint64_t)len)) trap_index("index ", i, "a length", len, at); }
/// For an index that `naturals` in emit.rs has shown to be zero or more: after `i < len`, Clang then drops the check. A
/// tested build looks.
static inline void index_natural(int64_t i, int64_t len, wave_at at) {
#ifdef WAVE_CHECKED
  if (i < 0) wave_trap(at, "a mistake in `wave`: this index was taken to be zero or more");
#endif
  __builtin_assume(i >= 0);
  index_in(i, len, at);
}
/// The block of a list, map or pool, as `wave_free` takes it. It starts at `data` in each of them, also in a `ringbuf` whose
/// first element lies elsewhere. Whoever frees a block or hands it over asks here.
#define ROOM(L) (L).data, (L).cap, sizeof *(L).data
/// Where the element with `i` before it is in a `ringbuf`: from `first` on, and from the start again after the last place.
#define RING(R, I) ring_place((R).first, (R).cap, I)
static inline int64_t ring_place(int64_t first, int64_t cap, int64_t i) { return i < cap - first ? first + i : i - (cap - first); }
/// Moves what lies behind the free places of a `ringbuf` in front of them, and so the last elements before the first ones.
/// Only for one that is dropped, where nobody asks for the order any more.
#define WAVE_FROM_START(R) do { \
    int64_t behind = (R)->cap - (R)->first, moved = (R)->len < behind ? (R)->len : behind; \
    if ((R)->first) memmove((R)->data + ((R)->len - moved), (R)->data + (R)->first, (size_t)moved * sizeof *(R)->data); \
  } while (0)
/// At the start of a turn, for a number that `behind` in emit.rs has shown to lie from `start` to `i`, the loop's own: it is
/// below `end` too. Then Clang drops the same checks for it. A tested build looks. Every number of every width is itself as a
/// `big`, which a number of a loop over `u64` is not as an `int64_t`.
static inline void wave_behind(big n, big start, big i, big end, wave_at at) {
#ifdef WAVE_CHECKED
  if (n < start || n > i) wave_trap(at, "a mistake in `wave`: this number was taken to stay behind the loop");
#endif
  __builtin_assume(n >= start && n < end);
  __builtin_assume(n - start < end);
}
/// The most elements of so many bytes that a list can have. No 64-bit chip has more than 2^57 addresses for a program, so this
/// is more than enough, and small enough that twice an index and one more is a number, or an index and a few. What C gives is
/// looked at where it comes in, so nobody else has to.
#define WAVE_MOST(SIZE) (((int64_t)1 << 62) / (int64_t)(SIZE))
/// The length of a list, said to Clang as what it can be. A tested build looks.
static INLINE inline int64_t wave_len(int64_t len, size_t size) {
#ifdef WAVE_CHECKED
  if (len < 0 || len > WAVE_MOST(size)) wave_trap(0, "a mistake in `wave`: no list has this length");
#endif
  __builtin_assume(len <= WAVE_MOST(size));
  return len;
}
/// The length of a text, where the bound that helps Clang is the lower one. For lists that one makes some loops slower.
static INLINE inline int64_t wave_text_len(int64_t len) {
#ifdef WAVE_CHECKED
  if (len < 0) wave_trap(0, "a mistake in `wave`: no text has this length");
#endif
  __builtin_assume(len >= 0);
  return len;
}
/// In a block whose condition shows, by `under` in emit.rs, that `n` lies from 0 to below `end`. A tested build looks.
static inline void wave_under(int64_t n, int64_t end, wave_at at) {
#ifdef WAVE_CHECKED
  if (n < 0 || n >= end) wave_trap(at, "a mistake in `wave`: this number was taken to be below the one it is compared with");
#endif
  __builtin_assume((uint64_t)n < (uint64_t)end);
}
static inline void index_wide(big i, int64_t len, wave_at at) { if (UNLIKELY(i < 0 || i >= len)) trap_index("index ", i, "a length", len, at); }
static inline void id_in(uint32_t i, int64_t len, wave_at at) { if (UNLIKELY(i >= len)) trap_index("id ", i, "a store", len, at); }
/// `n` is `b - a`. Where the program says `a..a + 8`, that it is not below zero needs no look.
static inline void range_in(big a, big b, big n, int64_t len, wave_at at) { if (UNLIKELY(a < 0 || n < 0 || b > len)) trap_range(a, b, len, at); }
static inline void same_len(int64_t a, int64_t b, wave_at at) { if (UNLIKELY(a != b)) wave_trap(at, "`dot` of lengths %lld and %lld", (long long)a, (long long)b); }
static inline bool wave_starts(str s, int64_t i) { return i == s.len || (s.data[i] & 0xc0) != 0x80; }
static str text_in(str s, big a, big b, big n, wave_at at) {
  range_in(a, b, n, s.len, at);
  if (UNLIKELY(!wave_starts(s, (int64_t)a) || !wave_starts(s, (int64_t)b))) trap_cut((int64_t)a, (int64_t)b, at);
  return (str){s.data + a, (int64_t)n};
}

// ---- text

static inline str str_of(string s) { return (str){s.data, s.len}; }
/// A view in the shape of a `string`. It owns nothing, so it is never dropped.
static inline string string_lent(str s) { return (string){(uint8_t *)s.data, s.len, 0}; }
static inline uint32_t load_4(const uint8_t *p) { uint32_t x; memcpy(&x, p, 4); return x; }
static inline uint64_t load_8(const uint8_t *p) { uint64_t x; memcpy(&x, p, 8); return x; }
/// Short texts, such as most keys of maps, are compared by two loads that may overlap, which saves a call.
static inline bool str_eq(str a, str b) {
  int64_t n = a.len;
  if (n != b.len) return false;
  if (n >= 4 && n < 8) return load_4(a.data) == load_4(b.data) && load_4(a.data + n - 4) == load_4(b.data + n - 4);
  if (n >= 8 && n <= 16) return load_8(a.data) == load_8(b.data) && load_8(a.data + n - 8) == load_8(b.data + n - 8);
  return memcmp(a.data, b.data, (size_t)n) == 0;
}
/// Up to 8 bytes of a text of `n` as one number, which is smaller for the text that comes first. Two loads may overlap: where
/// their bytes are the same in both texts, they decide nothing.
static inline uint64_t front_of(const uint8_t *p, int64_t n) {
  if (n >= 8) return __builtin_bswap64(load_8(p));
  if (n >= 4) return (uint64_t)__builtin_bswap32(load_4(p)) << 32 | __builtin_bswap32(load_4(p + n - 4));
  return n ? (uint64_t)p[0] << 16 | (uint64_t)p[n / 2] << 8 | p[n - 1] : 0;
}
/// The front nearly always decides, and that saves a call.
static inline int str_order(str a, str b) {
  int64_t n = a.len < b.len ? a.len : b.len;
  uint64_t x = front_of(a.data, n), y = front_of(b.data, n);
  if (x != y) return x < y ? -1 : 1;
  int by_bytes = n > 8 ? memcmp(a.data + 8, b.data + 8, (size_t)n - 8) : 0;
  return by_bytes ? (by_bytes > 0) - (by_bytes < 0) : (a.len > b.len) - (a.len < b.len);
}
/// Room for `more` bytes and the zero after them.
__attribute__((noinline)) static void string_grow(string *s, int64_t more) {
  int64_t cap = s->cap ? s->cap : 16;
  while (cap <= s->len + more) cap *= 2;
  uint8_t *data = s->cap ? wave_resize(s->data, s->cap, cap, 1) : wave_alloc(cap, 1);
  if (!s->cap && s->len) memcpy(data, s->data, (size_t)s->len);
  s->data = data;
  s->cap = cap;
}
/// Most pieces of a text are short. Two loads that may overlap copy them without a call.
static inline void copy_bytes(uint8_t *to, const uint8_t *from, int64_t n) {
  if (n > 16) memcpy(to, from, (size_t)n);
  else if (n >= 8) {
    uint64_t a = load_8(from), b = load_8(from + n - 8);
    memcpy(to, &a, 8), memcpy(to + n - 8, &b, 8);
  } else if (n >= 4) {
    uint32_t a = load_4(from), b = load_4(from + n - 4);
    memcpy(to, &a, 4), memcpy(to + n - 4, &b, 4);
  } else if (n >= 2) {
    uint16_t a, b;
    memcpy(&a, from, 2), memcpy(&b, from + n - 2, 2);
    memcpy(to, &a, 2), memcpy(to + n - 2, &b, 2);
  } else if (n) *to = *from;
}
/// For a text whose pieces are about to be added, so that it grows once.
static inline void string_room(string *s, int64_t about) { if (!s->cap) string_grow(s, about); }
static void string_add(string *s, const void *more, int64_t len) {
  if (len == 0) return;
  if (UNLIKELY(s->len + len >= s->cap)) string_grow(s, len);
  copy_bytes(s->data + s->len, more, len);
  s->len += len;
  s->data[s->len] = 0;
}
static const string string_empty = {wave_nowhere, 0, 0};
static inline void string_push(string *s, str more) { string_add(s, more.data, more.len); }
static string string_copy(str s) {
  string out = string_empty;
  if (!s.len) return out;
  out.cap = (int64_t)wave_rounded((size_t)s.len + 1);
  out.data = wave_alloc(out.cap, 1);
  copy_bytes(out.data, s.data, s.len);
  out.data[out.len = s.len] = 0;
  return out;
}
static inline void string_drop(string *s) { if (s->cap) wave_free(s->data, s->cap, 1); }
static void string_c(string *s, const char *text) { string_add(s, text, (int64_t)strlen(text)); }
/// With `slashes` the backslashes are doubled, so that a line end and the two characters `\n` differ.
static void string_flat(string *out, string s, bool slashes) {
  for (int64_t i = 0; i < s.len; i++) {
    if (s.data[i] == '\n') string_c(out, "\\n");
    else if (s.data[i] == '\\' && slashes) string_c(out, "\\\\");
    else string_add(out, (const char *)s.data + i, 1);
  }
}
/// Both sides of a comparison, written out where they differ and would look alike.
static void string_sides(string *out, string a, string b) {
  string x = string_empty, y = string_empty;
  string_flat(&x, a, false);
  string_flat(&y, b, false);
  bool alike = (a.len != b.len || memcmp(a.data, b.data, (size_t)a.len)) && x.len == y.len && !memcmp(x.data, y.data, (size_t)x.len);
  string left = a, right = b;
  if (alike) {
    left = right = string_empty;
    string_flat(&left, a, true);
    string_flat(&right, b, true);
  }
  string_add(out, (const char *)left.data, left.len);
  string_c(out, " and ");
  string_add(out, (const char *)right.data, right.len);
}
/// A zero byte would end the message, so it is told as `\0`, and of a message with one there are 4 KB at most: a trap is where
/// there may be no memory left to ask for.
COLD static void wave_trap_text(wave_at at, string message) {
  if (!memchr(message.data, 0, (size_t)message.len)) wave_trap(at, "%.*s", (int)WAVE_LEAST(message.len, INT_MAX), (const char *)message.data);
  char told[1 << 12];
  int n = 0;
  for (int64_t i = 0; i < message.len && n < (int)sizeof told - 1; i++) {
    if (!message.data[i]) told[n++] = '\\';
    told[n++] = message.data[i] ? (char)message.data[i] : '0';
  }
  wave_trap(at, "%.*s", n, told);
}

/// How many bytes the character has that begins here, or 0 where none does.
static inline int wave_character(const uint8_t *s, int64_t n) {
  uint8_t c = s[0];
  int more = c < 0x80 ? 0 : c >= 0xc2 && c < 0xe0 ? 1 : (c & 0xf0) == 0xe0 ? 2 : c >= 0xf0 && c < 0xf5 ? 3 : -1;
  if (more < 0 || more >= n) return 0;
  for (int k = 1; k <= more; k++) if ((s[k] & 0xc0) != 0x80) return 0;
  // Too long a form, half of a pair, or past the last character.
  if ((c == 0xe0 && s[1] < 0xa0) || (c == 0xed && s[1] >= 0xa0) || (c == 0xf0 && s[1] < 0x90) || (c == 0xf4 && s[1] >= 0x90)) return 0;
  return more + 1;
}
static bool wave_is_utf8(const uint8_t *s, int64_t n) {
  // Most text is ASCII, of which eight bytes are looked at together, and one is no call.
  for (int64_t i = 0, size; i < n; i += size) {
    uint64_t eight;
    if (n - i >= 8 && (memcpy(&eight, s + i, 8), !(eight & 0x8080808080808080))) size = 8;
    else if (!(size = s[i] < 0x80 ? 1 : wave_character(s + i, n - i))) return false;
  }
  return true;
}
/// Copies the text at `s`, which only C vouches for. Reads no byte behind its end, and at most one more than `limit`.
static bool string_from_c(const char *s, int64_t limit, string *out) {
  int64_t n = (int64_t)strnlen(s, (size_t)limit + 1);
  if (n > limit || !wave_is_utf8((const uint8_t *)s, n)) return false;
  *out = string_copy((str){(uint8_t *)s, n});
  return true;
}
static inline bool wave_space(uint8_t c) { return c == ' ' || (c >= '\t' && c <= '\r' && c != '\v'); }
static str str_trim(str s) {
  while (s.len && wave_space(s.data[0])) s.data++, s.len--;
  while (s.len && wave_space(s.data[s.len - 1])) s.len--;
  return s;
}
/// Takes the next word off the front, or says there is none.
static inline bool next_word(str *left, str *word) {
  while (left->len && wave_space(left->data[0])) left->data++, left->len--;
  if (!left->len) return false;
  int64_t n = 1;
  while (n < left->len && !wave_space(left->data[n])) n++;
  *word = (str){left->data, n};
  *left = (str){left->data + n, left->len - n};
  return true;
}
/// How common each byte is in texts and programs, from the rarest to the most common. Counted in the files of this repository.
static const uint8_t wave_common[256] = {
  0, 1, 2, 3, 4, 5, 6, 7, 8, 131, 245, 9, 10, 132, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
  255, 194, 236, 184, 169, 168, 212, 196, 243, 242, 204, 193, 240, 215, 235, 219, 221, 210, 202, 191, 206, 178, 203, 172, 179, 170, 231, 222, 197, 232, 218, 173,
  165, 205, 176, 195, 188, 211, 180, 171, 174, 192, 164, 177, 190, 181, 201, 200, 187, 163, 198, 208, 207, 175, 189, 183, 167, 166, 158, 217, 199, 216, 161, 229,
  213, 251, 223, 239, 244, 254, 241, 226, 237, 247, 182, 220, 246, 234, 252, 248, 233, 186, 249, 250, 253, 238, 224, 230, 214, 225, 185, 228, 209, 227, 156, 29,
  160, 30, 146, 31, 32, 33, 148, 34, 133, 144, 35, 36, 37, 38, 39, 40, 41, 42, 150, 139, 43, 44, 45, 149, 46, 152, 47, 48, 140, 141, 49, 137,
  50, 51, 52, 53, 54, 55, 159, 153, 134, 154, 56, 57, 147, 58, 59, 135, 142, 138, 60, 61, 62, 151, 63, 136, 64, 65, 66, 67, 145, 68, 69, 70,
  71, 72, 155, 157, 143, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
  100, 101, 162, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
};
/// Where `what` starts, or -1. Its two rarest bytes are looked for, a block at a time and at their distance.
static int64_t str_find(str s, str what) {
  enum { BLOCK = 64 };
  if (!what.len) return 0;
  if (what.len == 1) { const uint8_t *p = s.len ? memchr(s.data, what.data[0], (size_t)s.len) : 0; return p ? p - s.data : -1; }
  int64_t last = s.len - what.len, at = 0, a = 0, b = 1;
  // The first byte alone does if it is rare here, or if the text is short.
  for (int wrong = 0; at <= last && (wrong < 4 || last - at < BLOCK); at++, wrong++) {
    const uint8_t *p = memchr(s.data + at, what.data[0], (size_t)(last - at + 1));
    if (!p) return -1;
    at = p - s.data;
    if (memcmp(p, what.data, (size_t)what.len) == 0) return at;
  }
  if (last - at >= BLOCK) {
    if (wave_common[what.data[b]] < wave_common[what.data[a]]) a = 1, b = 0;
    for (int64_t i = 2; i < what.len && i < 256; i++) {
      if (wave_common[what.data[i]] < wave_common[what.data[a]]) b = a, a = i;
      else if (wave_common[what.data[i]] < wave_common[what.data[b]]) b = i;
    }
    uint8_t rare = what.data[a], next = what.data[b];
    for (; at + BLOCK <= last + 1; at += BLOCK) {
      const uint8_t *x = s.data + at + a, *y = s.data + at + b;
      uint8_t hit[BLOCK], any = 0;
      for (int i = 0; i < BLOCK; i++) hit[i] = (uint8_t)((x[i] == rare) & (y[i] == next)), any |= hit[i];
      if (!any) continue;
      for (int i = 0; i < BLOCK; i++) if (hit[i] && memcmp(s.data + at + i, what.data, (size_t)what.len) == 0) return at + i;
    }
  }
  for (; at <= last; at++) if (s.data[at] == what.data[0] && memcmp(s.data + at, what.data, (size_t)what.len) == 0) return at;
  return -1;
}
/// How text is cut. SPENT is a SPLIT that has given its last piece, which may be empty.
enum { WORDS, LINES, SPLIT, SPENT };
/// The rest of a text that is being cut.
typedef struct { str left, by; uint8_t cut; } pieces;
/// Takes the first `n` bytes off the front, and passes over `skip` more.
static inline str str_take(str *left, int64_t n, int64_t skip) {
  str piece = {left->data, n};
  *left = (str){left->data + n + skip, left->len - n - skip};
  return piece;
}
/// Takes the next piece off the front, or says there is none.
static inline bool next_piece(pieces *p, str *piece) {
  switch (p->cut) {
    case WORDS: return next_word(&p->left, piece);
    case LINES: {
      if (!p->left.len) return false;
      int64_t n = str_find(p->left, TEXT("\n"));
      *piece = str_take(&p->left, n < 0 ? p->left.len : n, n >= 0);
      if (n > 0 && piece->data[n - 1] == '\r') piece->len--;
      return true;
    }
    case SPLIT: {
      int64_t n = str_find(p->left, p->by);
      if (n < 0) p->cut = SPENT;
      *piece = n < 0 ? p->left : str_take(&p->left, n, p->by.len);
      return true;
    }
    default: return false;
  }
}
static string str_replace_all(str s, str old, str new) {
  string out = string_empty;
  for (int64_t n; (n = str_find(s, old)) >= 0;) {
    string_push(&out, str_take(&s, n, old.len));
    string_push(&out, new);
  }
  string_push(&out, s);
  return out;
}
static string str_join(const string *v, int64_t n, str between) {
  string out = string_empty;
  for (int64_t i = 0; i < n; i++) {
    if (i) string_push(&out, between);
    string_push(&out, str_of(v[i]));
  }
  return out;
}
static string str_repeat(str s, int64_t times) {
  string out = string_empty;
  if (times <= 0 || !s.len) return out;
  if (UNLIKELY(__builtin_mul_overflow(times, s.len, &out.cap) || __builtin_add_overflow(out.cap, 1, &out.cap))) wave_trap(0, "out of memory");
  out.data = wave_alloc(out.cap, 1);
  while (times--) string_push(&out, s);
  return out;
}
/// Turns the 26 letters from `first` on into the other case.
static string str_flip_case(str s, uint8_t first) {
  string out = string_copy(s);
  for (int64_t i = 0; i < out.len; i++) if ((uint8_t)(out.data[i] - first) < 26) out.data[i] ^= 0x20;
  return out;
}
static bool parse_i64(str s, int64_t *out) {
  bool negative = s.len && s.data[0] == '-';
  int64_t i = s.len && (negative || s.data[0] == '+'), n = 0;
  if (i == s.len) return false;
  for (; i < s.len; i++) {
    int digit = s.data[i] - '0';
    if (digit < 0 || digit > 9 || __builtin_mul_overflow(n, 10, &n) || __builtin_add_overflow(n, negative ? -digit : digit, &n)) return false;
  }
  *out = n;
  return true;
}

/// Takes a time that depends on the lengths alone. For all that Clang knows, the empty `asm` reads and changes `differ`, so
/// no round can be left out, and none can end the loop.
static bool wave_same_bytes(const uint8_t *a, int64_t n, const uint8_t *b, int64_t m) {
  if (n != m) return false;
  uint64_t differ = 0;
  int64_t i = 0;
  for (; n - i >= 8; i += 8) {
    uint64_t x, y;
    memcpy(&x, a + i, 8);
    memcpy(&y, b + i, 8);
    differ |= x ^ y;
    __asm__ volatile("" : "+r"(differ));
  }
  for (; i < n; i++) {
    differ |= a[i] ^ b[i];
    __asm__ volatile("" : "+r"(differ));
  }
  return !differ;
}
static inline bool str_starts_with(str s, str what) {
  return s.len >= what.len && (!what.len || memcmp(s.data, what.data, (size_t)what.len) == 0);
}
static inline bool str_ends_with(str s, str what) {
  return s.len >= what.len && str_starts_with((str){s.data + (s.len - what.len), what.len}, what);
}
/// Passes over a run of digits, and says whether there was one.
static inline bool wave_skip_digits(str s, int64_t *i) {
  int64_t start = *i;
  while (*i < s.len && s.data[*i] >= '0' && s.data[*i] <= '9') ++*i;
  return *i > start;
}
static inline void wave_skip_sign(str s, int64_t *i) {
  if (*i < s.len && (s.data[*i] == '-' || s.data[*i] == '+')) ++*i;
}
/// `strtod` alone would also read `inf`, hexadecimal and `.5`, and needs a zero after the text.
static bool parse_f64(str s, double *out) {
  int64_t i = 0;
  wave_skip_sign(s, &i);
  if (!wave_skip_digits(s, &i)) return false;
  if (i < s.len && s.data[i] == '.' && (++i, !wave_skip_digits(s, &i))) return false;
  if (i < s.len && (s.data[i] == 'e' || s.data[i] == 'E')) {
    ++i;
    wave_skip_sign(s, &i);
    if (!wave_skip_digits(s, &i)) return false;
  }
  if (i != s.len) return false;
  char small[64], *text = s.len < (int64_t)sizeof small ? small : wave_check(malloc((size_t)s.len + 1));
  memcpy(text, s.data, (size_t)s.len);
  text[s.len] = 0;
  double x = strtod(text, NULL);
  if (text != small) free(text);
  if (!isfinite(x)) return false;
  *out = x;
  return true;
}
static bool string_from_code(uint32_t c, string *out) {
  if (c > 0x10ffff || (c >= 0xd800 && c < 0xe000)) return false;
  uint8_t b[4];
  int64_t n = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  for (int64_t k = n - 1; k > 0; k--, c >>= 6) b[k] = 0x80 | (c & 0x3f);
  b[0] = (uint8_t)(n == 1 ? c : c | (0xf00u >> n & 0xff));
  *out = string_empty;
  string_add(out, b, n);
  return true;
}

// ---- show

static void show_big(string *out, big n) { string_c(out, DECIMAL(n)); }
/// A text that is a part of a value, in quotes. Nothing in it can end the text or the line, or change a terminal.
static void show_quoted(string *out, str s) {
  // The first and the last of each group beyond ASCII that is written by its number, as `text.is_unseen` has them.
  static const uint32_t unseen[] = {0x80, 0xa0, 0xad, 0xad, 0x34f, 0x34f, 0x61c, 0x61c, 0x115f, 0x1160, 0x1680, 0x1680,
    0x17b4, 0x17b5, 0x180b, 0x180f, 0x2000, 0x200f, 0x2028, 0x202f, 0x205f, 0x206f, 0x2800, 0x2800, 0x3000, 0x3000,
    0x3164, 0x3164, 0xfeff, 0xfeff, 0xffa0, 0xffa0, 0xfff0, 0xfffb, 0x1bca0, 0x1bca3, 0x1d173, 0x1d17a, 0xe0000, 0xe0fff};
  int64_t from = 0;
  string_c(out, "\"");
  for (int64_t at = 0, next; at < s.len; at = next) {
    uint32_t c = s.data[at];
    int more = c < 0xc0 ? 0 : c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
    if (more) c &= 0x3fu >> more;
    for (next = at + 1; more && next < s.len; more--) c = c << 6 | (s.data[next++] & 0x3f);
    bool odd = c < 0x20 || c == 0x7f || c == '"' || c == '\\';
    for (size_t i = 0; !odd && i < sizeof unseen / sizeof *unseen; i += 2) odd = c >= unseen[i] && c <= unseen[i + 1];
    if (!odd) continue;
    string_add(out, s.data + from, at - from);
    from = next;
    char number[16];
    if (c != '\n' && c != '\r' && c != '\t' && c != '"' && c != '\\') snprintf(number, sizeof number, "\\u{%02x}", (unsigned)c);
    else snprintf(number, sizeof number, "\\%c", c == '\n' ? 'n' : c == '\r' ? 'r' : c == '\t' ? 't' : (char)c);
    string_c(out, number);
  }
  string_add(out, s.data + from, s.len - from);
  string_c(out, "\"");
}
/// The eight digits of a number below 10^8, the first of them in the lowest byte: halves, then pairs, then single ones,
/// all at once.
static inline uint64_t wave_eight_digits(uint64_t n) {
  uint64_t halves = n / 10000 | n % 10000 << 32;
  uint64_t hundreds = halves * 10486 >> 20 & 0x7f0000007f, pairs = hundreds | (halves - 100 * hundreds) << 16;
  uint64_t tens = pairs * 103 >> 10 & 0x000f000f000f000f;
  return tens | (pairs - 10 * tens) << 8;
}
/// Adds the digits of a number below 10^8, all eight of them or without the zeros in front. They are written by one store: an
/// x86-64 processor waits when it reads at once what several stores wrote, and a text is often copied as soon as it is made.
static inline void show_eight(string *out, uint64_t n, bool all) {
  uint64_t digits = wave_eight_digits(n);
  int zeros = all ? 0 : digits ? __builtin_ctzll(digits) / 8 : 7;
  digits = (digits | 0x3030303030303030) >> 8 * zeros;
  if (UNLIKELY(out->len + 8 >= out->cap)) string_grow(out, 8);
  memcpy(out->data + out->len, &digits, 8);
  out->data[out->len += 8 - zeros] = 0;
}
__attribute__((noinline)) static void show_long(string *out, int64_t n) {
  enum { EIGHT = 100000000 };
  uint64_t left = n < 0 ? -(uint64_t)n : (uint64_t)n, high = left / EIGHT;
  if (n < 0) string_add(out, "-", 1);
  if (high >= EIGHT) show_eight(out, high / EIGHT, false);
  if (high) show_eight(out, high % EIGHT, high >= EIGHT);
  show_eight(out, left % EIGHT, high);
}
static inline void show_int(string *out, int64_t n) {
  if ((uint64_t)n < 100000000) show_eight(out, (uint64_t)n, false); else show_long(out, n);
}
static void show_bool(string *out, bool b) { string_c(out, b ? "true" : "false"); }

/// The fewest digits that read back as the same number, and where the point goes: 0.d1d2… times ten to `point`.
static int wave_shortest(double x, bool single, char digits[32], int *point) {
  char text[40], exact[60];
  int most = single ? 9 : 17;
  snprintf(exact, sizeof exact, "%.40e", x);
  for (int n = 1;; n++) {
    snprintf(text, sizeof text, "%.*e", n - 1, x);
    bool same = single ? strtof(text, 0) == (float)x : strtod(text, 0) == x;
    // The next text up is right in two cases: numbers lie closer together below a power of two, so it may hit where the
    // nearest one misses, and an exact tie goes up here while `printf` goes to the even digit.
    char *last = text + (n == 1 ? 0 : n);
    bool down = strncmp(text, exact, (size_t)(last - text) + 1) == 0;
    bool tie = exact[n + 1] == '5' && exact[n + 2 + strspn(exact + n + 2, "0")] == 'e';
    if (*last < '9' && (!same || (tie && down))) {
      ++*last;
      bool next = single ? strtof(text, 0) == (float)x : strtod(text, 0) == x;
      if (!next) --*last;
      same |= next;
    }
    if (!same && n < most) continue;
    int k = 0;
    for (char *p = text; *p != 'e'; p++) if (*p != '.') digits[k++] = *p;
    while (k > 1 && digits[k - 1] == '0') k--;
    *point = atoi(strchr(text, 'e') + 1) + 1;
    return k;
  }
}
/// As the interpreter prints it: with a point always, and an exponent for the very large and very small, unless `plain`.
static void wave_show_float(string *out, double x, bool single, bool plain) {
  if (isnan(x)) return string_c(out, "NaN");
  if (signbit(x)) string_c(out, "-"), x = -x;
  if (isinf(x)) return string_c(out, "inf");
  char digits[32] = "0";
  int point = 1, n = x == 0 ? 1 : wave_shortest(x, single, digits, &point);
  if (!plain && x != 0 && (x < (single ? (double)1e-4f : 1e-4) || x >= 1e16)) {
    string_add(out, digits, 1);
    if (n > 1) string_c(out, "."), string_add(out, digits + 1, n - 1);
    string_c(out, "e");
    return show_int(out, point - 1);
  }
  int before = point < 0 ? 0 : point < n ? point : n;
  if (point < 1) string_c(out, "0");
  string_add(out, digits, before);
  for (int i = n; i < point; i++) string_c(out, "0");
  if (before < n) string_c(out, ".");
  else if (!plain) string_c(out, ".0");
  for (int i = point; i < 0; i++) string_c(out, "0");
  string_add(out, digits + before, n - before);
}
static void show_f64(string *out, double x) { wave_show_float(out, x, false, false); }
static void show_f32(string *out, float x) { wave_show_float(out, x, true, false); }
COLD static void wave_trap_whole(double x, const char *type, wave_at at) {
  string shown = string_empty;
  wave_show_float(&shown, x, false, true);
  wave_trap(at, "%s is not a whole number that fits in `%s`; use `floor` or `round` first", (const char *)shown.data, type);
}

// ---- random numbers

/// The state of xoshiro256** 1.0 by David Blackman and Sebastiano Vigna. SPEC.md fixes every number.
typedef struct { uint64_t s[4]; } wave_repeatable;

/// Seeded by SplitMix64, as the authors of xoshiro advise.
static wave_repeatable wave_repeatable_of(uint64_t seed) {
  wave_repeatable r;
  for (int i = 0; i < 4; i++) {
    uint64_t z = seed += 0x9e3779b97f4a7c15u;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    z = (z ^ z >> 27) * 0x94d049bb133111ebu;
    r.s[i] = z ^ z >> 31;
  }
  return r;
}
static inline uint64_t wave_rotate(uint64_t x, int by) { return x << by | x >> (64 - by); }
static inline uint64_t wave_number(wave_repeatable *r) {
  uint64_t *s = r->s, number = wave_rotate(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0], s[3] ^= s[1], s[1] ^= s[2], s[0] ^= s[3], s[2] ^= t;
  s[3] = wave_rotate(s[3], 45);
  return number;
}

/// Where secret numbers come from on simulated time.
static struct { bool on; wave_repeatable from; } wave_played;
/// Eight bytes at a time, the lowest first, so that they are the same on every system.
static void wave_secret(uint8_t *to, int64_t len, wave_at at) {
  while (len > 0) {
    size_t part = len < (wave_played.on ? 8 : 256) ? (size_t)len : wave_played.on ? 8 : 256;
    if (wave_played.on) {
      uint64_t number = wave_number(&wave_played.from);
      for (size_t i = 0; i < part; i++) to[i] = (uint8_t)(number >> 8 * i);
    } else if (UNLIKELY(getentropy(to, part))) wave_trap(at, "the system has no random numbers");
    to += part, len -= (int64_t)part;
  }
}
/// The next number, or a secret one without `r`.
static inline uint64_t wave_number_of(wave_repeatable *r, wave_at at) {
  if (r) return wave_number(r);
  uint8_t bytes[8];
  uint64_t number = 0;
  wave_secret(bytes, 8, at);
  for (int i = 0; i < 8; i++) number |= (uint64_t)bytes[i] << 8 * i;
  return number;
}
/// Daniel Lemire's way: a number below `count`, each as likely as the others.
static inline uint64_t wave_below(wave_repeatable *r, uint64_t count, wave_at at) {
  ubig product = (ubig)wave_number_of(r, at) * count;
  if (UNLIKELY((uint64_t)product < count))
    for (uint64_t over = -count % count; (uint64_t)product < over;) product = (ubig)wave_number_of(r, at) * count;
  return (uint64_t)(product >> 64);
}
static inline uint64_t wave_count_in(int64_t from, int64_t to, wave_at at) {
  if (UNLIKELY(from >= to)) wave_trap(at, "no number is at least %lld and less than %lld", (long long)from, (long long)to);
  return (uint64_t)to - (uint64_t)from;
}

// ---- the environment

/// Whether a variable can have this name.
static bool wave_env_named(str name) { return name.len && !memchr(name.data, '=', (size_t)name.len) && !memchr(name.data, 0, (size_t)name.len); }
#ifdef WAVE_TESTS
/// What the test has made up, each as `NAME=value`, and the last one first. Its process ends with it.
static struct wave_made_up { struct wave_made_up *next; char text[]; } *wave_made_up;
static void wave_env_pretend(str name, str value, wave_at at) {
  if (!wave_env_named(name) || memchr(value.data, 0, (size_t)value.len)) wave_trap(at, "no system has such a variable: its name is not empty and has no `=`, and neither part has a zero byte");
  struct wave_made_up *m = wave_check(malloc(sizeof *m + (size_t)(name.len + value.len) + 2));
  m->next = wave_made_up;
  snprintf(m->text, (size_t)(name.len + value.len) + 2, "%.*s=%.*s", (int)name.len, (const char *)name.data, (int)value.len, (const char *)value.data);
  wave_made_up = m;
}
#endif
#ifndef WAVE_LIBRARY
extern char **environ;
#endif
/// The value is lent. Nothing changes the environment while a program runs.
static bool wave_env(str name, str *value) {
  if (!wave_env_named(name)) return false;
#ifdef WAVE_TESTS
  for (struct wave_made_up *m = wave_made_up; m; m = m->next) {
    const char *text = m->text;
#else
  for (char **e = environ; e && *e; e++) {
    const char *text = *e;
#endif
    if (strncmp(text, (const char *)name.data, (size_t)name.len) || text[name.len] != '=') continue;
    *value = (str){(const uint8_t *)text + name.len + 1, (int64_t)strlen(text + name.len + 1)};
    return true;
  }
  return false;
}

// ---- hashing

#ifndef WAVE_LIBRARY
static uint64_t wave_seed;
#define wave_seed_now() wave_seed
#endif
static inline uint64_t wave_mix(uint64_t h, uint64_t x) {
  ubig p = (ubig)(h ^ x ^ 0x9e3779b97f4a7c15u) * 0xd6e8feb86659fd93u;
  return (uint64_t)p ^ (uint64_t)(p >> 64);
}
static inline uint64_t hash_text(uint64_t h, str s) {
  int64_t n = s.len;
  const uint8_t *p = s.data;
  h = wave_mix(h, (uint64_t)n);
  for (; n >= 8; n -= 8, p += 8) h = wave_mix(h, load_8(p));
  // The rest in loads that may overlap. Every byte is in one of them.
  if (n >= 4) return wave_mix(h, (uint64_t)load_4(p) << 32 | load_4(p + n - 4));
  return n ? wave_mix(h, (uint64_t)p[0] << 16 | (uint64_t)p[n / 2] << 8 | p[n - 1]) : h;
}

// ---- lists

#define WAVE_VEC(V, T) \
  /* Room for `each` more elements in every round, but at least twice of what is there, or a loop in a loop would move the \
     list each time. Growing one by one never gives less. False where it got none. */ \
  static inline bool V##_ask(V *v, uint64_t rounds, int64_t each) { \
    if (rounds > MOST_AHEAD / sizeof(T) / (uint64_t)each) return false; \
    int64_t cap = v->len + (int64_t)rounds * each; \
    if (cap <= v->cap) return true; \
    if (cap < 2 * v->cap) cap = 2 * v->cap; \
    if (cap < 4) cap = 4; \
    T *data = v->cap ? wave_longer(v->data, (size_t)v->cap * sizeof(T), (size_t)cap * sizeof(T)) : wave_ahead((size_t)cap * sizeof(T)); \
    if (!data) return false; \
    v->data = data, v->cap = cap; \
    return true; \
  } \
  /* `sure` says that `V##_ask` got the room for it. */ \
  static inline void V##_put(V *v, T x, bool sure) { \
    if (!sure && UNLIKELY(v->len == v->cap)) v->data = wave_grown(v->data, v->cap, sizeof(T)), v->cap = v->cap ? 2 * v->cap : 4; \
    v->data[v->len++] = x; \
  } \
  static inline void V##_push(V *v, T x) { V##_put(v, x, false); } \
  static inline T V##_pop(V *v, wave_at at) { if (UNLIKELY(!v->len)) wave_trap(at, "`pop` on an empty vec"); return v->data[--v->len]; } \
  static void V##_insert_at(V *v, int64_t i, T x, wave_at at) { \
    if (UNLIKELY(i < 0 || i > v->len)) trap_index("index ", i, "a length", v->len, at); \
    if (v->len == v->cap) wave_grow((wave_list *)v, sizeof(T)); \
    memmove(v->data + i + 1, v->data + i, (size_t)(v->len++ - i) * sizeof(T)); \
    v->data[i] = x; \
  } \
  static T V##_remove_at(V *v, int64_t i, wave_at at) { \
    index_in(i, v->len, at); \
    T x = v->data[i]; \
    memmove(v->data + i, v->data + i + 1, (size_t)(--v->len - i) * sizeof(T)); \
    return x; \
  } \
  static inline uint32_t V##_add(V *v, T x, wave_at at) { if (UNLIKELY(v->len > UINT32_MAX)) wave_trap(at, "a store holds at most 4294967296 elements"); V##_push(v, x); return (uint32_t)(v->len - 1); }

#define WAVE_SWAP(T, v, i, j, at) do { \
    index_in(i, (v).len, at); \
    index_in(j, (v).len, at); \
    T x = (v).data[i]; \
    (v).data[i] = (v).data[j]; \
    (v).data[j] = x; \
  } while (0)

/// Takes the next piece off the front, or says there is none.
#define WAVE_NEXT_CHUNK(over, piece) ((over).left.len && ( \
    (piece).data = (over).left.data, \
    (piece).len = (over).left.len < (over).size ? (over).left.len : (over).size, \
    (over).left.data += (piece).len, \
    (over).left.len -= (piece).len, true))

/// Counts what is SAME, which looks at place AT, in numbers no wider than an element: then a vector holds as many of one
/// as of the other. No block has more places than the smallest of them can count.
#define WAVE_COUNT(T, TOTAL, LIST, SAME, AT) \
  for (int64_t AT = 0; AT < (LIST).len;) { \
    int64_t most = sizeof(T) == 1 ? 128 : 4096, end = (LIST).len - AT < most ? (LIST).len : AT + most; \
    __typeof__(_Generic((char (*)[sizeof(T)])0, char (*)[1]: (uint8_t)0, char (*)[2]: (uint16_t)0, char (*)[4]: (uint32_t)0, default: (uint64_t)0)) some = 0; \
    for (; AT < end; AT++) some += SAME; \
    TOTAL += some; \
  }

/// Finds the runs that are there, makes short ones longer, and merges neighbours in the order of powersort, so that what
/// is merged is of like size. `sorted_by` in the interpreter makes the same comparisons in the same order, since `less`
/// may be seen making them. A `less` that contradicts itself gives some order, but every element stays once: a merge
/// takes from both ends at once only as often as no side can run out, whatever it is told.
#define WAVE_SHORT_RUN 16
#define WAVE_SORT(NAME, T, F, LESS) \
  /* The run at the front, turned round if it falls. Equal elements never fall, so they keep their order. */ \
  static int64_t run_##NAME(T *v, int64_t n, F f, int64_t depth) { \
    if (n < 2) return n; \
    int64_t len = 2; \
    bool falls = LESS(f, depth, &v[1], &v[0]); \
    while (len < n && LESS(f, depth, &v[len], &v[len - 1]) == falls) len++; \
    if (falls) for (int64_t i = 0, j = len - 1; i < j; i++, j--) { T x = v[i]; v[i] = v[j]; v[j] = x; } \
    return len; \
  } \
  static void insert_##NAME(T *v, int64_t from, int64_t n, F f, int64_t depth) { \
    for (int64_t i = from; i < n; i++) { \
      T x = v[i]; \
      int64_t at = i; \
      for (; at > 0 && LESS(f, depth, &x, &v[at - 1]); at--) v[at] = v[at - 1]; \
      v[at] = x; \
    } \
  } \
  static void merge_##NAME(T *v, int64_t half, int64_t n, T *room, F f, int64_t depth) { \
    if (!LESS(f, depth, &v[half], &v[half - 1])) return; \
    memcpy(room, v, (size_t)n * sizeof(T)); \
    const T *a = room, *a_end = room + half, *b = a_end, *b_end = room + n; \
    T *to = v, *to_end = v + n; \
    for (int64_t each; (each = (a_end - a < b_end - b ? a_end - a : b_end - b) / 2);) \
      while (each--) { \
        bool later = LESS(f, depth, b, a); \
        *to++ = *(__builtin_unpredictable(later) ? b : a), b += later, a += !later; \
        bool sooner = LESS(f, depth, b_end - 1, a_end - 1); \
        *--to_end = *(__builtin_unpredictable(sooner) ? a_end - 1 : b_end - 1), a_end -= sooner, b_end -= !sooner; \
      } \
    while (a < a_end && b < b_end) { \
      bool later = LESS(f, depth, b, a); \
      *to++ = *(__builtin_unpredictable(later) ? b : a), b += later, a += !later; \
    } \
    memcpy(to, a, (size_t)(a_end - a) * sizeof(T)); \
    memcpy(to + (a_end - a), b, (size_t)(b_end - b) * sizeof(T)); \
  } \
  static void NAME(T *v, int64_t n, F f, int64_t depth) { \
    int64_t from = 0, len = run_##NAME(v, n, f, depth), least = n <= 20 ? n : WAVE_SHORT_RUN; \
    if (len < least) insert_##NAME(v, len, least, f, depth), len = least; \
    if (len == n) return; \
    T *room = wave_alloc(n, sizeof(T)); \
    /* Runs that wait to be merged, each with the level in a balanced tree at which its end lies. The levels rise. */ \
    int64_t waits[64]; \
    int levels[64], count = 0; \
    uint64_t scale = ((1ull << 62) + (uint64_t)n - 1) / (uint64_t)n; \
    for (int64_t end; (end = from + len) < n;) { \
      int64_t left = n - end, more = run_##NAME(v + end, left, f, depth); \
      least = left < WAVE_SHORT_RUN ? left : WAVE_SHORT_RUN; \
      if (more < least) insert_##NAME(v + end, more, least, f, depth), more = least; \
      int level = __builtin_clzll(scale * (uint64_t)(from + end) ^ scale * (uint64_t)(2 * end + more)); \
      for (; count && levels[count - 1] >= level; from = waits[count]) count--, merge_##NAME(v + waits[count], from - waits[count], end - waits[count], room, f, depth); \
      waits[count] = from, levels[count++] = level, from = end, len = more; \
    } \
    for (; count; from = waits[count]) count--, merge_##NAME(v + waits[count], from - waits[count], n - waits[count], room, f, depth); \
    wave_free(room, n, sizeof(T)); \
  }

/// By eight bits at a time from the lowest, what has a PLACE among the whole numbers of type U, where a sign is turned round
/// so that -1 is below 1. Bits that all have in common cost nothing. False for a short list, for which that is too much to
/// begin with.
#define WAVE_SORT_NUMBERS(NAME, T, U, PLACE) \
  static bool NAME(T *v, int64_t n) { \
    if (n < 400) return false; \
    int64_t rises = 1, falls = 1; \
    while (rises < n && PLACE(v[rises - 1]) <= PLACE(v[rises])) rises++; \
    if (rises == n) return true; \
    while (falls < n && PLACE(v[falls]) < PLACE(v[falls - 1])) falls++; \
    if (falls == n) { for (int64_t i = 0, j = n - 1; i < j; i++, j--) { T x = v[i]; v[i] = v[j]; v[j] = x; } return true; } \
    T *room = wave_alloc(n, sizeof(T)), *from = v, *to = room; \
    int64_t (*counts)[256] = wave_alloc(sizeof(U), sizeof *counts); \
    memset(counts, 0, sizeof(U) * sizeof *counts); \
    for (int64_t i = 0; i < n; i++) for (size_t d = 0; d < sizeof(U); d++) counts[d][(uint64_t)PLACE(v[i]) >> 8 * d & 255]++; \
    for (size_t d = 0; d < sizeof(U); d++) { \
      int64_t *next = counts[d], before = 0; \
      if (next[(uint64_t)PLACE(from[0]) >> 8 * d & 255] == n) continue; \
      for (int i = 0; i < 256; i++) { int64_t here = next[i]; next[i] = before, before += here; } \
      for (int64_t i = 0; i < n; i++) { T x = from[i]; to[next[(uint64_t)PLACE(x) >> 8 * d & 255]++] = x; } \
      T *swap = from; from = to; to = swap; \
    } \
    if (from != v) memcpy(v, from, (size_t)n * sizeof(T)); \
    wave_free(counts, sizeof(U), sizeof *counts), wave_free(room, n, sizeof(T)); \
    return true; \
  }

// ---- pools

typedef struct { uint32_t *data; int64_t len, cap; } wave_free_slots;

/// The lowest free slot is used first, so behaviour is the same on every run and in the interpreter.
static void wave_slot_freed(wave_free_slots *h, uint32_t slot) {
  if (h->len == h->cap) wave_grow((wave_list *)h, sizeof(uint32_t));
  int64_t i = h->len++;
  for (; i > 0 && h->data[(i - 1) / 2] > slot; i = (i - 1) / 2) h->data[i] = h->data[(i - 1) / 2];
  h->data[i] = slot;
}
static uint32_t wave_slot_taken(wave_free_slots *h) {
  uint32_t lowest = h->data[0], last = h->data[--h->len];
  int64_t i = 0;
  for (int64_t kid; (kid = 2 * i + 1) < h->len; i = kid) {
    if (kid + 1 < h->len && h->data[kid + 1] < h->data[kid]) kid++;
    if (h->data[kid] >= last) break;
    h->data[i] = h->data[kid];
  }
  h->data[i] = last;
  return lowest;
}

#define WAVE_POOL_TYPE(P) typedef struct P##_slot P##_slot; struct P { P##_slot *data; int64_t len, cap, live; wave_free_slots free; };
#define WAVE_POOL_SLOT(P, T) struct P##_slot { T value; uint32_t generation; bool live; };
#define WAVE_POOL(P, T) \
  static inline P P##_new(void) { return (P){.data = (void *)wave_nowhere, .free.data = (void *)wave_nowhere}; } \
  static inline bool P##_is_live(const P *p, handle h) { return h.index < p->len && p->data[h.index].generation == h.generation && p->data[h.index].live; } \
  static handle P##_add(P *p, T x, wave_at at) { \
    uint32_t i = (uint32_t)p->len; \
    if (p->free.len) i = wave_slot_taken(&p->free); \
    else { \
      if (UNLIKELY(p->len > UINT32_MAX)) wave_trap(at, "a pool holds at most 4294967296 elements"); \
      if (p->len == p->cap) wave_grow((wave_list *)p, sizeof(P##_slot)); \
      p->data[p->len++].generation = 0; \
    } \
    P##_slot *s = &p->data[i]; \
    s->value = x; \
    s->live = true; \
    p->live++; \
    return (handle){i, ++s->generation}; \
  } \
  static T P##_remove(P *p, handle h, wave_at at) { \
    if (UNLIKELY(!P##_is_live(p, h))) trap_stale(at); \
    P##_slot *s = &p->data[h.index]; \
    s->live = false; \
    p->live--; \
    /* A slot whose generation has run out is never used again. */ \
    if (s->generation < UINT32_MAX) wave_slot_freed(&p->free, h.index); \
    return s->value; \
  }

// ---- maps

/// `entry` counts from one; zero is an empty place. The top bit of a key's `hash` is set, so that no key has the zero that
/// a removed entry leaves here: a search then walks past it without a look at the entry, whose key is gone.
typedef struct { uint32_t hash, entry; } wave_place;

/// Entries stay in the order they came in, and `places` finds them by hash. A removed entry keeps its place until the next
/// `_rebuild`.
#define WAVE_MAP_TYPE(M) typedef struct M##_entry M##_entry; struct M { M##_entry *data; int64_t len, cap, live; wave_place *places; int64_t mask; };
#define WAVE_MAP_ENTRY(M, K, V) struct M##_entry { K key; V value; bool live; };
#define WAVE_MAP(M, K, V, HASH, EQ) \
  static inline M M##_new(void) { return (M){.data = (void *)wave_nowhere}; } \
  static inline uint32_t M##_hash(const K *key) { return (uint32_t)(HASH(wave_seed_now(), key) >> 32) | 1u << 31; } \
  /* The entry with this key, or -1. */ \
  static inline int64_t M##_find(const M *m, const K *key, uint32_t hash) { \
    if (!m->places) return -1; \
    for (int64_t p = hash & m->mask; m->places[p].entry; p = (p + 1) & m->mask) { \
      int64_t i = (int64_t)m->places[p].entry - 1; \
      if (m->places[p].hash == hash && EQ(&m->data[i].key, key)) return i; \
    } \
    return -1; \
  } \
  /* Entry `i`, found by `hash`, whose key and value the caller has taken. */ \
  static void M##_forget(M *m, uint32_t hash, int64_t i) { \
    int64_t p = hash & m->mask; \
    while (m->places[p].entry != (uint32_t)(i + 1)) p = (p + 1) & m->mask; \
    m->places[p].hash = 0; \
    m->data[i].live = false; \
    m->live--; \
  } \
  static void M##_place(M *m, uint32_t hash, int64_t i) { \
    int64_t p = hash & m->mask; \
    while (m->places[p].entry) p = (p + 1) & m->mask; \
    m->places[p] = (wave_place){hash, (uint32_t)(i + 1)}; \
  } \
  __attribute__((noinline)) static void M##_rebuild(M *m) { \
    int64_t cap = 4; \
    while (cap < 2 * m->live) cap *= 2; \
    if (UNLIKELY(cap > UINT32_MAX)) wave_trap(0, "a map holds at most 4294967295 entries"); \
    M##_entry *data = wave_alloc(cap, sizeof(M##_entry)); \
    int64_t n = 0; \
    for (int64_t i = 0; i < m->len; i++) if (m->data[i].live) data[n++] = m->data[i]; \
    if (m->cap) wave_free(m->data, m->cap, sizeof(M##_entry)), wave_free(m->places, 2 * m->cap, sizeof(wave_place)); \
    m->mask = 2 * cap - 1; \
    m->places = wave_alloc(2 * cap, sizeof(wave_place)); \
    memset(m->places, 0, (size_t)(2 * cap) * sizeof(wave_place)); \
    m->data = data; \
    m->len = n; \
    m->cap = cap; \
    for (int64_t i = 0; i < n; i++) M##_place(m, M##_hash(&data[i].key), i); \
  } \
  static M##_entry *M##_append(M *m, K key, V value, uint32_t hash) { \
    if (m->len == m->cap) M##_rebuild(m); \
    M##_entry *e = &m->data[m->len]; \
    *e = (M##_entry){key, value, true}; \
    M##_place(m, hash, m->len++); \
    m->live++; \
    return e; \
  }

// ---- terminal

#ifndef WAVE_AWAY
#define WAVE_HEARD ((void)0)
#endif

/// The system's number for why something that was printed did not arrive, for the first that did not. That nobody reads it
/// any more, or that there was no output from the start, is no such reason.
static _Atomic int wave_lost;
static void wave_lose(void) {
  int why = errno, none = 0;
  if (why != EPIPE && why != EBADF) atomic_compare_exchange_strong(&wave_lost, &none, why);
}
static void wave_flush(void) {
  if (UNLIKELY(fflush(stdout))) wave_lose();
}
#ifndef WAVE_TESTS
static void wave_say(FILE *to, str s) {
#ifdef WAVE_THREADS
  // The lines of two items do not mix.
  flockfile(to);
#endif
  bool said = fwrite(s.data, 1, (size_t)s.len, to) == (size_t)s.len && fputc('\n', to) != EOF;
  if (UNLIKELY(!said) && to == stdout) wave_lose();
#ifdef WAVE_THREADS
  funlockfile(to);
#endif
}
#endif
static void term_print(str s) {
  WAVE_HEARD;
#ifndef WAVE_TESTS
  wave_say(stdout, s);
#endif
}
/// A line is put together here from its pieces, with nothing else running from the first to the last, so that it takes no
/// memory of its own. The room is kept for the next line, unless this one was long.
static WAVE_OWN string wave_printed = {wave_nowhere, 0, 0};
#ifdef WAVE_LIBRARY
// Nothing tells that this thread ends.
enum { LONG_LINE = 0 };
#else
enum { LONG_LINE = 1 << 16 };
#endif
/// Frees what a thread keeps for itself.
static void wave_thread_over(void) { string_drop(&wave_printed), wave_printed = string_empty; }
#ifdef WAVE_SURVIVES
/// What the thread was about to print is lost with the rest.
COLD static void wave_goes_back(void) {
  wave_thread_over();
  _longjmp(wave_way_back->at, 1);
}
/// Objects that a trap left half changed, by their places. They are never freed, so nothing else is ever in one of these.
typedef struct wave_broken { struct wave_broken *next; const void *it; } wave_broken;
enum { BROKEN_ROWS = 1 << 10 };
static struct { _Atomic bool any; _Atomic(wave_broken *) rows[BROKEN_ROWS]; } wave_brokens;
static _Atomic(wave_broken *) *wave_broken_row(const void *it) { return &wave_brokens.rows[((uintptr_t)it >> 4) * UINT64_C(0x9E3779B97F4A7C15) >> 54]; }
__attribute__((noinline)) static bool wave_broken_is(const void *it) {
  for (wave_broken *b = atomic_load(wave_broken_row(it)); b; b = b->next) if (b->it == it) return true;
  return false;
}
#define WAVE_BROKEN(it) (UNLIKELY(atomic_load_explicit(&wave_brokens.any, memory_order_acquire)) && wave_broken_is(it))
__attribute__((cold, noinline)) static void wave_break(const void *it) {
  wave_broken *b = malloc(sizeof *b);
  // Without a note of it nothing would keep others away.
  if (!b) _Exit(TRAPPED);
  *b = (wave_broken){atomic_load(wave_broken_row(it)), it};
  while (!atomic_compare_exchange_weak(wave_broken_row(it), &b->next, b)) {}
  atomic_store(&wave_brokens.any, true);
}
#endif
static void term_print_line(void) {
  WAVE_HEARD;
#ifndef WAVE_TESTS
  string_add(&wave_printed, "\n", 1);
  if (UNLIKELY(fwrite(wave_printed.data, 1, (size_t)wave_printed.len, stdout) < (size_t)wave_printed.len)) wave_lose();
#endif
  wave_printed.len = 0;
  if (wave_printed.cap > LONG_LINE) wave_thread_over();
}
static void term_print_error(str s) {
  WAVE_HEARD;
#ifndef WAVE_TESTS
  wave_flush();
  wave_say(stderr, s);
#endif
}
static bool term_write(const uint8_t *data, int64_t len) {
  WAVE_HEARD;
#ifdef WAVE_TESTS
  return (void)data, (void)len, true;
#else
  // One call of `fwrite` is one step for other threads.
  if (UNLIKELY(fwrite(data, 1, (size_t)len, stdout) < (size_t)len)) wave_lose();
  return !ferror(stdout);
#endif
}
#ifndef WAVE_TESTS
/// What was read ahead of standard input. `term.read` and `term.read_line` both take from here, so neither loses anything of
/// the other. Whoever waits for more keeps the lock, so that no line is torn apart.
static struct { pthread_mutex_t lock; int64_t at, len; } wave_input = {.lock = PTHREAD_MUTEX_INITIALIZER};
/// By itself, since beside a lock that has a beginning it would lie in the file of every program.
static uint8_t wave_input_data[1 << 16];
/// Waits for more if nothing is left, and says how much there is by then. Nothing is the end, whatever ended it.
static int64_t wave_input_more(void) {
  while (wave_input.at == wave_input.len) {
    ssize_t n = read(0, wave_input_data, sizeof wave_input_data);
    // A signal may come in the middle, and that is not the end of the input.
    if (n < 0 && errno == EINTR) continue;
    wave_input.at = 0, wave_input.len = n > 0 ? n : 0;
    break;
  }
  return wave_input.len - wave_input.at;
}
/// Puts the next line, with its end if it has one, into `part`, which is for `free`.
static void wave_input_line(char **part, size_t *used) {
  bool ended = false;
  pthread_mutex_lock(&wave_input.lock);
  for (int64_t n; !ended && (n = wave_input_more());) {
    const uint8_t *from = wave_input_data + wave_input.at, *end = memchr(from, '\n', (size_t)n);
    if (end) n = end - from + 1, ended = true;
    char *more = realloc(*part, *used + (size_t)n);
    if (!more) free(*part), pthread_mutex_unlock(&wave_input.lock), wave_no_memory();
    *part = more;
    memcpy(*part + *used, from, (size_t)n);
    *used += (size_t)n, wave_input.at += n;
  }
  pthread_mutex_unlock(&wave_input.lock);
}
#endif
static bool term_read_line(string *out) {
  WAVE_HEARD;
#ifdef WAVE_TESTS
  return false;
#else
  wave_flush();
  char *part = 0;
  size_t used = 0;
  string line = string_empty;
  wave_input_line(&part, &used);
#ifdef WAVE_ISOLATES
  // `line` may not have room for it, and after a trap this frame is gone.
  if (wave_in) wave_in->foreign = part;
#endif
  if (used) string_add(&line, part, (int64_t)used);
  free(part);
#ifdef WAVE_ISOLATES
  if (wave_in) wave_in->foreign = NULL;
#endif
  bool ok = line.len && wave_is_utf8(line.data, line.len);
  while (ok && line.len && (line.data[line.len - 1] == '\n' || line.data[line.len - 1] == '\r')) line.len--;
  if (ok) *out = line;
  else string_drop(&line);
  return ok;
#endif
}
static void wave_dbg(string shown, wave_at at) {
  WAVE_HEARD;
  wave_flush();
  if (WAVE_PATH(at) != wave_file) fprintf(stderr, "%s:", WAVE_PATH(at));
  fprintf(stderr, "%u:%u: %.*s\n", WAVE_LINE(at), WAVE_COL(at), (int)shown.len, (const char *)shown.data);
}

// ---- the date

/// `clock.moment`. `nanos` counts forwards, also before 1970.
typedef struct { int64_t seconds, nanos; } wave_date;
/// Where simulated time is, for a program that has one: where a test has no tasks, it stands still.
#ifdef WAVE_TESTS
static uint64_t wave_stands;
static const uint64_t *wave_simulated = &wave_stands;
#else
static const uint64_t *wave_simulated;
#endif
/// What it was then. A test may say so, and the date goes on from there.
static struct { wave_date is; uint64_t at; } wave_pretended;
static wave_date wave_wall(void) {
  if (wave_simulated) {
    uint64_t nanos = *wave_simulated - wave_pretended.at + (uint64_t)wave_pretended.is.nanos;
    return (wave_date){wave_pretended.is.seconds + (int64_t)(nanos / 1000000000), (int64_t)(nanos % 1000000000)};
  }
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  return (wave_date){t.tv_sec, t.tv_nsec};
}
#ifdef WAVE_TESTS
static void wave_wall_pretend(wave_date m, wave_at at) {
  if (m.nanos < 0 || m.nanos >= 1000000000 || m.seconds < -(INT64_C(1) << 62) || m.seconds > INT64_C(1) << 62) wave_trap(at, "no clock shows this: `nanos` is from 0 to 999999999, and `seconds` within 2^62 of 1970");
  wave_pretended.is = m, wave_pretended.at = *wave_simulated;
}
#endif

// ---- files

/// Around what the runtime does for a task that may be in an isolate, and what brings in what came of it. See stay.h.
#ifdef WAVE_STAYS
#define WAVE_OUTSIDE(T) wave_step_out(T)
#define WAVE_INSIDE(T) wave_step_in(T)
/// It has this from now on, or no longer.
#define WAVE_HAS(T, ...) wave_thing_in(T, (wave_thing){__VA_ARGS__})
#define WAVE_HAD(T, ...) wave_thing_gone((T)->stay, (wave_thing){__VA_ARGS__})
#else
#define WAVE_HAS(T, ...) ((void)0)
#define WAVE_HAD(T, ...) ((void)0)
#define wave_file_read(T, WAS, IS) ((void)0)
#define WAVE_OUTSIDE(T) ((void)0)
#define WAVE_INSIDE(T) ((void)0)
#define wave_taken_in(T, TEXT) (TEXT)
#define wave_names_taken_in(T, NAMES) (NAMES)
#define wave_most_of(T, MOST) (MOST)
#define wave_most_was(MOST, WANTED) ((void)0)
#endif

// `open` reads the first bytes of a file. If that is all of it, nothing stays open. A `temp_file` is its bytes, which
// `persist` writes. These answer with an errno, with NO_CODE for a path that no system call was made for, or with NO_TEXT
// for a file that is none. Asked AT_ONCE they do only what the system has in memory, and WOULD_WAIT is for the rest.
enum { NO_CODE = -1, NO_TEXT = -2, WOULD_WAIT = -3 };
typedef enum { MAY_WAIT, AT_ONCE } wave_pace;
/// The variants of `fs_err` in `std.wave`, in order.
enum { NOT_FOUND, DENIED, EXISTS, NOT_A_DIRECTORY, IS_A_DIRECTORY, NOT_EMPTY, NOT_TEXT, IO_FAILED };
static uint8_t wave_fs_tag(int code) { return code == ENOENT ? NOT_FOUND : code == EACCES || code == EPERM ? DENIED : code == EEXIST ? EXISTS : code == ENOTDIR ? NOT_A_DIRECTORY : code == EISDIR ? IS_A_DIRECTORY : code == ENOTEMPTY ? NOT_EMPTY : code == NO_TEXT ? NOT_TEXT : IO_FAILED; }
#define FS_ERR(E, code) ((E){.tag = wave_fs_tag(code), .as.v7._0 = (code) == NO_CODE ? 0 : (code)})

/// A file that is read. `next` was read ahead, and `at` bytes of it were given out. The system has given `taken` bytes. `fd` is
/// open as long as there may be `more`, and in a program that calls `read_at` until the file is closed.
typedef struct { string next; int64_t at, taken; int fd; bool more; } wave_source;

/// Where `file_more` goes on: where the last read ended, or after `taken` bytes.
typedef enum { WHERE_IT_WAS, AT_A_PLACE } wave_from;

/// The variants of `fs.entry_kind` in `std.wave`, in order.
enum { REGULAR, DIRECTORY, SYMLINK, SPECIAL };
typedef struct { uint8_t kind; int64_t size; wave_date changed; } wave_facts;
typedef struct { string name; uint8_t kind; } wave_name;
typedef struct { wave_name *data; int64_t len, cap; } wave_names;
WAVE_VEC(wave_names, wave_name)
static inline bool name_before(char f, int64_t depth, const wave_name *a, const wave_name *b) {
  int order = str_order(str_of(a->name), str_of(b->name));
  return order < 0 || (order == 0 && a->kind < b->kind);
}
WAVE_SORT(sort_names, wave_name, char, name_before)
/// Sorts what was found, and leaves each name in once: a directory that changes while it is read may give one twice.
static void names_settle(wave_names *names) {
  sort_names(names->data, names->len, 0, 0);
  int64_t kept = 0;
  for (int64_t i = 0; i < names->len; i++) {
    if (kept && str_eq(str_of(names->data[kept - 1].name), str_of(names->data[i].name))) string_drop(&names->data[i].name);
    else names->data[kept++] = names->data[i];
  }
  names->len = kept;
}

/// The name that a program sees: each byte that is part of no character is written as a zero byte and two digits.
static string name_shown(str bytes) {
  string out = string_empty;
  while (bytes.len) {
    int size = wave_character(bytes.data, bytes.len);
    if (size) string_push(&out, str_take(&bytes, size, 0));
    else string_add(&out, (char[]){0, "0123456789abcdef"[*bytes.data >> 4], "0123456789abcdef"[*bytes.data & 15]}, 3), str_take(&bytes, 1, 0);
  }
  return out;
}
static int name_digit(uint8_t c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
/// The bytes of a path that a program gives. False if `name_shown` would not write them in the same way, so that nothing has
/// two spellings and no spelling hides a `/`, a `.` or a zero.
static bool path_bytes(str path, string *out) {
  if (!memchr(path.data, 0, (size_t)path.len)) return *out = string_copy(path), true;
  *out = string_empty;
  for (int64_t i = 0; i < path.len; i++) {
    uint8_t c = path.data[i];
    if (!c) {
      if (i + 2 >= path.len) return string_drop(out), false;
      c = (uint8_t)(name_digit(path.data[i + 1]) * 16 | name_digit(path.data[i + 2])), i += 2;
    }
    string_add(out, &c, 1);
  }
  string shown = name_shown(str_of(*out));
  bool same = str_eq(str_of(shown), path);
  string_drop(&shown);
  if (!same) string_drop(out);
  return same;
}
/// Takes the slashes at the end away, and says whether there were some. Systems disagree whether a link before them is followed.
static bool path_unslashed(string *path) {
  int64_t before = path->len;
  while (path->len > 1 && path->data[path->len - 1] == '/') path->data[--path->len] = 0;
  return path->len < before;
}

/// What is behind the last `/`.
static str path_last(str path) {
  int64_t from = path.len;
  while (from && path.data[from - 1] != '/') from--;
  return (str){path.data + from, path.len - from};
}
/// Whether each part of `name` names something directly inside the folder it is looked up in.
static bool goes_down(str name) {
  for (int64_t at = 0; at <= name.len;) {
    const uint8_t *part = name.data + at, *end = memchr(part, '/', (size_t)(name.len - at));
    int64_t n = end ? end - part : name.len - at;
    if (!n || (part[0] == '.' && (n == 1 || (n == 2 && part[1] == '.')))) return false;
    at += n + 1;
  }
  return true;
}

/// So much `open` reads ahead.
enum { FIRST_BYTES = 1 << 16 };
#ifdef WAVE_TESTS
/// A file or a folder of a test. `src/interp/disk.rs` has the same. A folder has others from `first` on. What was removed is in
/// none, and stays for whoever has it open.
typedef struct wave_node { string name, bytes; uint8_t kind; wave_date changed; struct wave_node *in, *first, *next; } wave_node;
typedef struct { wave_node **data; int64_t len, cap; } wave_nodes;
WAVE_VEC(wave_nodes, wave_node *)
/// All that there ever were: at first the root, `/tmp` and the folder that the program stands in.
static wave_nodes wave_disk;
enum { THE_ROOT, THE_TMP, THE_HOME };

/// Puts it at a place where nothing is.
static void node_hang(wave_node *n, wave_node *in, str name) {
  string own = string_copy(name);
  string_drop(&n->name);
  n->name = own, n->in = in, n->next = in->first, in->first = n, in->changed = wave_wall();
}
/// Takes it out of its folder.
static void node_take(wave_node *n) {
  wave_node **at = &n->in->first;
  while (*at != n) at = &(*at)->next;
  *at = n->next, n->in->changed = wave_wall(), n->next = NULL, n->in = NULL;
}
static wave_node *node_new(uint8_t kind) {
  wave_node *n = wave_alloc(1, sizeof *n);
  *n = (wave_node){.kind = kind, .changed = wave_wall()};
  wave_nodes_push(&wave_disk, n);
  return n;
}
static void disk_begin(void) {
  wave_node *root = node_new(DIRECTORY);
  root->in = root;
  for (int i = THE_TMP; i <= THE_HOME; i++) node_hang(node_new(DIRECTORY), root, i == THE_TMP ? (str){(const uint8_t *)"tmp", 3} : (str){(const uint8_t *)"home", 4});
  for (int i = 0; i <= THE_HOME; i++) wave_disk.data[i]->changed = (wave_date){0};
}
/// What a path leads to, or an errno. A last part that names something has its place, also where nothing is: `name` in the
/// folder `in`.
static int node_at(str path, wave_node **out, wave_node **in, str *name) {
  if (!wave_disk.len) disk_begin();
  *in = NULL;
  if (!path.len) return ENOENT;
  wave_node *at = wave_disk.data[*path.data == '/' ? THE_ROOT : THE_HOME];
  for (bool more = true; more;) {
    const uint8_t *end = memchr(path.data, '/', (size_t)path.len);
    more = end;
    str part = str_take(&path, more ? end - path.data : path.len, more);
    *in = NULL;
    if (!at) return ENOENT;
    if (at->kind != DIRECTORY) return ENOTDIR;
    if (!at->in) return ENOENT;
    if (!part.len || (part.len == 1 && *part.data == '.')) continue;
    if (part.len == 2 && part.data[0] == '.' && part.data[1] == '.') { at = at->in; continue; }
    *in = at, *name = part;
    for (at = at->first; at && !str_eq(str_of(at->name), part);) at = at->next;
  }
  *out = at;
  return at ? 0 : ENOENT;
}
static int node_find(str path, wave_node **out) { return node_at(path, out, &(wave_node *){0}, &(str){0}); }

static void file_stop(wave_source *f) { f->more = false; }
static void file_end(wave_source *f) { f->more = false; }
/// What was put behind the end meanwhile is found, as in a system.
static int file_more(wave_source *f, string *out, int64_t most, wave_from from, wave_pace pace) {
  (void)pace, (void)from;
  if (!f->more) return 0;
  str bytes = str_of(wave_disk.data[f->fd]->bytes);
  int64_t left = bytes.len > f->taken ? bytes.len - f->taken : 0, wants = most - out->len, n = left < wants ? left : wants;
  string_add(out, bytes.data + f->taken, n);
  f->taken += n, f->more = n == wants;
  return 0;
}
static int node_open(str path, wave_source *out) {
  wave_node *n;
  int code = node_find(path, &n);
  if (code || n->kind == DIRECTORY) return code ? code : EISDIR;
  *out = (wave_source){.next = string_empty, .more = true};
  while (wave_disk.data[out->fd] != n) out->fd++;
  return file_more(out, &out->next, FIRST_BYTES, WHERE_IT_WAS, MAY_WAIT);
}
static int file_open(str path, wave_source *out, wave_pace pace) {
  (void)pace;
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = node_open(str_of(name), out);
  string_drop(&name);
  return code;
}
static int file_open_under(str root, str name, wave_source *out, wave_pace pace) {
  (void)pace;
  string top, parts;
  if (!path_bytes(name, &parts)) return EPERM;
  int code = !goes_down(str_of(parts)) ? EPERM : !path_bytes(root, &top) ? NO_CODE : 0;
  if (code) return string_drop(&parts), code;
  wave_node *n;
  code = node_find(str_of(top), &n);
  if (!code && n->kind != DIRECTORY) code = ENOTDIR;
  string_c(&top, "/");
  string_push(&top, str_of(parts));
  if (!code) code = node_open(str_of(top), out), code = code == EISDIR ? EPERM : code;
  string_drop(&top);
  string_drop(&parts);
  return code;
}
/// The names on the way from the root to what the path leads to. A test has no links.
static int disk_real_path(const string *name, string *out, wave_pace pace) {
  (void)pace;
  wave_node *n;
  int code = node_find(str_of(*name), &n);
  if (code) return code;
  for (; n != wave_disk.data[THE_ROOT]; n = n->in) {
    string longer = string_empty;
    string_c(&longer, "/");
    string_push(&longer, str_of(n->name));
    string_push(&longer, str_of(*out));
    string_drop(out);
    *out = longer;
  }
  if (!out->len) string_c(out, "/");
  return 0;
}
static int disk_look(const string *name, bool follow, wave_facts *out, wave_pace pace) {
  (void)follow, (void)pace;
  wave_node *n;
  int code = node_find(str_of(*name), &n);
  if (!code) *out = (wave_facts){n->kind, n->bytes.len, n->changed};
  return code;
}
static int disk_put(const string *name, str bytes) {
  wave_node *old = NULL, *in, *new;
  str last;
  int code = node_at(str_of(*name), &old, &in, &last);
  if (!in) return code;
  if (old && old->kind == DIRECTORY) return EISDIR;
  if (old) node_take(old);
  new = node_new(REGULAR);
  new->bytes = string_copy(bytes);
  return node_hang(new, in, last), 0;
}
static int disk_make(const string *name) {
  wave_node *old, *in;
  str last;
  int code = node_at(str_of(*name), &old, &in, &last);
  if (!code) return EEXIST;
  return in ? node_hang(node_new(DIRECTORY), in, last), 0 : code;
}
static int disk_remove(const string *name) {
  wave_node *n;
  int code = node_find(str_of(*name), &n);
  if (!code) code = n->kind == DIRECTORY ? EISDIR : (node_take(n), 0);
  return code;
}
static int disk_remove_directory(const string *name) {
  wave_node *n;
  int code = node_find(str_of(*name), &n);
  if (!code) code = n->kind != DIRECTORY ? ENOTDIR : n->first ? ENOTEMPTY : (node_take(n), 0);
  return code;
}
/// Both names end in what names something.
static int disk_rename(const string *from, const string *to) {
  wave_node *n, *old = NULL, *in;
  str last;
  int code = node_find(str_of(*from), &n);
  if (code) return code;
  code = node_at(str_of(*to), &old, &in, &last);
  if (!in) return code;
  if (n == old) return 0;
  for (wave_node *at = in; at; at = at == at->in ? NULL : at->in) if (at == n) return EINVAL;
  if (old && old->kind != n->kind) return n->kind == DIRECTORY ? ENOTDIR : EISDIR;
  if (old && old->first) return ENOTEMPTY;
  if (old) node_take(old);
  node_take(n);
  return node_hang(n, in, last), 0;
}
static int disk_open_append(const string *name, int *fd) {
  wave_node *n = NULL, *in;
  str last;
  int code = node_at(str_of(*name), &n, &in, &last);
  if (code && !in) return code;
  if (!code && n->kind == DIRECTORY) return EISDIR;
  if (code) node_hang(n = node_new(REGULAR), in, last);
  for (*fd = 0; wave_disk.data[*fd] != n;) ++*fd;
  return 0;
}
static int append_write(int fd, str bytes) {
  wave_node *n = wave_disk.data[fd];
  string_push(&n->bytes, bytes);
  if (bytes.len) n->changed = wave_wall();
  return 0;
}
static void append_close(int fd) { (void)fd; }
static int dir_read(str path, wave_names *out, wave_pace pace) {
  (void)pace;
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  wave_node *n;
  int code = node_find(str_of(name), &n);
  if (!code && n->kind != DIRECTORY) code = ENOTDIR;
  string_drop(&name);
  if (code) return code;
  for (n = n->first; n; n = n->next) wave_names_push(out, (wave_name){name_shown(str_of(n->name)), n->kind});
  names_settle(out);
  return 0;
}
static void wave_forget_files(void) {
  for (int64_t i = 0; i < wave_disk.len; i++) {
    wave_node *n = wave_disk.data[i];
    string_drop(&n->name);
    string_drop(&n->bytes);
    wave_free(n, 1, sizeof *n);
  }
  if (wave_disk.cap) wave_free(wave_disk.data, wave_disk.cap, sizeof *wave_disk.data);
  wave_disk = (wave_nodes){0};
}
#else
static void wave_forget_files(void) {}
/// macOS refuses to read more at once than an `int` counts.
enum { ONE_READ = 1 << 30 };
#ifdef __linux__
#include <linux/openat2.h>
#include <sys/syscall.h>
#include <sys/uio.h>
/// The system says whether something is in memory. An old one does not know the question, and some containers forbid it.
static atomic_bool wave_can_ask = true;
static int open_at_once(int at, const uint8_t *name, int flags) {
  if (!atomic_load_explicit(&wave_can_ask, memory_order_relaxed)) return errno = WOULD_WAIT, -1;
  struct open_how how = {.flags = (uint64_t)flags, .resolve = RESOLVE_CACHED};
  int fd = (int)syscall(SYS_openat2, at, name, &how, sizeof how);
  if (fd >= 0 || errno == ENOENT) return fd;
  if (errno == ENOSYS || errno == EINVAL || errno == EPERM) atomic_store_explicit(&wave_can_ask, false, memory_order_relaxed);
  return errno = WOULD_WAIT, -1;
}
static ssize_t read_at_once(int fd, uint8_t *to, size_t most, int64_t from) {
  // RWF_NOWAIT, which glibc only names under _GNU_SOURCE. A place of -1 is that of the file itself.
  return syscall(SYS_preadv2, fd, &(struct iovec){to, most}, 1, (long)from, from < 0 ? -1L : 0L, 8);
}
/// O_PATH, which needs _GNU_SOURCE as well.
enum { ONLY_THE_NAME = 010000000 };
#else
static int open_at_once(int at, const uint8_t *name, int flags) { return (void)at, (void)name, (void)flags, errno = WOULD_WAIT, -1; }
static ssize_t read_at_once(int fd, uint8_t *to, size_t most, int64_t from) { return (void)fd, (void)to, (void)most, (void)from, -1; }
enum { ONLY_THE_NAME = 0 };
#endif
/// There is no more to read.
static void file_stop(wave_source *f) {
#ifndef WAVE_READS_AT
  if (f->more) close(f->fd);
#endif
  f->more = false;
}
/// Nobody will use it again. Only what was opened may be given to it.
static void file_end(wave_source *f) {
#ifdef WAVE_READS_AT
  close(f->fd);
#endif
  file_stop(f);
}
/// So much is copied AT_ONCE at most, since other tasks stand still meanwhile.
enum { SHORT_COPY = 1 << 18 };
/// Waits until what was opened with O_NONBLOCK has something to read or has ended, and lets it wait by itself from then on.
/// For a pipe that takes a writer, as `open` would. But macOS loses the end of a pipe whose writer writes and goes while
/// `open` still waits for one, and then `read` never returns.
static void file_until_ready(int fd) {
  int flags = fcntl(fd, F_GETFL);
  if (flags & O_NONBLOCK) fcntl(fd, F_SETFL, flags & ~O_NONBLOCK);
  while (poll(&(struct pollfd){fd, POLLIN, 0}, 1, -1) < 0 && errno == EINTR);
}
/// Reads until `out` has `most` bytes or the file ends. There, and when it fails, nothing stays open. After WOULD_WAIT the
/// same call goes on where this one stopped.
static int file_more(wave_source *f, string *out, int64_t most, wave_from from, wave_pace pace) {
  int code = 0;
  // What the system says about its length saves copies. It may be wrong by now, and is zero for a pipe.
  struct stat own;
  bool regular = !fstat(f->fd, &own) && S_ISREG(own.st_mode);
  // Systems disagree about places far behind the end.
  if (from == AT_A_PLACE && regular && f->taken >= own.st_size) return 0;
  int64_t about = regular ? own.st_size - f->taken + 1 : 0;
  // Zero is for what is no regular file as well, and that may wait although the system says nothing of it.
  if (pace == AT_ONCE && (about < 1 || WAVE_LEAST(about, most - out->len) > SHORT_COPY)) return WOULD_WAIT;
  if (!regular && f->more && from == WHERE_IT_WAS && pace == MAY_WAIT) file_until_ready(f->fd);
  while (f->more && out->len < most) {
    int64_t room = out->cap ? out->cap - 1 - out->len : 0;
    if (!room) {
      int64_t least = out->len > FIRST_BYTES ? out->len : FIRST_BYTES;
      if (about < 1) about = least;
      room = about < most - out->len ? about : most - out->len;
      about = 0;
      int64_t cap = (int64_t)wave_rounded((size_t)(out->len + room + 1));
      out->data = out->cap ? wave_resize(out->data, out->cap, cap, 1) : wave_alloc(cap, 1);
      out->cap = cap;
    }
    if (room > most - out->len) room = most - out->len;
    size_t part = (size_t)(room < ONE_READ ? room : ONE_READ);
    uint8_t *to = out->data + out->len;
    ssize_t n = pace == AT_ONCE ? read_at_once(f->fd, to, part, from == AT_A_PLACE ? f->taken : -1) : from == AT_A_PLACE ? pread(f->fd, to, part, f->taken) : read(f->fd, to, part);
    if (n > 0) out->len += n, f->taken += n;
    // It gave all that it says it has, and less than was asked for, so one read more would only say that it is at its end.
    if (n == 0 || (n > 0 && regular && f->taken == own.st_size && (size_t)n < part)) file_stop(f);
    else if (n > 0) continue;
    // Whatever is wrong, a helper finds it again.
    else if (pace == AT_ONCE) { code = WOULD_WAIT; break; }
    else if (errno != EINTR) code = errno, file_stop(f);
  }
  if (out->cap) out->data[out->len] = 0;
  return code;
}
/// Takes over `fd`, unless `code` says why there is none.
static int file_begin(int fd, int code, wave_source *out, wave_pace pace) {
  *out = (wave_source){.next = string_empty, .fd = fd, .more = fd >= 0};
  if (!code) code = file_more(out, &out->next, FIRST_BYTES, WHERE_IT_WAS, pace);
  if (code && code != WOULD_WAIT && fd >= 0) file_end(out), string_drop(&out->next);
  return code;
}
/// Below the open folder `at`. A signal may end the wait for a disk far away. Another program may hold a lease on a file, as
/// Samba does. Then Linux asks for it back, 45 s at most, and says EAGAIN to O_NONBLOCK until it has it. An `open` that waits
/// would do so for ever if somebody put a pipe there meanwhile.
static int file_at(int at, const uint8_t *name, int flags, wave_pace pace) {
  int fd;
  if (pace == AT_ONCE) return open_at_once(at, name, flags);
  do fd = openat(at, (const char *)name, flags, 0666);
  while (fd < 0 && (errno == EINTR || (errno == EAGAIN && !usleep(1000))));
  return fd;
}
static int file_open(str path, wave_source *out, wave_pace pace) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  // A pipe without a writer is waited for in `file_more`.
  int fd = file_at(AT_FDCWD, name.data, O_RDONLY | O_CLOEXEC | O_NONBLOCK, pace), code = fd < 0 ? errno : 0;
  string_drop(&name);
  return file_begin(fd, code, out, pace);
}
/// Each part is opened inside the folder that is open already, and no link is followed, so whoever renames or replaces
/// something meanwhile changes what is found below `root` and never leads out of it. `src/interp/under.rs` does the same.
static int file_open_under(str root, str name, wave_source *out, wave_pace pace) {
  string top, parts;
  if (!path_bytes(name, &parts)) return EPERM;
  int refused = !goes_down(str_of(parts)) ? EPERM : !path_bytes(root, &top) ? NO_CODE : 0;
  if (refused) return string_drop(&parts), refused;
  // O_NONBLOCK: a pipe would wait for its writer. It changes nothing for a regular file.
  const int flags = O_RDONLY | O_NONBLOCK | O_NOCTTY | O_CLOEXEC;
  int fd = file_at(AT_FDCWD, top.data, flags | O_DIRECTORY, pace), code = fd < 0 ? errno : 0;
  for (char *part = (char *)parts.data; part && !code;) {
    char *end = strchr(part, '/'), to;
    if (end) *end = 0;
    int next = file_at(fd, (uint8_t *)part, flags | O_NOFOLLOW | (end ? O_DIRECTORY : 0), pace);
    code = next < 0 ? errno : 0;
    // A link, for which systems have different numbers, and what cannot be opened by name, such as a socket.
    if (code == ELOOP || code == ENXIO || code == EOPNOTSUPP || (code && code != WOULD_WAIT && readlinkat(fd, part, &to, 1) >= 0)) code = EPERM;
    close(fd);
    fd = next;
    part = end ? end + 1 : 0;
  }
  struct stat own;
  if (!code && fstat(fd, &own)) code = errno;
  if (!code && !S_ISREG(own.st_mode)) code = EPERM;
  string_drop(&top);
  string_drop(&parts);
  return file_begin(fd, code, out, pace);
}
#ifdef __APPLE__
#define WAVE_CHANGED(own) (own).st_mtimespec
#else
#define WAVE_CHANGED(own) (own).st_mtim
#endif
static int disk_look(const string *name, bool follow, wave_facts *out, wave_pace pace) {
  struct stat own;
  int fd = pace == AT_ONCE ? file_at(AT_FDCWD, name->data, ONLY_THE_NAME | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW), pace) : -1;
  int code = (pace == AT_ONCE ? fd < 0 || fstat(fd, &own) : (follow ? stat : lstat)((const char *)name->data, &own)) ? errno : 0;
  if (fd >= 0) close(fd);
  if (code) return code;
  uint8_t kind = S_ISREG(own.st_mode) ? REGULAR : S_ISDIR(own.st_mode) ? DIRECTORY : S_ISLNK(own.st_mode) ? SYMLINK : SPECIAL;
  *out = (wave_facts){kind, kind == REGULAR ? own.st_size : 0, {WAVE_CHANGED(own).tv_sec, WAVE_CHANGED(own).tv_nsec}};
  return 0;
}
static int disk_real_path(const string *name, string *out, wave_pace pace) {
  // Each part may be a link, and the system does not say what of that it has in memory.
  if (pace == AT_ONCE) return WOULD_WAIT;
  char *found = realpath((const char *)name->data, NULL);
  if (!found) return errno;
  *out = string_copy((str){(const uint8_t *)found, (int64_t)strlen(found)});
  free(found);
  return 0;
}
static int disk_make(const string *name) { return mkdir((const char *)name->data, 0777) ? errno : 0; }
static int disk_remove(const string *name) { return unlink((const char *)name->data) ? errno : 0; }
static int disk_remove_directory(const string *name) { return rmdir((const char *)name->data) ? errno : 0; }
static int disk_rename(const string *from, const string *to) { return rename((const char *)from->data, (const char *)to->data) ? errno : 0; }
static int disk_open_append(const string *name, int *fd) {
  *fd = file_at(AT_FDCWD, name->data, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, MAY_WAIT);
  return *fd < 0 ? errno : 0;
}
static int append_write(int fd, str bytes) {
  while (bytes.len) {
    ssize_t n = write(fd, bytes.data, (size_t)(bytes.len < ONE_READ ? bytes.len : ONE_READ));
    if (n >= 0) bytes.data += n, bytes.len -= n;
    else if (errno != EINTR) return errno;
  }
  return 0;
}
static void append_close(int fd) { close(fd); }
static int dir_read(str path, wave_names *out, wave_pace pace) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int fd = file_at(AT_FDCWD, name.data, O_RDONLY | O_DIRECTORY | O_CLOEXEC, pace);
  DIR *dir = fd < 0 ? NULL : fdopendir(fd);
  int code = dir ? 0 : errno;
  if (!dir && fd >= 0) close(fd);
  string_drop(&name);
  while (!code) {
    errno = 0;
    struct dirent *e = readdir(dir);
    if (!e) { code = errno; break; }
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    uint8_t kind = e->d_type;
    struct stat own;
    // Some file systems keep no kinds, and then the entry may be gone before it is asked for its own.
    if (kind == DT_UNKNOWN) {
      if (!fstatat(dirfd(dir), e->d_name, &own, AT_SYMLINK_NOFOLLOW)) kind = IFTODT(own.st_mode);
      else if (errno == ENOENT) continue;
      else { code = errno; break; }
    }
    str text = {(const uint8_t *)e->d_name, (int64_t)strlen(e->d_name)};
    wave_names_push(out, (wave_name){name_shown(text), kind == DT_REG ? REGULAR : kind == DT_DIR ? DIRECTORY : kind == DT_LNK ? SYMLINK : SPECIAL});
  }
  if (dir) closedir(dir);
  if (!code) return names_settle(out), 0;
  for (int64_t i = 0; i < out->len; i++) string_drop(&out->data[i].name);
  out->len = 0;
  return code;
}
static _Atomic uint32_t wave_beside;
/// Opens a new file in the folder of `name`, under a name that nobody else has.
static int file_beside(str name, mode_t mode, string *out) {
  for (;;) {
    char own[64];
    snprintf(own, sizeof own, ".wave-%lld-%u", (long long)getpid(), atomic_fetch_add(&wave_beside, 1));
    *out = string_copy((str){name.data, name.len - path_last(name).len});
    string_c(out, own);
    int fd;
    do fd = openat(AT_FDCWD, (const char *)out->data, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, mode);
    while (fd < 0 && errno == EINTR);
    // Another program may have had this number, and left it there when it was killed.
    if (fd >= 0 || errno != EEXIST) return fd;
    string_drop(out);
  }
}
/// Where the links end that begin at `name`, also if nothing is there yet.
static int path_followed(string *name) {
  char to[PATH_MAX];
  for (int links = 0;; links++) {
    ssize_t n = readlink((const char *)name->data, to, sizeof to);
    // No link, or nothing there, or a folder that is shut: whoever goes on hears of it.
    if (n < 0) return 0;
    // As many as Linux follows.
    if (links == 40) return ELOOP;
    if (n == sizeof to) return ENAMETOOLONG;
    str own = str_of(*name);
    string next = string_copy((str){own.data, *to == '/' ? 0 : own.len - path_last(own).len});
    string_add(&next, to, n);
    string_drop(name), *name = next;
  }
}
/// Who may do what with the new file: as with the old one, or as with any new file of this program if there was none. The
/// system tells the latter only by making one, since asking for the mask changes it for all threads.
static int file_mode(const string *name, int fd, bool was, const struct stat *old) {
  struct stat own;
  mode_t mode;
  if (was) {
    // Whoever may do so keeps the owner, and otherwise perhaps the group.
    if (fchown(fd, old->st_uid, old->st_gid) && fchown(fd, (uid_t)-1, old->st_gid)) {}
    if (fstat(fd, &own)) return errno;
    mode = old->st_mode & 0777;
    // The rights of a group are for its members, who now count among all others, and the other way round.
    if (own.st_uid != old->st_uid || own.st_gid != old->st_gid) {
      mode_t both = mode & mode >> 3 & 7;
      mode = (mode & 0700) | both << 3 | both;
    }
  } else {
    string beside;
    int any = file_beside(str_of(*name), 0666, &beside), code = any < 0 || fstat(any, &own) ? errno : 0;
    if (any >= 0) close(any), disk_remove(&beside);
    string_drop(&beside);
    if (code) return code;
    mode = own.st_mode & 0777;
  }
  return fchmod(fd, mode) ? errno : 0;
}
/// Written beside the target and renamed, so nobody ever sees half a file. Until then only its owner may read it.
static int disk_put(const string *name, str bytes) {
  struct stat old;
  string target = string_copy(str_of(*name)), beside;
  int code = path_followed(&target);
  bool was = !code && !lstat((const char *)target.data, &old);
  if (!code && was && S_ISDIR(old.st_mode)) code = EISDIR;
  if (!code) {
    int fd = file_beside(str_of(target), 0600, &beside);
    code = fd < 0 ? errno : append_write(fd, bytes);
    if (!code) code = file_mode(&target, fd, was, &old);
    if (fd >= 0) close(fd);
    if (!code) code = disk_rename(&beside, &target);
    if (code && fd >= 0) disk_remove(&beside);
    string_drop(&beside);
  }
  string_drop(&target);
  return code;
}
#endif

// What systems see differently is settled here, before and after one is asked. `src/interp/files.rs` does the same.

static bool path_names(const string *path) { return goes_down(path_last(str_of(*path))); }
static int file_facts(str path, bool follow, wave_facts *out, wave_pace pace) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = disk_look(&name, follow, out, pace);
  string_drop(&name);
  return code;
}
static int file_real_path(str path, string *out, wave_pace pace) {
  *out = string_empty;
  string name, found = string_empty;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = disk_real_path(&name, &found, pace);
  // Systems disagree what a slash at the end asks of what is there.
  if (!code && name.data[name.len - 1] == '/') {
    wave_facts own;
    code = disk_look(&name, true, &own, MAY_WAIT);
    if (!code && own.kind != DIRECTORY) code = ENOTDIR;
  }
  if (!code) *out = name_shown(str_of(found));
  string_drop(&found);
  string_drop(&name);
  return code;
}
static int file_size(str path, int64_t *out, wave_pace pace) {
  wave_facts own;
  int code = file_facts(path, true, &own, pace);
  if (!code) *out = own.size, code = own.kind == REGULAR ? 0 : own.kind == DIRECTORY ? EISDIR : EINVAL;
  return code;
}
/// Zero if a folder is there, and no link to one.
static int path_is_folder(const string *name) {
  wave_facts own;
  int code = disk_look(name, false, &own, MAY_WAIT);
  return code ? code : own.kind == DIRECTORY ? 0 : ENOTDIR;
}
/// Why nothing but a folder can be at a path that names nothing, or had a slash at its end.
static int path_no_file(const string *name) {
  int code = path_is_folder(name);
  return code ? code : EISDIR;
}
static int file_write(str path, str bytes) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = path_names(&name) ? disk_put(&name, bytes) : path_no_file(&name);
  string_drop(&name);
  return code;
}
static int append_open(str path, int *fd) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = path_names(&name) ? disk_open_append(&name, fd) : path_no_file(&name);
  string_drop(&name);
  return code;
}
static int directory_make(str path) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  path_unslashed(&name);
  int code = disk_make(&name);
  string_drop(&name);
  return code;
}
static int file_remove(str path) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  int code = path_unslashed(&name) ? path_is_folder(&name) : 0;
  if (!code) code = disk_remove(&name);
  // macOS says of a folder that it is not permitted.
  if (code == EPERM && !path_is_folder(&name)) code = EISDIR;
  string_drop(&name);
  return code;
}
static int directory_remove(str path) {
  string name;
  if (!path_bytes(path, &name)) return NO_CODE;
  bool slashed = path_unslashed(&name);
  int code = name.len && !path_names(&name) ? EINVAL : slashed ? path_is_folder(&name) : 0;
  if (!code) code = disk_remove_directory(&name);
  string_drop(&name);
  // A system may say either of the two.
  return code == EEXIST ? ENOTEMPTY : code;
}
static int file_rename(str path, str new_path) {
  string from, to;
  if (!path_bytes(path, &from)) return NO_CODE;
  if (!path_bytes(new_path, &to)) return string_drop(&from), NO_CODE;
  bool from_slashed = path_unslashed(&from), to_slashed = path_unslashed(&to);
  int code = (from.len && !path_names(&from)) || (to.len && !path_names(&to)) ? EINVAL : from_slashed || to_slashed ? path_is_folder(&from) : 0;
  if (code == ENOTDIR && !from_slashed) code = path_no_file(&to);
  if (!code) {
    code = disk_rename(&from, &to);
    // Linux says the same of a file that is to replace the folder it is in.
    if (code == EEXIST || code == ENOTEMPTY) code = path_is_folder(&from) ? EISDIR : ENOTEMPTY;
  }
  string_drop(&from);
  string_drop(&to);
  return code;
}
#ifndef WAVE_TESTS
/// Takes the lock of what was read ahead, and says how much there is, up to `most`. Negative, and without the lock, where it
/// would have to wait.
static int64_t wave_input_some(int64_t most, wave_pace pace) {
  if (pace == AT_ONCE) {
    // Whoever has the lock may wait with it.
    if (pthread_mutex_trylock(&wave_input.lock)) return -1;
    if (wave_input.at == wave_input.len) return pthread_mutex_unlock(&wave_input.lock), -1;
  } else pthread_mutex_lock(&wave_input.lock);
  int64_t n = wave_input_more();
  return n < most ? n : most;
}
#endif
/// What standard input has, up to `most` bytes. Waits until there is something, and nothing says that it has ended.
static int term_read(int64_t most, string *out, wave_pace pace) {
  WAVE_HEARD;
  *out = string_empty;
#ifdef WAVE_TESTS
  (void)most, (void)pace;
#else
  if (pace == MAY_WAIT) wave_flush();
  int64_t n = wave_input_some(most, pace);
  if (n < 0) return WOULD_WAIT;
  pthread_mutex_unlock(&wave_input.lock);
  if (!n) return 0;
  // There may be no memory, and a trap gives no lock back. So nothing is taken yet, and somebody else may be first.
  string room = string_empty;
  string_room(&room, n);
  n = wave_input_some(n, pace);
  if (n < 0) return string_drop(&room), WOULD_WAIT;
  string_add(&room, wave_input_data + wave_input.at, n);
  wave_input.at += n;
  pthread_mutex_unlock(&wave_input.lock);
  if (n) *out = room; else string_drop(&room);
#endif
  return 0;
}
/// Whether what was read ahead is less than `most` bytes, and more may come.
static bool file_waits(const wave_source *f, int64_t most) { return f->more && f->next.len - f->at < most; }
/// The next `most` bytes, or fewer where the file ends.
static int file_next(wave_source *f, int64_t most, string *out, wave_pace pace) {
  int64_t left = f->next.len - f->at, n = left < most ? left : most;
  if (!f->at && n == left) *out = f->next, f->next = string_empty;
  else *out = string_copy((str){f->next.data + f->at, n}), f->at += n;
  if (f->at == f->next.len) string_drop(&f->next), f->next = string_empty, f->at = 0;
  int code = file_waits(f, most - out->len) ? file_more(f, out, most, WHERE_IT_WAS, pace) : 0;
  if (code && code != WOULD_WAIT) string_drop(out);
  return code;
}
/// Leaves alone where the next read goes on, so several tasks may do this with one file.
static int file_read_at(const wave_source *f, int64_t place, int64_t most, string *out, wave_pace pace) {
  wave_source at = {.fd = f->fd, .taken = place, .more = true};
  *out = string_empty;
  int code = file_more(&at, out, most, AT_A_PLACE, pace);
  if (code) string_drop(out);
  return code;
}
static void file_close(wave_source *f) { file_end(f), string_drop(&f->next); }

// ---- starting

/// A guard page under the stack. It is the second line of defence, after counting calls.
static uint8_t *wave_stack_end;
enum { GUARD = 1 << 20 };
// A test gives its own, so that it need not fill a large one.
#ifndef WAVE_STACK
#ifdef WAVE_LIBRARY
/// The process may not have so much room for threads that it did not ask for, and here the place counts, not only the calls.
#define WAVE_STACK ((size_t)64 << 20)
#else
/// Room for MAX_CALLS calls of 100 KB. Pages that no call has reached cost nothing, but a large frame touches all of its own.
#define WAVE_STACK ((size_t)1 << 30)
#endif
#endif
/// Null when there is no room.
static uint8_t *wave_stack_new(void) {
  uint8_t *stack = mmap(0, WAVE_STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
  return stack == MAP_FAILED || mprotect(stack, GUARD, PROT_NONE) ? 0 : stack;
}
/// Room for a program to say why it crashes on another thread than its first, whose own stack may be full. A library
/// has none, and a sanitizer says it itself. Null when there is none.
static void *wave_listen_here(void) {
  void *room = NULL;
#ifndef WAVE_LIBRARY
#if !__has_feature(address_sanitizer)
  if ((room = malloc(1 << 16))) sigaltstack(&(stack_t){.ss_sp = room, .ss_size = 1 << 16}, 0);
#endif
#endif
  return room;
}
#ifdef WAVE_PAR
#ifdef __linux__
#include <sys/syscall.h>
#endif
enum { MOST_HELPERS = 64 };
/// Whose stacks these are: hands of `par for`, threads that have tasks, and helpers for the work of isolates.
enum { FOR_HANDS, FOR_TASKS = MOST_HELPERS, FOR_WORK = 2 * MOST_HELPERS, HELPER_STACKS = 3 * MOST_HELPERS };
static uint8_t *wave_helper_ends[HELPER_STACKS];
/// The cores that this program may use.
static long wave_cores(void) {
#ifdef WAVE_CORES
  return WAVE_CORES;
#else
#ifdef __linux__
  // `taskset` or a container may leave it fewer than there are. The wrapper in glibc wants _GNU_SOURCE around everything.
  unsigned long mine[128];
  long bytes = syscall(SYS_sched_getaffinity, 0, sizeof mine, mine), cores = 0;
  for (long i = 0; i < bytes / (long)sizeof *mine; i++) cores += __builtin_popcountl(mine[i]);
  if (cores > 0) return cores;
#endif
  return sysconf(_SC_NPROCESSORS_ONLN);
#endif
}
/// Starts a thread that never ends, with a stack like that of the program. False when the system has no more.
static bool wave_thread_with_stack(int which, void *(*run)(void *), void *with) {
  uint8_t *stack = wave_stack_new();
  if (!stack) return false;
  pthread_t thread;
  pthread_attr_t how;
  pthread_attr_init(&how);
  pthread_attr_setstack(&how, stack + GUARD, WAVE_STACK - GUARD);
  pthread_attr_setdetachstate(&how, PTHREAD_CREATE_DETACHED);
  wave_helper_ends[which] = stack + GUARD;
  bool starts = !wave_thread_start(&thread, &how, run, with);
  pthread_attr_destroy(&how);
  if (!starts) wave_helper_ends[which] = 0, munmap(stack, WAVE_STACK);
  return starts;
}
#endif
#ifndef WAVE_LIBRARY
/// The end of the stack that was full if `p` was touched, or null.
static uint8_t *wave_full_at(const uint8_t *p) {
  if (p >= wave_stack_end - GUARD && p < wave_stack_end + GUARD) return wave_stack_end;
#ifdef WAVE_PAR
  for (int i = 0; i < HELPER_STACKS; i++) {
    uint8_t *end = wave_helper_ends[i];
    if (end && p >= end - GUARD && p < end + GUARD) return end;
  }
#endif
  return 0;
}

/// Each Wave function: its C name, where it starts, and its name. Found by name after the fault, because a table of
/// addresses would keep Clang from inlining them all.
typedef struct { const char *symbol; wave_at at; const char *name; } wave_function;
static const wave_function *wave_functions;

#ifdef __APPLE__
// Linux keeps no names of static functions, and hides `dladdr` from C that does not ask for all of GNU.
static const wave_function *wave_function_at(uintptr_t p) {
  Dl_info info;
  if (!dladdr((void *)p, &info) || !info.dli_sname) return 0;
  for (const wave_function *f = wave_functions; f->symbol; f++) {
    size_t n = strlen(f->symbol);
    // Clang may add an ending of its own, after a dot.
    if (strncmp(info.dli_sname, f->symbol, n) == 0 && (!info.dli_sname[n] || info.dli_sname[n] == '.')) return f;
  }
  return 0;
}
#endif
/// The innermost Wave function at a fault, or null where the system keeps no names or its registers are not known here.
static const wave_function *wave_culprit(void *context, const uint8_t *end) {
  const wave_function *f = 0;
#ifdef __APPLE__
  _STRUCT_MCONTEXT *at = ((ucontext_t *)context)->uc_mcontext;
#ifdef __arm64__
  uintptr_t pc = __darwin_arm_thread_state64_get_pc(at->__ss), frame = __darwin_arm_thread_state64_get_fp(at->__ss);
  // What Clang calls to probe a large frame has none itself.
  if (!(f = wave_function_at(pc))) f = wave_function_at(__darwin_arm_thread_state64_get_lr(at->__ss));
#else
  uintptr_t pc = at->__ss.__rip, frame = at->__ss.__rbp;
  f = wave_function_at(pc);
#endif
  for (int i = 0; !f && i < 64 && frame > (uintptr_t)end; i++) {
    f = wave_function_at(((uintptr_t *)frame)[1]);
    frame = *(uintptr_t *)frame;
  }
#endif
  (void)context, (void)end;
  return f;
}

#ifdef WAVE_PROC
static void wave_forget_roles(void);
#endif
#ifdef WAVE_HOOKS
static void wave_hooks_first(void);
static void wave_hooks_end(void);
#ifdef __APPLE__
/// The window system of macOS takes calls from the first thread only, and calls back there. `wave build` has the linker give
/// that one a large stack.
#define WAVE_ON_FIRST
#endif
#endif
static struct { int count; char **args; int (*run)(int, char **); int code; } wave_start;

/// Has the program say why it crashes. See crash.h.
static void wave_listen(void);
WAVE_CODE(WAVE_BEGINS) static void *wave_thread(void *unused) {
  (void)unused;
#if !__has_feature(address_sanitizer)
  static uint8_t room[1 << 16];
  sigaltstack(&(stack_t){.ss_sp = room, .ss_size = sizeof room}, 0);
  wave_listen();
#endif
  wave_start.code = wave_start.run(wave_start.count, wave_start.args);
  wave_thread_over();
  return 0;
}
/// Runs the program on a stack of its own.
static int wave_main(const char *const *paths, int count, char **args, int (*run)(int, char **)) {
  wave_paths = paths;
  signal(SIGPIPE, SIG_IGN);
#ifdef WAVE_CHECKED
  const char *seed = getenv("WAVE_SEED");
  if (seed) wave_played.on = true, wave_played.from = wave_repeatable_of(strtoull(seed, NULL, 10));
#endif
#ifdef WAVE_TESTS
  // Each test runs in a process of its own, and so begins with these again.
  if (!wave_played.on) wave_played.on = true, wave_played.from = wave_repeatable_of(0);
#endif
  int fd = open("/dev/urandom", O_RDONLY);
  if (fd < 0 || read(fd, &wave_seed, sizeof wave_seed) != sizeof wave_seed) wave_trap(0, "no random seed");
  close(fd);
  wave_start.count = count, wave_start.args = args, wave_start.run = run;
#ifdef WAVE_HOOKS
  wave_hooks_first();
#endif
#ifdef WAVE_ON_FIRST
  wave_stack_find();
  wave_stack_end = (uint8_t *)wave_stack.low;
  wave_thread(0);
#else
  uint8_t *stack = wave_stack_new();
  if (!stack) wave_trap(0, "no room for a stack");
  wave_stack_end = stack + GUARD;
#ifdef WAVE_SWITCHES_STACK
  // Once there was a second thread, glibc locks its heap for many calls of `malloc` and `free`, which doubles their time.
  // glibc gives the end of its heap back at once and asks for it again, and each page is cleared anew. It may keep this much.
  mallopt(M_TOP_PAD, 64 << 20);
  static ucontext_t here, there;
  bool failed = getcontext(&there);
  there.uc_stack = (stack_t){.ss_sp = stack + GUARD, .ss_size = WAVE_STACK - GUARD}, there.uc_link = &here;
  makecontext(&there, (void (*)(void))wave_thread, 1, 0);
  if (failed || swapcontext(&here, &there)) wave_trap(0, "the program could not start");
#else
  pthread_t thread;
  pthread_attr_t how;
  pthread_attr_init(&how);
  pthread_attr_setstack(&how, stack + GUARD, WAVE_STACK - GUARD);
  if (pthread_create(&thread, &how, wave_thread, 0) || pthread_join(thread, 0)) wave_trap(0, "the program could not start");
#endif
#endif
#ifdef WAVE_HOOKS
  wave_hooks_end();
#endif
  wave_forget_files();
  wave_flush();
  if (wave_lost) {
    fprintf(stderr, "%s: not all that was printed has arrived: %s\n", wave_file, strerror(wave_lost));
    if (!wave_start.code) wave_start.code = LOST;
  }
#ifdef WAVE_CHECKED
  if (wave_live) return fprintf(stderr, "%s: %lld allocations were never freed\n", wave_file, (long long)wave_live), LEAKED;
#endif
  return wave_start.code;
}

/// Files are in memory in a test, and time is simulated, all for this one thread.
static pthread_t wave_tests_on;
/// One `example`, `traps` or `test`: where it is, whether it must trap, and what runs it.
typedef struct { wave_at at; const char *what; bool traps; bool (*run)(int64_t depth); } wave_case;

/// Ends this process with `parent`, however that ends. A case without an end would keep a core for ever.
#ifdef __linux__
static void wave_ends_with(pid_t parent) {
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  // It may have ended before that.
  if (getppid() != parent) _Exit(TRAPPED);
}
#else
static void *wave_parent_watch(void *parent) {
  while (getppid() == (pid_t)(intptr_t)parent) sleep(1);
  _Exit(TRAPPED);
}
static void wave_ends_with(pid_t parent) {
  // A thread, since a signal would cut short what C waits for. It takes none that are meant for the case.
  sigset_t all, before;
  sigfillset(&all);
  pthread_sigmask(SIG_SETMASK, &all, &before);
  pthread_t thread;
  if (pthread_create(&thread, NULL, wave_parent_watch, (void *)(intptr_t)parent)) wave_trap(0, "the system has no thread left");
  pthread_detach(thread);
  pthread_sigmask(SIG_SETMASK, &before, NULL);
}
#endif

/// Runs each case in a process of its own, since a trap ends one, and returns how many went wrong.
static int wave_try(const wave_case *cases, int count) {
  wave_tests_on = pthread_self();
  int wrong = 0;
  pid_t parent = getpid();
  // C may end the process of a case, and with 0 at that. So a case says here that it came to its end.
  volatile bool *through = mmap(0, sizeof *through, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  if (through == MAP_FAILED) wave_trap(0, "out of memory");
  // `wave ci` has what becomes of each case, by its number, in a file apart from what the cases print.
  const char *file = getenv("WAVE_CASES");
  FILE *told = file ? fopen(file, "w") : 0;
  if (file && !told) wave_trap(0, "%s: %s", file, strerror(errno));
  // It is in a group of its own there, which no key ends.
  if (file) wave_ends_with(getppid());
  for (int i = 0; i < count; i++) {
    if (told) fprintf(told, "%d begins\n", i), fflush(told);
    *through = false;
    fflush(stdout);
    pid_t child = fork();
    if (!child) {
      wave_ends_with(parent);
      bool held = cases[i].run(WAVE_ON_THIS(1));
      wave_forget_files();
#ifdef WAVE_PROC
      wave_forget_roles();
#endif
      wave_thread_over();
      if (wave_live) fprintf(stderr, "%lld allocations were never freed\n", (long long)wave_live);
      *through = true;
      _Exit(wave_live ? LEAKED : held ? 0 : 1);
    }
    int status = 0;
    while (waitpid(child, &status, 0) < 0 && errno == EINTR);
    int code = WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
    bool early = !status && !*through, right = !early && code == (cases[i].traps ? TRAPPED : 0);
    wrong += !right;
    if (told) {
      if (right || early) fprintf(told, "%d %s\n", i, right ? "fine" : "early");
      else fprintf(told, "%d exit %d\n", i, code);
      fflush(told);
    } else if (early) {
      fprintf(stderr, "%s:%u: %s ended the program with exit code 0 before it was through\n", WAVE_PATH(cases[i].at), WAVE_LINE(cases[i].at), cases[i].what);
    } else if (!right) {
      fprintf(stderr, "%s:%u: %s went wrong: exit %d\n", WAVE_PATH(cases[i].at), WAVE_LINE(cases[i].at), cases[i].what, code);
    }
  }
  return wrong;
}
#endif
