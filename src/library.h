// What a library has in the place of a program's start, copied into runtime.h: how it traps, and how it lives through a `fork`.
//
// The process belongs to somebody else. So nothing here runs before an export is called, no signal has a handler, and no
// thread is known to be ours. What is kept for a thread goes when it ends.
#ifdef __APPLE__
#include <crt_externs.h>
/// A shared library on macOS is not given the name.
#define environ (*_NSGetEnviron())
#else
extern char **environ;
#endif

/// Its address says which thread this is.
static _Thread_local char wave_me;

/// As `NAME_trap` in the header.
typedef struct { const char *message, *file; uint32_t line, column; } wave_trapped;
static void (*_Atomic wave_on_trap)(const wave_trapped *);

#ifdef WAVE_SURVIVES
#include <setjmp.h>
/// An export that gives a number for a trap, or the items of a `par for` below it that this thread does. A trap jumps back to
/// the innermost one of its thread, over frames of Wave alone: whatever C may call while an export waits for it has no way
/// back but its own, since that C may hold locks.
typedef struct wave_back { struct wave_back *outer; jmp_buf at; } wave_back;
static _Thread_local wave_back *wave_way_back;
/// What `NAME_last_trap` gives, and whether the hook is told of it right now.
typedef struct { wave_trapped trap; char text[1 << 10]; } wave_record;
static _Thread_local struct { wave_record said; bool tells; } wave_last;
static inline void wave_back_in(wave_back *b) { b->outer = wave_way_back, wave_way_back = b; }
static inline void wave_back_out(wave_back *b) { wave_way_back = b->outer; }
static void wave_way_again(wave_back **b) { wave_way_back = *b; }
#define WAVE_NO_WAY_BACK __attribute__((cleanup(wave_way_again))) wave_back *way = wave_way_back; wave_way_back = NULL
COLD static void wave_goes_back(void);
/// Notes what happened, and says it. The sanitizer takes the hook for one of another type, as below.
__attribute__((no_sanitize("function"))) static void wave_say_trap(wave_at at, const char *message, va_list parts) {
  // Out of the hook.
  if (wave_last.tells) _Exit(TRAPPED);
  wave_record *s = &wave_last.said;
  vsnprintf(s->text, sizeof s->text, message, parts);
  s->trap = (wave_trapped){s->text, WAVE_PATH(at), WAVE_LINE(at), WAVE_COL(at)};
  if (at) dprintf(2, "%s:%u:%u: trap: %s\n", s->trap.file, s->trap.line, s->trap.column, s->text);
  else dprintf(2, "%s: trap: %s\n", s->trap.file, s->text);
  void (*hook)(const wave_trapped *) = atomic_load(&wave_on_trap);
  wave_last.tells = true;
  if (hook) hook(&s->trap);
  wave_last.tells = false;
}
/// For what an export finds wrong before it begins.
__attribute__((cold, noinline)) static int32_t wave_refused(wave_at at, const char *message, ...) {
  va_list parts;
  va_start(parts, message);
  wave_say_trap(at, message, parts);
  va_end(parts);
  return -1;
}
#endif
/// The first trap says why the process ends. Another one on the same thread comes out of the hook, and ends it at once.
/// Those on other threads wait for the end. The hook knows the record by the name in the header, which the sanitizer takes
/// for another type.
__attribute__((no_sanitize("function"))) COLD static void wave_trap(wave_at at, const char *message, ...) {
#ifdef WAVE_ISOLATES
  if (wave_in) {
    char text[1 << 12];
    va_list parts;
    va_start(parts, message);
    vsnprintf(text, sizeof text, message, parts);
    va_end(parts);
    if (at) dprintf(2, "%s:%u:%u: trap: %s\n", WAVE_PATH(at), WAVE_LINE(at), WAVE_COL(at), text);
    else dprintf(2, "%s: trap: %s\n", wave_file, text);
    wave_isolate_ends();
  }
#endif
#ifdef WAVE_SURVIVES
  if (wave_way_back) {
    va_list parts;
    va_start(parts, message);
    wave_say_trap(at, message, parts);
    va_end(parts);
    wave_goes_back();
  }
  if (wave_last.tells) _Exit(TRAPPED);
#endif
  static char *_Atomic whose;
  char *nobody = NULL;
  if (!atomic_compare_exchange_strong(&whose, &nobody, &wave_me)) {
    if (nobody == &wave_me) _Exit(TRAPPED);
    while (true) pause();
  }
  static char text[1 << 14];
  va_list parts;
  va_start(parts, message);
  vsnprintf(text, sizeof text, message, parts);
  va_end(parts);
  // Somebody may hold it for as long as they like.
  if (!ftrylockfile(stdout)) fflush(stdout), funlockfile(stdout);
  wave_trapped trap = {text, WAVE_PATH(at), WAVE_LINE(at), WAVE_COL(at)};
  if (at) dprintf(2, "%s:%u:%u: trap: %s\n", trap.file, trap.line, trap.column, text);
  else dprintf(2, "%s: trap: %s\n", trap.file, text);
  void (*hook)(const wave_trapped *) = atomic_load(&wave_on_trap);
  if (hook) hook(&trap);
  _Exit(TRAPPED);
}

/// A thread of ours. The signals of the process are for its own, except for those that say that this one went wrong.
static int wave_thread_start(pthread_t *thread, const pthread_attr_t *how, void *(*run)(void *), void *with) {
  static const int own[] = {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP, SIGABRT};
  sigset_t all, before;
  sigfillset(&all);
  for (size_t i = 0; i < sizeof own / sizeof *own; i++) sigdelset(&all, own[i]);
  pthread_sigmask(SIG_SETMASK, &all, &before);
  int failed = pthread_create(thread, how, run, with);
  pthread_sigmask(SIG_SETMASK, &before, NULL);
  return failed;
}

/// Runs `begin` once in this process. If it forks in the middle of that, the child begins again, where `pthread_once` would
/// wait for a thread that is not there. A trap in it ends the process, also below an export that survives one: whoever
/// comes next would wait for this beginning for ever.
enum { BEGUN = -1 };
typedef _Atomic pid_t wave_first;
#define WAVE_FIRST 0
static void wave_once(wave_first *who, void (*begin)(void)) {
#ifdef WAVE_SURVIVES
  WAVE_NO_WAY_BACK;
#endif
  pid_t mine = getpid();
  while (true) {
    pid_t seen = atomic_load_explicit(who, memory_order_acquire);
    if (seen == BEGUN) return;
    if (seen == mine) sched_yield();
    else if (atomic_compare_exchange_strong(who, &seen, mine)) return begin(), atomic_store_explicit(who, BEGUN, memory_order_release);
  }
}
/// Whoever forks holds the locks of the library meanwhile, or the child might find one locked for ever. It is asked to twice
/// where a child had to begin again.
typedef struct { char *_Atomic by; int times; } wave_fork;
static bool wave_fork_begins(wave_fork *f) { return atomic_load(&f->by) != &wave_me; }
static void wave_fork_holds(wave_fork *f) { atomic_store(&f->by, &wave_me), f->times++; }
static bool wave_fork_ends(wave_fork *f) { return !--f->times && (atomic_store(&f->by, NULL), true); }

/// Every map of the process has the same seed, whichever thread needs it first. Zero is none yet.
static _Atomic uint64_t wave_seed;
__attribute__((noinline)) static uint64_t wave_seed_begin(void) {
  uint64_t mine, none = 0;
  if (getentropy(&mine, sizeof mine)) wave_trap(0, "no random seed");
  mine |= 1;
  return atomic_compare_exchange_strong(&wave_seed, &none, mine) ? mine : none;
}
static inline uint64_t wave_seed_now(void) {
  uint64_t seed = atomic_load_explicit(&wave_seed, memory_order_relaxed);
  return UNLIKELY(!seed) ? wave_seed_begin() : seed;
}
