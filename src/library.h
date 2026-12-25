// What a library has in the place of a program's start, copied into runtime.h: how it traps, how it knows where the stack
// of its caller ends, and how it lives through a `fork`.
//
// The process belongs to somebody else. So nothing here runs before an export is called, no signal has a handler, and no
// thread is known to be ours. What is kept for a thread goes when it ends.
#ifdef __APPLE__
#include <crt_externs.h>
/// A shared library on macOS is not given the name.
#define environ (*_NSGetEnviron())
#else
#include <sys/syscall.h>
extern char **environ;
#endif

/// Its address says which thread this is.
static _Thread_local char wave_me;

/// As `NAME_trap` in the header.
typedef struct { const char *message, *file; uint32_t line, column; } wave_trapped;
static void (*_Atomic wave_on_trap)(const wave_trapped *);

/// The first trap says why the process ends. Another one on the same thread comes out of the hook, and ends it at once.
/// Those on other threads wait for the end. The hook knows the record by the name in the header, which the sanitizer takes
/// for another type.
__attribute__((no_sanitize("function"))) COLD static void wave_trap(wave_at at, const char *message, ...) {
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

/// `depth` of a call is a place on the stack, below which no call may begin, and the number of calls so far. The place is a
/// multiple of DEEPEST, and is zero where nobody knows the stack. So each thread, and each call by C, has its own.
enum { DEEPEST = 1 << 14 };
_Static_assert(MAX_CALLS < DEEPEST, "the number of calls runs into the place");
typedef int64_t wave_deep;
#define WAVE_FULL(depth) (((depth) & (DEEPEST - 1)) >= MAX_CALLS || (uintptr_t)__builtin_frame_address(0) < (uintptr_t)(depth))
COLD static void trap_depth(const char *name, wave_at at) { wave_trap(at, "the stack is full, in `%s`", name); }

/// What is left free for the C that a call needs, such as that which says why it traps. Small stacks leave an eighth.
enum { SPARE_STACK = 1 << 16 };
static _Thread_local struct { bool known; uintptr_t low; size_t size; } wave_stack;
#ifndef __APPLE__
extern int pthread_getattr_np(pthread_t, pthread_attr_t *);
#endif
__attribute__((noinline)) static void wave_stack_find(void) {
  wave_stack.known = true;
#ifdef __APPLE__
  wave_stack.size = pthread_get_stacksize_np(pthread_self());
  wave_stack.low = (uintptr_t)pthread_get_stackaddr_np(pthread_self()) - wave_stack.size;
#else
  pthread_attr_t how;
  void *low;
#ifndef __GLIBC__
  // Others say of the first thread only how much of its stack was used so far.
  if (getpid() == (pid_t)syscall(SYS_gettid)) return;
#endif
  if (pthread_getattr_np(pthread_self(), &how)) return;
  if (!pthread_attr_getstack(&how, &low, &wave_stack.size)) wave_stack.low = (uintptr_t)low;
  pthread_attr_destroy(&how);
#endif
}
/// For a call that begins here, on the stack of whichever thread this is. One that C has made itself, for a fiber or a
/// signal, is not known.
static wave_deep wave_depth_here(void) {
  if (UNLIKELY(!wave_stack.known)) wave_stack_find();
  if ((uintptr_t)__builtin_frame_address(0) - wave_stack.low >= wave_stack.size) return 0;
  size_t spare = wave_stack.size / 8 < SPARE_STACK ? wave_stack.size / 8 : SPARE_STACK;
  return (wave_deep)((wave_stack.low + spare + DEEPEST - 1) & -(uintptr_t)DEEPEST);
}
/// The same number of calls, for one that goes on on this thread.
#define WAVE_ON_THIS(depth) (((depth) & (DEEPEST - 1)) | wave_depth_here())
/// For what goes down into a value that holds others of its type, and is given no `depth`.
static inline void wave_go_down(void) {
  if (UNLIKELY((uintptr_t)__builtin_frame_address(0) < (uintptr_t)wave_depth_here())) wave_trap(0, "the stack is full, in a value that is nested too deep");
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
/// wait for a thread that is not there.
enum { BEGUN = -1 };
typedef _Atomic pid_t wave_first;
#define WAVE_FIRST 0
static void wave_once(wave_first *who, void (*begin)(void)) {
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
