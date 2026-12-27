// How a function knows where its stack ends when C calls it on a thread of its own, copied into runtime.h for a library and
// for a program with functions that C calls back.
/// `depth` of a call is a place on the stack, below which no call may begin, and the number of calls so far. The place is a
/// multiple of PLACE, of which it keeps only the number, and is zero where nobody knows the stack. So each thread, and each
/// call by C, has its own.
enum { DEEPEST = 1 << 20, PLACE = 1 << 14 };
_Static_assert(MAX_CALLS < DEEPEST, "the number of calls runs into the place");
typedef int64_t wave_deep;
#define WAVE_LOW(depth) ((uintptr_t)(depth) / DEEPEST * PLACE)
#define WAVE_FULL(depth, most) (((depth) & (DEEPEST - 1)) >= (most) || (uintptr_t)__builtin_frame_address(0) < WAVE_LOW(depth))
COLD static void trap_full(wave_deep depth, const char *name, wave_at at) {
  if ((depth & (DEEPEST - 1)) >= MAX_CALLS) wave_trap(at, "the stack is full: %d calls deep, in `%s`; " WAVE_SETS_CALLS, MAX_CALLS, name);
  wave_trap(at, "the stack is full, in `%s`", name);
}
/// Whoever says that a call is too deep has its `depth`.
#define trap_depth(name, at) trap_full(depth, name, at)

/// What is left free for the C that a call needs, such as that which says why it traps. Small stacks leave an eighth.
enum { SPARE_STACK = 1 << 16 };
static _Thread_local struct { bool known; uintptr_t low; size_t size; } wave_stack;
#ifndef __APPLE__
#include <sys/syscall.h>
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
  return (wave_deep)((wave_stack.low + spare + PLACE - 1) / PLACE * DEEPEST);
}
/// The same number of calls, for one that goes on on this thread.
#define WAVE_ON_THIS(depth) (((depth) & (DEEPEST - 1)) | wave_depth_here())
/// For what goes down into a value that holds others of its type, and is given no `depth`.
static inline void wave_go_down(void) {
  if (UNLIKELY((uintptr_t)__builtin_frame_address(0) < WAVE_LOW(wave_depth_here()))) wave_trap(0, "the stack is full, in a value that is nested too deep");
}
