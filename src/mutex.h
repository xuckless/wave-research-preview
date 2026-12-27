// A `mutex`. Taking one that nobody holds is one atomic step, and giving it back is another. Who finds it held sleeps in the
// system and does not turn in circles. Zero is a mutex that is free. No trap gives one back: the program or the isolate that
// it is in ends, and with it all who wait.
#ifdef __APPLE__
#include <os/lock.h>
typedef os_unfair_lock wave_mutex;
static inline void wave_mutex_lock(wave_mutex *m) { os_unfair_lock_lock(m); }
static inline void wave_mutex_unlock(wave_mutex *m) { os_unfair_lock_unlock(m); }
#else
#include <linux/futex.h>
#include <sys/syscall.h>
/// 0 is free, 1 held, and 2 held while somebody may sleep.
typedef uint32_t wave_mutex;
__attribute__((noinline, cold)) static void wave_mutex_wait(wave_mutex *m, uint32_t seen) {
  if (seen != 2) seen = __atomic_exchange_n(m, 2, __ATOMIC_ACQUIRE);
  while (seen) {
    // It returns at once if the word is no longer 2, and may return for a signal: both are asked again.
    syscall(SYS_futex, m, FUTEX_WAIT_PRIVATE, 2, NULL, NULL, 0);
    seen = __atomic_exchange_n(m, 2, __ATOMIC_ACQUIRE);
  }
}
static inline void wave_mutex_lock(wave_mutex *m) {
  uint32_t seen = 0;
  if (UNLIKELY(!__atomic_compare_exchange_n(m, &seen, 1, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED))) wave_mutex_wait(m, seen);
}
static inline void wave_mutex_unlock(wave_mutex *m) {
  if (UNLIKELY(__atomic_exchange_n(m, 0, __ATOMIC_RELEASE) == 2)) syscall(SYS_futex, m, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
}
#endif

/// Takes several in the order of their addresses, so that no two ever wait for each other. None of them if one is there twice.
static inline bool wave_mutex_take(wave_mutex **all, int n) {
  for (int i = 1; i < n; i++) {
    wave_mutex *m = all[i];
    int k = i;
    for (; k && (uintptr_t)all[k - 1] > (uintptr_t)m; k--) all[k] = all[k - 1];
    all[k] = m;
  }
  for (int i = 1; i < n; i++) if (all[i] == all[i - 1]) return false;
  for (int i = 0; i < n; i++) wave_mutex_lock(all[i]);
  return true;
}
static inline void wave_mutex_give(wave_mutex **all, int n) {
  for (int i = 0; i < n; i++) wave_mutex_unlock(all[i]);
}
