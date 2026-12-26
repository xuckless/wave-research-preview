#pragma once
// A library that calls back: at once, on a thread of its own, and whenever it is told to with whatever it was given before.
#include <stdint.h>

typedef int64_t (*later_ask)(void *with, int64_t n);
typedef struct later_event { int32_t code, thread; } later_event;
typedef struct later_threads later_threads;

/// Calls so many times, and gives the sum.
int64_t later_now(later_ask ask, void *with, int64_t n, int64_t times);
/// Calls once on another thread, and waits for it.
int64_t later_there(later_ask ask, void *with, int64_t n);

/// Remembers what it is given, for good.
void later_keep(later_ask ask, void *with);
int64_t later_kept(int64_t n);

/// Remembers another function, and still the old context: what no library should do.
void later_mix(later_ask ask, void *with);
/// Remembers a function that may be called during this call only, and calls it on this thread or another.
int64_t later_borrow(later_ask ask, void *with, int64_t n, int there);
/// Calls on a thread with a stack of 256 KiB, and waits for it.
int64_t later_small(later_ask ask, void *with, int64_t n);
/// Calls in a child process, and says what came of it.
int64_t later_forked(later_ask ask, void *with, int64_t n);

/// Calls, and `later_jump` in what it calls leads back here past all between, as an exception of C++ would. Gives -7 then.
int64_t later_caught(later_ask ask, void *with, int64_t n);
void later_jump(void);

/// Calls on `threads` threads until each has called `times` times.
later_threads *later_start(void (*on)(void *with, const later_event *what, const uint8_t *text, int64_t len), void *with, int threads, int64_t times);
/// Calls once on another thread, and nobody waits for that one.
void later_leave(void (*on)(void *with, const later_event *what, const uint8_t *text, int64_t len), void *with);
/// Waits for them. Says how often they called.
int64_t later_end(later_threads *all);

/// Calls once on another thread, and does not wait for it before `later_let_go`. It comes back once it is inside.
void later_hold(later_ask ask, void *with, int64_t n);
/// What the function that is held calls.
void later_inside(void);
/// Waits so long.
void later_rest(int64_t millis);
/// Gives what the function gave.
int64_t later_let_go(void);
