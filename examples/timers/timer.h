#pragma once
// Timers that call back from threads of their own, as many libraries do it.
#include <stdint.h>

typedef struct timer timer;
/// Calls `on` every so many milliseconds, with `with` and how often it has called before.
timer *timer_start(int64_t millis, void (*on)(void *with, int64_t before), void *with);
/// Returns at once. The thread of the timer may be calling still, and calls once more after this.
void timer_stop(timer *t);
