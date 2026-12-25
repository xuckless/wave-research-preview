#include <stdint.h>
/// Calls so often, and gives the nanoseconds that one call took.
double calls_with(int64_t (*ask)(void *with, int64_t n), void *with, int64_t times);
double calls_alone(int64_t (*ask)(int64_t n), int64_t times);
/// On so many threads at once.
double calls_on(int64_t (*ask)(void *with, int64_t n), void *with, int64_t times, int64_t threads);
