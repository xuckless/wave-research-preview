#include <stdbool.h>
#include <stdint.h>
int64_t back(int64_t n);
int64_t in_c(int how, void (*f)(int64_t));
bool is_somewhere(const uint8_t *p, int64_t n);
long counted(void);
/// Calls from two threads at once, and then from the caller's.
int64_t from_three(int64_t (*ask)(void *with, int64_t n), void *with, int64_t n);
int64_t keeps(int64_t (*ask)(void *with, int64_t n), void *with);
int64_t asks_again(void);
