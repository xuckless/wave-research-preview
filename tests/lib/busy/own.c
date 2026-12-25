// C that the library brings with it. `../busy.c`, which calls the library, has functions of the same names.
#include "own.h"
#include <stdatomic.h>
#include <stddef.h>

int64_t busy_there(int64_t n);
int64_t back(int64_t n) { return busy_there(n); }
bool is_somewhere(const uint8_t *p, int64_t n) { return (void)n, p != NULL; }

// This asks to be seen, and is not.
__attribute__((visibility("default"))) atomic_long count;
__attribute__((visibility("default"))) long counted(void) { return ++count; }
