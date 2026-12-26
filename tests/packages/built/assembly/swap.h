#ifdef __APPLE__
#define NAME(x) _##x
#else
#define NAME(x) x
#endif
#ifndef __ASSEMBLER__
#include <stdint.h>
uint32_t swap_bytes(uint32_t n);
#endif
