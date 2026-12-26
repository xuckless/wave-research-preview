#if defined(__aarch64__)
#include "swap.h"
.text
.globl NAME(swap_bytes)
.p2align 2
NAME(swap_bytes):
    rev w0, w0
    ret
#endif
