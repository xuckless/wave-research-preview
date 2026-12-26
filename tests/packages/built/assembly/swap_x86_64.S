#if defined(__x86_64__)
#include "swap.h"
.text
.globl NAME(swap_bytes)
.p2align 4
NAME(swap_bytes):
    movl %edi, %eax
    bswapl %eax
    ret
#endif
