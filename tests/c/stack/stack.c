#define _GNU_SOURCE
#include <pthread.h>
#include <setjmp.h>
#include <stddef.h>
#include "stack.h"

/// Whoever looks for pointers on the stack asks where it begins and ends.
bool knows_its_stack(void) {
#ifdef __GLIBC__
    pthread_attr_t all;
    void *low;
    size_t size;
    // A local may lie somewhere else under a sanitizer.
    char *here = __builtin_frame_address(0);
    if (pthread_getattr_np(pthread_self(), &all) || pthread_attr_getstack(&all, &low, &size)) return false;
    pthread_attr_destroy(&all);
    return here > (char *)low && here < (char *)low + size;
#else
    return true;
#endif
}

static jmp_buf back;
static void leave(int deep) {
    volatile char room[512];
    room[0] = 0;
    if (!deep) longjmp(back, 5);
    leave(deep - 1);
    room[1] = 0;
}
bool jumps(void) {
    int came = setjmp(back);
    if (!came) leave(100);
    return came == 5;
}

static void *same(void *p) { return p; }
bool starts_a_thread(void) {
    pthread_t thread;
    void *got = NULL;
    return !pthread_create(&thread, NULL, same, &back) && !pthread_join(thread, &got) && got == &back;
}
