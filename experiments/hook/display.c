/* The real case behind Parallax's display_link.rs: CVDisplayLinkStop returns while its thread may still
   be calling back. Each round frees the state right after stop. With a raw pointer that is a use after free. */
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#include <CoreVideo/CoreVideo.h>
#include <stdio.h>
#include <unistd.h>
#include "hook.h"
typedef struct { long magic, frames; } st;
static _Atomic long ran, late, bad; static _Atomic int closed_now;
static void drop(void *p) { ((st *)p)->magic = 0; free(p); }
static CVReturn on_frame(CVDisplayLinkRef l, const CVTimeStamp *a, const CVTimeStamp *b, CVOptionFlags f, CVOptionFlags *o, void *ctx) {
    st *s = hook_enter((uint64_t)ctx, 1); if (!s) return kCVReturnSuccess;
    usleep(1500); if (s->magic != 42) bad++; s->frames++; ran++; if (atomic_load(&closed_now)) late++;
    hook_leave((uint64_t)ctx, 1); return kCVReturnSuccess;
}
int main(void) {
    CVDisplayLinkRef l; if (CVDisplayLinkCreateWithActiveCGDisplays(&l)) { puts("no display"); return 2; }
    int n = 300; for (int i = 0; i < n; i++) {
        st *s = malloc(sizeof *s); *s = (st){42, 0}; uint64_t id = hook_new(s, drop); atomic_store(&closed_now, 0);
        CVDisplayLinkSetOutputCallback(l, on_frame, (void *)id); CVDisplayLinkStart(l); usleep(9000 + i * 37 % 9000);
        CVDisplayLinkStop(l); hook_close(id); atomic_store(&closed_now, 1); usleep(3000); }
    usleep(100000); printf("%d teardowns, %ld callbacks ran, %ld still running after stop and close, %ld refused, %ld saw freed state\n", n, ran, late, h_refused, bad);
    return bad != 0;
}
