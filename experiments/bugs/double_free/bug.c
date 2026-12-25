// WhatsApp, CVE-2019-11932 (android-gif-drawable): a frame buffer is reallocated to size zero, which frees it, and the
// old pointer is kept and freed again later. Reduced to its core: two owners of one heap buffer, both free it.
#include <stdio.h>
#include <stdlib.h>

struct frame { unsigned char *raster; };

int main(void) {
  struct frame info = {malloc(64)};
  unsigned char *kept = info.raster;  // the decoder keeps the old pointer
  free(info.raster);                  // realloc to size 0 frees it
  info.raster = NULL;
  free(kept);                         // and the next frame frees it again
  printf("decoded\n");
  return 0;
}
