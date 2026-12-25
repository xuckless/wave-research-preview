// Dirty COW, CVE-2016-5195, reduced to its shape: one thread looks up the page it may write (the private copy) and
// writes to it, while another thread drops the private copy (madvise(MADV_DONTNEED)), so the lookup can find the
// read-only original. Unsynchronised, so this is a data race; ThreadSanitizer reports it.
#include <pthread.h>
#include <stdio.h>
#include <string.h>

static char original[16] = "root:x:0:0";  // read-only file page
static char copy[16];                      // the private copy
static char *mapped = original;            // what the mapping points at now

static void *writer(void *unused) {
  (void)unused;
  for (int i = 0; i < 1000; i++) {
    if (mapped == original) { memcpy(copy, original, 16); mapped = copy; } // fault: make the private copy
    mapped[0] = 'R';                                                      // write "to the copy"
  }
  return 0;
}

static void *dropper(void *unused) {
  (void)unused;
  for (int i = 0; i < 1000; i++) mapped = original; // MADV_DONTNEED: drop the copy
  return 0;
}

int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, writer, 0);
  pthread_create(&b, 0, dropper, 0);
  pthread_join(a, 0), pthread_join(b, 0);
  printf("original now: %s\n", original);
  return 0;
}
