// Loads the library at run time and lets go of it, while a thread that called it is still there.
#include "case.h"
#include <dlfcn.h>

static int64_t (*churn)(int64_t);
static atomic_int step;
static void *calls(void *with) {
  CHECK(churn(300) == 25050);
  atomic_store(&step, 1);
  while (atomic_load(&step) < 2) usleep(100);
  return with;
}
int main(int argc, char **argv) {
  CHECK(argc == 2);
  for (int i = 0; i < 20; i++) {
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    CHECK(library);
    // C has no cast from one to the other.
    void *found = dlsym(library, "kit_churn");
    memcpy(&churn, &found, sizeof found);
    pthread_t thread;
    atomic_store(&step, 0);
    CHECK(!pthread_create(&thread, NULL, calls, NULL));
    while (!atomic_load(&step)) usleep(100);
    CHECK(!dlclose(library));
    atomic_store(&step, 2);
    CHECK(!pthread_join(thread, NULL));
  }
}
