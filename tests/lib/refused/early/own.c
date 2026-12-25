#include "own.h"
#include <unistd.h>
static int done;
__attribute__((constructor)) static void begin(void) { done = getpid(); }
int ready(void) { return done; }
