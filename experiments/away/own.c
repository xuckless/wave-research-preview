// The helpers of the trial: `in_place` is called on one of the 64 threads that wait for C, and as many as the machine has
// cores go on at once, or PLACES, in the order in which they came.
#include "own.h"
#include <pthread.h>
#include <stdlib.h>
#include <unistd.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t left = PTHREAD_COND_INITIALIZER;
static int64_t came, let_in, inside;

int64_t in_place(int64_t (*f)(const uint8_t *path, int64_t len, uint8_t *out, int64_t room), const uint8_t *path, int64_t len, uint8_t *out, int64_t room) {
  const char *places = getenv("PLACES");
  int64_t most = places ? atoi(places) : sysconf(_SC_NPROCESSORS_ONLN);
  pthread_mutex_lock(&lock);
  int64_t mine = came++;
  while (mine != let_in || inside >= most) pthread_cond_wait(&left, &lock);
  let_in++, inside++;
  pthread_cond_broadcast(&left);
  pthread_mutex_unlock(&lock);
  int64_t got = f(path, len, out, room);
  pthread_mutex_lock(&lock);
  inside--;
  pthread_cond_broadcast(&left);
  pthread_mutex_unlock(&lock);
  return got;
}
