// See mutex.wave. A second thread sleeps all the time, since glibc leaves out the atomic steps while there is only one.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static long n;

static long now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000L + t.tv_nsec;
}

static void take(long times) {
  for (long i = 0; i < times; i++) {
    pthread_mutex_lock(&m);
    n++;
    pthread_mutex_unlock(&m);
  }
}

static void *one(void *times) { take((long)times); return NULL; }
static void *idle(void *unused) { pause(); return unused; }

int main(void) {
  long times = 10000000;
  pthread_t sleeps, t[4];
  if (pthread_create(&sleeps, NULL, idle, NULL)) return 1;
  long began = now();
  take(times);
  long alone = now() - began;
  began = now();
  for (int i = 0; i < 4; i++) if (pthread_create(&t[i], NULL, one, (void *)times)) return 1;
  for (int i = 0; i < 4; i++) pthread_join(t[i], NULL);
  long shared = now() - began;
  if (n != 5 * times) return 1;
  printf("%ld %ld\n", alone * 1000 / times, shared * 1000 / (4 * times));
  return 0;
}
