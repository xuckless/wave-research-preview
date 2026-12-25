// What it takes on Linux to wake a thread that sleeps, and to be woken by it again: half a round trip, as in wake.c.
//   cc -O2 linux.c -o linux && ./linux cond && ./linux eventfd; go run wake.go; go run wake.go locked; wave build wake.wave && ./wake
// Nanoseconds, the least and most of five runs (of three for go locked), i7-14700F, Linux 7.3.10, a quiet machine. Wave is
// wake.wave, compiled, on io_uring and on epoll:
//                         wave io_uring   wave epoll     cond           eventfd        go          go locked
//   free to move          1902 2814       2624 3075      2064 2346      1851 1969      117 131     5555 5782
//   two fast cores        2762 2943       2593 3159      1938 2040      1745 1803      113 117     5500 5605
//   both threads of one   1901 1947       2242 2325      2009 2055      1706 1890      110 116     4767 4860
//   two efficient cores   4201 4789       3697 4925      2248 3005      2236 2705      139 147     8733 9126
//   one core              28 29           28 29          999 1041       829 856        129 134     2867 2902
// On one core Wave has one thread, and so has nobody to wake. Go moves both ends to one thread where it may.
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/eventfd.h>
#include <time.h>
#include <unistd.h>
enum { ROUNDS = 100000 };
typedef struct { pthread_mutex_t lock; pthread_cond_t more; long given, taken; int fd; } side;
static side a = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER}, b = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER};
static int by_eventfd;
static void give(side *s) {
  uint64_t one = 1;
  if (by_eventfd) { if (write(s->fd, &one, sizeof one) != sizeof one) _exit(1); return; }
  pthread_mutex_lock(&s->lock); s->given++; pthread_cond_signal(&s->more); pthread_mutex_unlock(&s->lock);
}
static void take(side *s) {
  uint64_t got;
  if (by_eventfd) { if (read(s->fd, &got, sizeof got) != sizeof got) _exit(1); return; }
  pthread_mutex_lock(&s->lock);
  while (s->given == s->taken) pthread_cond_wait(&s->more, &s->lock);
  s->taken++;
  pthread_mutex_unlock(&s->lock);
}
static void *other(void *u) { for (int i = 0; i < ROUNDS; i++) take(&b), give(&a); return u; }
int main(int n, char **v) {
  by_eventfd = n > 1 && !strcmp(v[1], "eventfd");
  a.fd = eventfd(0, 0), b.fd = eventfd(0, 0);
  pthread_t t; pthread_create(&t, 0, other, 0);
  struct timespec x, y; clock_gettime(CLOCK_MONOTONIC, &x);
  for (int i = 0; i < ROUNDS; i++) give(&b), take(&a);
  clock_gettime(CLOCK_MONOTONIC, &y); pthread_join(t, 0);
  printf("%.0f ns\n", ((y.tv_sec - x.tv_sec) * 1e9 + (y.tv_nsec - x.tv_nsec)) / ROUNDS / 2);
}
