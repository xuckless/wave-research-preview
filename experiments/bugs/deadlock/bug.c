// Lock-order deadlock: two threads take two mutexes in opposite orders. The program gives up after two seconds and says
// so, instead of hanging.
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <unistd.h>

static pthread_mutex_t accounts = PTHREAD_MUTEX_INITIALIZER, journal = PTHREAD_MUTEX_INITIALIZER;
static atomic_int finished;

static void *transfer(void *unused) {
  (void)unused;
  pthread_mutex_lock(&accounts);
  usleep(100000);
  pthread_mutex_lock(&journal);
  pthread_mutex_unlock(&journal), pthread_mutex_unlock(&accounts);
  finished++;
  return 0;
}

static void *audit(void *unused) {
  (void)unused;
  pthread_mutex_lock(&journal);
  usleep(100000);
  pthread_mutex_lock(&accounts);
  pthread_mutex_unlock(&accounts), pthread_mutex_unlock(&journal);
  finished++;
  return 0;
}

int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, transfer, 0);
  pthread_create(&b, 0, audit, 0);
  for (int i = 0; i < 20 && finished < 2; i++) usleep(100000);
  if (finished < 2) { printf("deadlocked: still waiting after 2 s\n"); fflush(stdout); _exit(3); }
  printf("done\n");
  return 0;
}
