// Check-then-act with a pause in between. Every access is under the lock, so ThreadSanitizer sees no data race, and the
// balance still goes below zero: a logic race (CWE-367).
#include <pthread.h>
#include <stdio.h>
#include <unistd.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static long balance = 100;

static long read_balance(void) { pthread_mutex_lock(&lock); long b = balance; pthread_mutex_unlock(&lock); return b; }
static void take(long amount) { pthread_mutex_lock(&lock); balance -= amount; pthread_mutex_unlock(&lock); }

static void *withdraw(void *unused) {
  (void)unused;
  if (read_balance() >= 80) {
    usleep(10000); // an await: another request runs here
    take(80);
  }
  return 0;
}

int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, withdraw, 0);
  pthread_create(&b, 0, withdraw, 0);
  pthread_join(a, 0), pthread_join(b, 0);
  printf("balance %ld\n", balance);
  return 0;
}
