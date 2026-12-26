// A program that calls two libraries written in Wave, whose C goes wrong. Each word is a case that tells.py knows.
#include "given.h"
#include "other.h"
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static void both(void) { given_tell_crashes(), other_tell_crashes(), given_tell_crashes(); }

static sigjmp_buf back;
static void recovers(int which, siginfo_t *info, void *context) {
  (void)info, (void)context;
  sigset_t now;
  sigprocmask(SIG_BLOCK, NULL, &now);
  // As the system does it: its own signal waits, and those that it asked for.
  if (!sigismember(&now, which) || !sigismember(&now, SIGUSR1)) _exit(4);
  siglongjmp(back, 1);
}
static void theirs(int which) { (void)which, (void)!write(2, "theirs\n", 7), _exit(9); }

static void *harms(void *unused) { return (void)unused, given_harm(0), NULL; }
static void never(int which) { (void)which, _exit(5); }

int main(int count, char **args) {
  if (count < 2) return 2;
  const char *word = args[1];
#define WORD(name) if (!strcmp(word, name))
  WORD("untold") given_harm(0);
  WORD("given") both(), given_harm(0);
  WORD("other") both(), other_spoil(2);
  WORD("aborts") both(), given_harm(1);
  WORD("in wave") both(), given_sum((const int64_t *)64, 3);
  WORD("called back") both(), given_back();
  // What goes wrong outside of both is not theirs.
  WORD("host") both(), *(volatile int *)16 = 1;
  WORD("host aborts") both(), abort();
  WORD("listens") signal(SIGSEGV, theirs), both(), given_harm(0);
  WORD("recovers") {
    struct sigaction act = {.sa_sigaction = recovers, .sa_flags = SA_SIGINFO};
    sigaddset(&act.sa_mask, SIGUSR1);
    sigaction(SIGSEGV, &act, NULL);
    signal(SIGALRM, never);
    alarm(1000);
    both();
    for (volatile int i = 0; i < 3; i++) if (!sigsetjmp(back, 1)) i == 1 ? (void)(*(volatile int *)16 = 1) : (void)given_harm(0);
    // The alarm is still that of the program.
    unsigned left = alarm(0);
    if (left < 900 || left > 1000 || signal(SIGALRM, SIG_DFL) != never) return 6;
    puts("still here");
    return 0;
  }
  WORD("together") {
    pthread_t threads[4];
    both();
    for (int i = 0; i < 4; i++) pthread_create(&threads[i], NULL, harms, NULL);
    for (int i = 0; i < 4; i++) pthread_join(threads[i], NULL);
  }
  return 3;
}
