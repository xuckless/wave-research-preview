// regreSSHion, CVE-2024-6387: sshd's SIGALRM handler for the login grace time called syslog(), which is not
// async-signal-safe: it may call malloc. When the alarm lands while the main code is inside malloc, the allocator's
// state is changed twice at once. glibc's malloc is replaced here by a small free-list allocator, because macOS's own
// copes with this; the alarm fires every 50 microseconds. The handler keeps its log line until the main code sends it.
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/time.h>

enum { SLOTS = 64 };
static char heap[SLOTS][64];
static volatile int next_free[SLOTS], head = 0;

static void *my_malloc(void) {
  int slot = head;
  if (slot < 0) return 0;
  for (volatile int k = 0; k < 200; k++) {} // glibc's malloc does far more work between reading and updating its lists
  head = next_free[slot];
  return heap[slot];
}
static void my_free(void *p) {
  int slot = (int)(((char(*)[64])p) - heap);
  next_free[slot] = head;
  head = slot;
}

static void *volatile pending;   // the log line the handler made
static volatile sig_atomic_t fired;
static void grace_alarm(int sig) {
  (void)sig;
  if (pending) return;
  char *line = my_malloc();       // what syslog() may do
  if (line) strcpy(line, "Timeout before authentication");
  pending = line;
  fired++;
}

int main(void) {
  for (int i = 0; i < SLOTS; i++) next_free[i] = i + 1 < SLOTS ? i + 1 : -1;
  signal(SIGALRM, grace_alarm);
  setitimer(ITIMER_REAL, &(struct itimerval){{0, 50}, {0, 50}}, 0);
  for (long round = 0; round < 5000000; round++) {
    char *mine = my_malloc();
    strcpy(mine, "session key");
    sigset_t all, old;
    sigfillset(&all);
    sigprocmask(SIG_BLOCK, &all, &old);
    if (pending == mine) { printf("heap corrupted after %d alarms: the handler and the main code got the same block\n", (int)fired); return 1; }
    if (pending) my_free(pending), pending = 0;
    sigprocmask(SIG_SETMASK, &old, 0);
    my_free(mine);
  }
  printf("no corruption seen in %d alarms\n", (int)fired);
  return 0;
}
