// What `kit.c` and `busy.c` share. Each case is one run of the program, named by its argument.
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

static inline void not_so(const char *file, int line, const char *what) { fprintf(stderr, "%s:%d: not so: %s\n", file, line, what), _Exit(1); }
#define CHECK(X) ((X) ? (void)0 : not_so(__FILE__, __LINE__, #X))

typedef struct { const char *name; void (*run)(void); } one_case;

/// The seconds after which a case is taken to hang.
enum { HANGS = 360 };

static inline int run_case(const one_case *all, size_t count, int argc, char **argv) {
  CHECK(argc == 2);
  // A case that hangs is wrong. A busy machine takes long for one that does not, so one that forks begins this time again
  // with each child that has ended, and lib.py waits longer than this.
  alarm(HANGS);
  for (size_t i = 0; i < count; i++)
    if (!strcmp(all[i].name, argv[1])) return all[i].run(), 0;
  CHECK(!"a case of this name");
  return 1;
}

typedef void *(*body)(void *);

/// Runs `run` on `count` threads at once, whose stacks have `stack` bytes, or what is usual for 0.
static inline void on_threads(int count, size_t stack, body run) {
  pthread_t threads[64];
  pthread_attr_t how;
  CHECK(!pthread_attr_init(&how) && (!stack || !pthread_attr_setstacksize(&how, stack)));
  for (int i = 0; i < count; i++) CHECK(!pthread_create(&threads[i], &how, run, (void *)(size_t)i));
  for (int i = 0; i < count; i++) CHECK(!pthread_join(threads[i], NULL));
  pthread_attr_destroy(&how);
}

/// Runs `run` in a child, while other threads of this process are busy, and it has to come to its end.
static inline void in_child(void (*run)(void)) {
  pid_t child = fork();
  CHECK(child >= 0);
  // Shorter, so that the parent is there to say which way the child ended.
  if (!child) alarm(HANGS - 60), run(), _Exit(0);
  int status;
  CHECK(waitpid(child, &status, 0) == child);
  if (status) fprintf(stderr, "the child ended with %x\n", status);
  CHECK(status == 0);
  // It goes on, so it does not hang.
  alarm(HANGS);
}

/// How each signal is handled, and which are held back.
typedef struct { struct sigaction how[32]; sigset_t held; stack_t other; } signals;
static inline signals signals_now(void) {
  signals now;
  memset(&now, 0, sizeof now);
  for (int s = 1; s < 32; s++) sigaction(s, NULL, &now.how[s]);
  pthread_sigmask(SIG_SETMASK, NULL, &now.held);
  sigaltstack(NULL, &now.other);
  return now;
}
static inline void same_signals(const signals *a, const signals *b) {
  for (int s = 1; s < 32; s++) CHECK(a->how[s].sa_handler == b->how[s].sa_handler && sigismember(&a->held, s) == sigismember(&b->held, s));
  CHECK(a->other.ss_sp == b->other.ss_sp && a->other.ss_flags == b->other.ss_flags);
}

/// The most memory that this process had so far, in bytes.
static inline long most_memory(void) {
#ifdef __APPLE__
  struct rusage used;
  getrusage(RUSAGE_SELF, &used);
  return used.ru_maxrss;
#else
  // Linux counts what the program that started this one had into `ru_maxrss`.
  char line[256];
  long most = -1;
  FILE *status = fopen("/proc/self/status", "r");
  CHECK(status);
  while (most < 0 && fgets(line, sizeof line, status)) sscanf(line, "VmHWM: %ld", &most);
  fclose(status);
  CHECK(most >= 0);
  return most * 1024;
#endif
}
