// Can one READABLE of libratev wait for everything about a child at once: its output, room for its input, and its end?
// Its pipes and its process hang in one kqueue, or on Linux in one epoll with a pidfd, and the driver waits for the number
// of that. `proc` rests on this. Each row below is a way in which it could go wrong. From the top of the repository:
//
//   mkdir -p target/child && cd target/child && L=../../vendor/libratev
//   macOS: clang -std=gnu11 -g -I$L ../../experiments/async/child.c $L/{common,socket,posix,version,kqueue}.c -o child && ./child
//   Linux: clang -std=gnu11 -g -I$L -c ../../experiments/async/child.c $L/{common,socket,posix,version,epoll,uring}.c &&
//          clang *.o -pthread -o child && RATEV_BACKEND=uring ./child && RATEV_BACKEND=epoll ./child
#define _GNU_SOURCE
#include "ratev.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/event.h>
#else
#include <sys/epoll.h>
#include <sys/syscall.h>
#endif

extern char **environ;
#define MUST(X) ((X) ? (void)0 : (printf("line %d: %s: %s\n", __LINE__, #X, strerror(errno)), exit(1)))
enum { SECOND = 1000000000 };

typedef struct { pid_t pid; int in, out, watch, process; } child;

/// `sh -c script`, with a pipe on 0 and on 1.
static child start(const char *script) {
  int in[2], out[2];
  MUST(!pipe(in) && !pipe(out));
  for (int i = 0; i < 2; i++) MUST(!fcntl(in[i], F_SETFD, FD_CLOEXEC) && !fcntl(out[i], F_SETFD, FD_CLOEXEC));
  posix_spawn_file_actions_t files;
  posix_spawn_file_actions_init(&files);
  posix_spawn_file_actions_adddup2(&files, in[0], 0);
  posix_spawn_file_actions_adddup2(&files, out[1], 1);
  child c = {.in = in[1], .out = out[0], .process = -1};
  MUST(!posix_spawn(&c.pid, "/bin/sh", &files, NULL, (char *[]){"sh", "-c", (char *)script, NULL}, environ));
  posix_spawn_file_actions_destroy(&files);
  close(in[0]), close(out[1]);
  MUST(!fcntl(c.in, F_SETFL, O_NONBLOCK) && !fcntl(c.out, F_SETFL, O_NONBLOCK));
  return c;
}

/// `room` also wakes when the child's input has room.
static void watch(child *c, bool room) {
#ifdef __APPLE__
  MUST((c->watch = kqueue()) >= 0);
  struct kevent e;
  EV_SET(&e, c->out, EVFILT_READ, EV_ADD, 0, 0, NULL);
  MUST(!kevent(c->watch, &e, 1, NULL, 0, NULL));
  EV_SET(&e, c->in, EVFILT_WRITE, EV_ADD, 0, 0, NULL);
  if (room) MUST(!kevent(c->watch, &e, 1, NULL, 0, NULL));
  EV_SET(&e, c->pid, EVFILT_PROC, EV_ADD, NOTE_EXIT, 0, NULL);
  if (kevent(c->watch, &e, 1, NULL, 0, NULL)) { MUST(errno == ESRCH); printf("    (the end of a child that has ended is ESRCH)\n"); }
#else
  MUST((c->watch = epoll_create1(EPOLL_CLOEXEC)) >= 0);
  MUST((c->process = (int)syscall(SYS_pidfd_open, c->pid, 0)) >= 0);
  MUST(!epoll_ctl(c->watch, EPOLL_CTL_ADD, c->out, &(struct epoll_event){.events = EPOLLIN}));
  if (room) MUST(!epoll_ctl(c->watch, EPOLL_CTL_ADD, c->in, &(struct epoll_event){.events = EPOLLOUT}));
  MUST(!epoll_ctl(c->watch, EPOLL_CTL_ADD, c->process, &(struct epoll_event){.events = EPOLLIN}));
#endif
}

static void forget(const child *c, int fd) {
#ifdef __APPLE__
  struct kevent e;
  EV_SET(&e, fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
  MUST(!kevent(c->watch, &e, 1, NULL, 0, NULL));
#else
  MUST(!epoll_ctl(c->watch, EPOLL_CTL_DEL, fd, NULL));
#endif
}

static int64_t driver;
static uint64_t asked;
static void ask(const child *c) { MUST(!ratev_driver_push(driver, &(struct ratev_op){.opcode = RATEV_READABLE, .fd = c->watch, .user = ++asked}, NULL, 0)); }
/// The answer to the last question, or `INT32_MIN` if none came in time.
static int answer(int64_t patience) {
  uint64_t end = ratev_clock_ns() + (uint64_t)patience;
  for (;;) {
    uint64_t now = ratev_clock_ns();
    struct ratev_done done;
    int got = ratev_driver_poll(driver, &done, 1, 1, 0, now < end ? (int64_t)(end - now) : 0);
    if (got == 1 && done.user == asked) return done.result;
    if (now >= end) return INT32_MIN;
  }
}
static int wakes(const child *c) { return ask(c), answer(5LL * SECOND); }
static bool sleeps(const child *c) {
  ask(c);
  bool silent = answer(SECOND / 5) == INT32_MIN;
  uint64_t of = asked;
  MUST(!ratev_driver_push(driver, &(struct ratev_op){.opcode = RATEV_CANCEL, .addr = of}, NULL, 0));
  return silent && answer(SECOND) == -RATEV_ECANCELED;
}
static int64_t take(const child *c) { char b[1 << 16]; int64_t n = read(c->out, b, sizeof b); return n < 0 ? -errno : n; }
/// What is ready, by asking the kqueue or epoll itself. A kqueue inside another goes on saying that it is ready after the
/// output was read, until somebody asks it: without this the driver's wait would come back at once for ever.
static int look(const child *c) {
#ifdef __APPLE__
  struct kevent e[3];
  return kevent(c->watch, NULL, 0, e, 3, &(struct timespec){0});
#else
  struct epoll_event e[3];
  return epoll_wait(c->watch, e, 3, 0);
#endif
}
/// The code that it exits with, or minus the signal that killed it.
static int status(child *c) {
  int s;
  MUST(waitpid(c->pid, &s, 0) == c->pid);
  close(c->in), close(c->out);
  if (c->process >= 0) close(c->process);
  ratev_close(c->watch);
  return WIFEXITED(s) ? WEXITSTATUS(s) : -WTERMSIG(s);
}

static int bad;
static void row(const char *what, bool holds) { printf("%s %s\n", holds ? "ok   " : "WRONG", what); bad += !holds; }

int main(void) {
  signal(SIGPIPE, SIG_IGN);
  MUST((driver = ratev_driver_open(64)) >= 0);
  struct ratev_info info;
  ratev_driver_info(driver, &info, sizeof info);
  printf("backend %u, fallback %d\n", info.backend, info.fallback);

  child c = start("read x; echo hi; read x; exit 3");
  watch(&c, false);
  row("nothing happens: it sleeps, and is called back", sleeps(&c));
  MUST(write(c.in, "\n", 1) == 1);
  row("output wakes it", wakes(&c) > 0);
  row("output that was not taken wakes it again", wakes(&c) > 0);
  row("the output is there", take(&c) == 3);
  int again = 0;
  while (again < 100 && !sleeps(&c)) again++;
  printf("    (output that was taken wakes it %d times more%s)\n", again, again == 100 ? ", without end" : "");
  row("nothing is ready then", look(&c) == 0);
  row("and once it was asked, it sleeps", sleeps(&c));
  ask(&c);
  row("still silent", answer(SECOND / 10) == INT32_MIN);
  MUST(write(c.in, "\n", 1) == 1);
  row("the end wakes it while it waits", answer(5LL * SECOND) > 0);
  row("the end wakes it again", wakes(&c) > 0);
  row("the ending is right", status(&c) == 3);

  // The end alone: a grandchild holds the pipe, so there is no end of the output.
  c = start("sleep 2 & exit 4");
  watch(&c, false);
  row("the end alone wakes it", wakes(&c) > 0);
  row("while a grandchild holds the pipe", take(&c) == -EAGAIN);
  row("the ending is right", status(&c) == 4);

  c = start("exit 5");
  usleep(300000);
  watch(&c, false);
  row("a child that ended before it was watched wakes it", wakes(&c) > 0);
  row("the ending is right", status(&c) == 5);

  // The end of the output while the child lives on. It would wake the driver for ever, so it is no longer watched.
  c = start("exec >&-; sleep 1; exit 6");
  watch(&c, false);
  row("the end of the output wakes it", wakes(&c) > 0 && take(&c) == 0);
  row("and again, as long as it is watched", wakes(&c) > 0 && take(&c) == 0);
  forget(&c, c.out);
  look(&c);
  row("once it is not, it sleeps", sleeps(&c));
  row("the end wakes it then", wakes(&c) > 0);
  row("the ending is right", status(&c) == 6);

  // Room in the pipe to its input.
  static char much[1 << 20];
  c = start("sleep 0.5; cat > /dev/null");
  while (write(c.in, much, sizeof much) > 0);
  watch(&c, true);
  row("no room does not wake it", sleeps(&c));
  row("room wakes it", wakes(&c) > 0 && write(c.in, much, 1) == 1);
  kill(c.pid, SIGKILL);
  row("a killed child", status(&c) == -SIGKILL);

  // The same number of a descriptor for one child after the other.
  int right = 0;
  for (int i = 0; i < 200; i++) {
    c = start("echo x");
    watch(&c, false);
    int64_t got = 0;
    while (got < 2 && wakes(&c) > 0) { int64_t n = take(&c); if (n > 0) got += n; }
    right += got == 2 && status(&c) == 0;
  }
  row("200 children, one after the other", right == 200);

  child many[16];
  for (int i = 0; i < 16; i++) many[i] = start("read x; exit 0"), watch(&many[i], false), ask(&many[i]);
  uint64_t first = asked - 15, seen = 0;
  for (int i = 15; i >= 0; i--) {
    MUST(write(many[i].in, "\n", 1) == 1);
    struct ratev_done done = {0};
    for (int k = 0; k < 50 && !done.user; k++) ratev_driver_poll(driver, &done, 1, 1, 0, SECOND / 10);
    seen += done.user == first + (uint64_t)i;
  }
  for (int i = 0; i < 16; i++) status(&many[i]);
  row("16 at once, each wakes its own", seen == 16);
  ratev_driver_close(driver);
  return printf("%s\n", bad ? "WRONG" : "all right") < 0 || bad;
}
