// What the C server and the load generator ask of the system, for macOS and Linux: a queue that tells which sockets can go
// on, the time, and what another process has used.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libproc.h>
#include <mach/mach_time.h>
#include <sys/event.h>
#else
#include <sys/epoll.h>
#endif

#define MOST_EVENTS 256

/// `of` is what the socket was added with. One that broke can read and write, and is told why when it does.
typedef struct { void *of; int reads, writes; } event;

static inline void need(int done, const char *what) {
  if (done < 0) perror(what), exit(1);
}

#ifdef __APPLE__
static inline int queue_new(void) {
  int queue = kqueue();
  need(queue, "kqueue");
  return queue;
}
static inline void queue_set(int queue, int fd, void *of, int reads, int writes, int how) {
  struct kevent change[2];
  EV_SET(&change[0], fd, EVFILT_READ, how | (reads ? EV_ENABLE : EV_DISABLE), 0, 0, of);
  EV_SET(&change[1], fd, EVFILT_WRITE, how | (writes ? EV_ENABLE : EV_DISABLE), 0, 0, of);
  need(kevent(queue, change, 2, NULL, 0, NULL), "kevent");
}
static inline void queue_add(int queue, int fd, void *of) { queue_set(queue, fd, of, 1, 0, EV_ADD); }
static inline void queue_watch(int queue, int fd, void *of, int reads, int writes) { queue_set(queue, fd, of, reads, writes, 0); }
#else
static inline int queue_new(void) {
  int queue = epoll_create1(EPOLL_CLOEXEC);
  need(queue, "epoll_create1");
  return queue;
}
static inline void queue_set(int queue, int fd, void *of, int reads, int writes, int how) {
  struct epoll_event change = {.events = (reads ? EPOLLIN : 0) | (writes ? EPOLLOUT : 0), .data.ptr = of};
  need(epoll_ctl(queue, how, fd, &change), "epoll_ctl");
}
static inline void queue_add(int queue, int fd, void *of) { queue_set(queue, fd, of, 1, 0, EPOLL_CTL_ADD); }
static inline void queue_watch(int queue, int fd, void *of, int reads, int writes) { queue_set(queue, fd, of, reads, writes, EPOLL_CTL_MOD); }
#endif

/// Waits for `ms`, or for ever when that is -1.
static inline int queue_wait(int queue, event *events, int ms) {
#ifdef __APPLE__
  struct kevent got[MOST_EVENTS];
  struct timespec limit = {.tv_sec = ms / 1000, .tv_nsec = ms % 1000 * 1000000L};
  int count = kevent(queue, NULL, 0, got, MOST_EVENTS, ms < 0 ? NULL : &limit);
  for (int i = 0; i < count; i++) events[i] = (event){got[i].udata, got[i].filter == EVFILT_READ, got[i].filter == EVFILT_WRITE};
#else
  struct epoll_event got[MOST_EVENTS];
  int count = epoll_wait(queue, got, MOST_EVENTS, ms);
  for (int i = 0; i < count; i++) {
    int broke = got[i].events & (EPOLLERR | EPOLLHUP);
    events[i] = (event){got[i].data.ptr, broke || got[i].events & EPOLLIN, broke || got[i].events & EPOLLOUT};
  }
#endif
  return count;
}

static inline uint64_t clock_ns(clockid_t clock) {
  struct timespec t;
  need(clock_gettime(clock, &t), "clock_gettime");
  return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}
static inline uint64_t now(void) {
#ifdef __APPLE__
  return clock_ns(CLOCK_UPTIME_RAW);
#else
  return clock_ns(CLOCK_MONOTONIC);
#endif
}

/// Seconds of CPU that another process has used, user and system.
static inline double cpu_of(int pid) {
#ifdef __APPLE__
  struct rusage_info_v4 usage;
  mach_timebase_info_data_t base;
  mach_timebase_info(&base);
  need(proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&usage), "proc_pid_rusage");
  return (double)(usage.ri_user_time + usage.ri_system_time) * base.numer / base.denom / 1e9;
#else
  clockid_t clock;
  need(-clock_getcpuclockid(pid, &clock), "clock_getcpuclockid");
  return (double)clock_ns(clock) / 1e9;
#endif
}
