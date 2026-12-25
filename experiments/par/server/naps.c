// 4,000 naps of 1 ms, 16 at a time for each thread, five times over: a timer of the system for each, and epoll.
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/timerfd.h>
#include <time.h>
#include <unistd.h>
enum { HANDS = 16, NAPS = 4000, MOST = 64 };
static _Atomic int64_t next;
static int nap(int fd) {
  if (next++ >= NAPS) return 0;
  return !timerfd_settime(fd, 0, &(struct itimerspec){.it_value.tv_nsec = 1000000}, 0);
}
static void *work(void *unused) {
  int ep = epoll_create1(0), under_way = 0, fds[HANDS];
  for (int i = 0; i < HANDS; i++) {
    fds[i] = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK);
    epoll_ctl(ep, EPOLL_CTL_ADD, fds[i], &(struct epoll_event){.events = EPOLLIN, .data.fd = fds[i]});
    under_way += nap(fds[i]);
  }
  while (under_way) {
    struct epoll_event got[HANDS];
    int n = epoll_wait(ep, got, HANDS, -1);
    for (int i = 0; i < n; i++) {
      uint64_t times;
      if (read(got[i].data.fd, &times, sizeof times) != sizeof times) continue;
      if (!nap(got[i].data.fd)) under_way--;
    }
  }
  for (int i = 0; i < HANDS; i++) close(fds[i]);
  close(ep);
  return unused;
}
int main(void) {
  cpu_set_t set;
  sched_getaffinity(0, sizeof set, &set);
  int threads = CPU_COUNT(&set);
  for (int round = 0; round < 5; round++) {
    struct timespec x, y;
    clock_gettime(CLOCK_MONOTONIC, &x);
    next = 0;
    pthread_t t[MOST];
    for (int i = 0; i < threads; i++) pthread_create(&t[i], 0, work, 0);
    for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
    clock_gettime(CLOCK_MONOTONIC, &y);
    printf("%.0f\n", (y.tv_sec - x.tv_sec) * 1e6 + (y.tv_nsec - x.tv_nsec) / 1e3);
  }
}
