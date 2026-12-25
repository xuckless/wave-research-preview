// examples/cores.wave in C: a pool of threads, each with an epoll of its own, and the first gives out the connections.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/epoll.h>
#include <unistd.h>
enum { MOST = 64, LONGEST = 4096 };
typedef struct { int fd; size_t len; unsigned char line[LONGEST]; } visitor;
static int64_t hash(const unsigned char *line, size_t len) {
  uint64_t h = 7;
  for (int k = 0; k < 2000; k++)
    for (size_t i = 0; i < len; i++) h = h * 31 ^ line[i];
  return (int64_t)h;
}
/// Whether the visitor stays.
static int serve(visitor *v) {
  unsigned char got[4096];
  ssize_t n = read(v->fd, got, sizeof got);
  if (n <= 0) return 0;
  for (ssize_t i = 0; i < n; i++) {
    if (got[i] != '\n') {
      if (v->len == LONGEST) return 0;
      v->line[v->len++] = got[i];
      continue;
    }
    char said[32];
    int len = snprintf(said, sizeof said, "%lld\n", (long long)hash(v->line, v->len));
    if (write(v->fd, said, (size_t)len) != len) return 0;
    v->len = 0;
  }
  return 1;
}
static void *work(void *p) {
  int ep = (int)(intptr_t)p;
  while (1) {
    struct epoll_event got[64];
    int n = epoll_wait(ep, got, 64, -1);
    for (int i = 0; i < n; i++) {
      visitor *v = got[i].data.ptr;
      if (!serve(v)) close(v->fd), free(v);
    }
  }
}
int main(void) {
  cpu_set_t set;
  sched_getaffinity(0, sizeof set, &set);
  int threads = CPU_COUNT(&set), eps[MOST], l = socket(AF_INET, SOCK_STREAM, 0);
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  socklen_t len = sizeof at;
  if (bind(l, (struct sockaddr *)&at, len) || listen(l, 1024) || getsockname(l, (struct sockaddr *)&at, &len)) return perror("listen"), 1;
  printf("port %d\n", ntohs(at.sin_port));
  fflush(stdout);
  for (int i = 0; i < threads; i++) {
    pthread_t t;
    eps[i] = epoll_create1(0);
    pthread_create(&t, 0, work, (void *)(intptr_t)eps[i]);
  }
  for (int i = 0;; i = (i + 1) % threads) {
    visitor *v = malloc(sizeof *v);
    v->fd = accept(l, 0, 0), v->len = 0;
    epoll_ctl(eps[i], EPOLL_CTL_ADD, v->fd, &(struct epoll_event){.events = EPOLLIN, .data.ptr = v});
  }
}
