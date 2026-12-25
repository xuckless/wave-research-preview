// Visitors of examples/cores.wave: each connection sends a line, waits for the answer, and sends the next.
// `visit PORT CONNECTIONS THREADS SECONDS` prints answers a second, and the time of the middle one and of the 99th in 100.
// An answer that differs from the first to the same line ends it with an error.
#include <arpa/inet.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { MOST = 256, SAMPLES = 1 << 22 };
static const char LINE[] = "the quick brown fox jumps over 1\n";
static int port, each;
static double seconds;
static _Atomic int64_t answers, count;
static uint32_t *times;
static char expected[64];

static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec; }
static void need(int true_, const char *what) { if (!true_) perror(what), exit(1); }

static int visit(void) {
  int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
  struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  need(fd >= 0 && !connect(fd, (struct sockaddr *)&to, sizeof to), "connect");
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  return fd;
}
static void ask(int fd) { need(write(fd, LINE, sizeof LINE - 1) == sizeof LINE - 1, "write"); }
static void hear(int fd) {
  char got[64];
  size_t have = 0;
  do {
    ssize_t n = read(fd, got + have, sizeof got - 1 - have);
    need(n > 0, "read");
    have += (size_t)n;
  } while (got[have - 1] != '\n');
  got[have] = 0;
  if (strcmp(got, expected)) fprintf(stderr, "wrong answer: %s", got), exit(1);
}
static void *visits(void *p) {
  (void)p;
  struct pollfd at[MOST];
  uint64_t asked[MOST], start = now(), warm = start + 300000000u, end = warm + (uint64_t)(seconds * 1e9);
  for (int i = 0; i < each; i++) at[i] = (struct pollfd){visit(), POLLIN, 0}, ask(at[i].fd), asked[i] = now();
  int64_t done = 0;
  for (uint64_t t = start; t < end;) {
    need(poll(at, (nfds_t)each, 1000) > 0, "poll");
    for (int i = 0; i < each; i++) {
      if (!at[i].revents) continue;
      hear(at[i].fd);
      t = now();
      if (t > warm) {
        int64_t k = count++;
        if (k < SAMPLES) times[k] = (uint32_t)(t - asked[i]);
        done++;
      }
      asked[i] = t;
      ask(at[i].fd);
    }
  }
  answers += done;
  return NULL;
}
static int by_time(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
  if (argc != 5) return fprintf(stderr, "visit PORT CONNECTIONS THREADS SECONDS\n"), 2;
  int threads = atoi(argv[3]);
  port = atoi(argv[1]), each = atoi(argv[2]) / threads, seconds = atof(argv[4]);
  if (each > MOST) each = MOST;
  times = malloc(SAMPLES * sizeof *times);
  need(times != NULL, "malloc");
  int first = visit();
  ask(first);
  ssize_t n = read(first, expected, sizeof expected - 1);
  need(n > 1, "read");
  close(first);
  pthread_t t[16];
  for (int i = 0; i < threads; i++) need(!pthread_create(&t[i], NULL, visits, NULL), "pthread_create");
  for (int i = 0; i < threads; i++) pthread_join(t[i], NULL);
  int64_t k = count < SAMPLES ? count : SAMPLES;
  qsort(times, (size_t)k, sizeof *times, by_time);
  printf("%.0f answers a second, middle %.0f us, 99th in 100 %.0f us\n", (double)answers / seconds, times[k / 2] / 1e3, times[k * 99 / 100] / 1e3);
}
