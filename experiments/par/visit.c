// Visitors of examples/cores.wave: each connection sends a line, waits for the answer, and sends the next.
// `visit PORT CONNECTIONS THREADS SECONDS [ONE_IN]` prints answers a second, and the time of the middle one and of the 99th
// in 100. With ONE_IN, about one line in so many is 50 times as long and gives 50 times the work. Which ones is the same in
// each run. The slowest of all is printed then as well, and the 99th in 100 of the short ones.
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
enum { SHORT, LONG, LINES };
static struct { char text[50 * sizeof LINE], expected[64]; size_t len; } lines[LINES];
static int port, each, one_in;
static double seconds;
static _Atomic int64_t answers, count;
static uint32_t *times; // the last bit says which line it was

static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec; }
static void need(int true_, const char *what) { if (!true_) perror(what), exit(1); }

static int visit(void) {
  int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
  struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons((uint16_t)port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  need(fd >= 0 && !connect(fd, (struct sockaddr *)&to, sizeof to), "connect");
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  return fd;
}
static void ask(int fd, int line) { need(write(fd, lines[line].text, lines[line].len) == (ssize_t)lines[line].len, "write"); }
static int choose(uint64_t *seed) {
  *seed ^= *seed << 13, *seed ^= *seed >> 7, *seed ^= *seed << 17;
  return one_in && *seed % (uint64_t)one_in == 0 ? LONG : SHORT;
}
static void hear(int fd, int line) {
  char got[64];
  size_t have = 0;
  do {
    ssize_t n = read(fd, got + have, sizeof got - 1 - have);
    need(n > 0, "read");
    have += (size_t)n;
  } while (got[have - 1] != '\n');
  got[have] = 0;
  if (strcmp(got, lines[line].expected)) fprintf(stderr, "wrong answer: %s", got), exit(1);
}
static void *visits(void *p) {
  uint64_t seed = 0x9e3779b97f4a7c15u * (uint64_t)(intptr_t)p;
  int asks[MOST];
  struct pollfd at[MOST];
  uint64_t asked[MOST], start = now(), warm = start + 300000000u, end = warm + (uint64_t)(seconds * 1e9);
  for (int i = 0; i < each; i++) at[i] = (struct pollfd){visit(), POLLIN, 0}, ask(at[i].fd, asks[i] = choose(&seed)), asked[i] = now();
  int64_t done = 0;
  for (uint64_t t = start; t < end;) {
    need(poll(at, (nfds_t)each, 1000) > 0, "poll");
    for (int i = 0; i < each; i++) {
      if (!at[i].revents) continue;
      hear(at[i].fd, asks[i]);
      t = now();
      if (t > warm) {
        int64_t k = count++;
        if (k < SAMPLES) times[k] = ((uint32_t)(t - asked[i]) & ~1u) | (uint32_t)asks[i];
        done++;
      }
      asked[i] = t;
      ask(at[i].fd, asks[i] = choose(&seed));
    }
  }
  answers += done;
  return NULL;
}
static int by_time(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
  if (argc != 5 && argc != 6) return fprintf(stderr, "visit PORT CONNECTIONS THREADS SECONDS [ONE_IN]\n"), 2;
  int threads = atoi(argv[3]);
  port = atoi(argv[1]), each = atoi(argv[2]) / threads, seconds = atof(argv[4]), one_in = argc == 6 ? atoi(argv[5]) : 0;
  if (each > MOST) each = MOST;
  times = malloc(SAMPLES * sizeof *times);
  need(times != NULL, "malloc");
  for (int l = 0; l < LINES; l++) {
    for (int i = 0; i < (l == LONG ? 50 : 1); i++) memcpy(lines[l].text + lines[l].len, LINE, sizeof LINE - 2), lines[l].len += sizeof LINE - 2;
    lines[l].text[lines[l].len++] = '\n';
    int first = visit();
    ask(first, l);
    need(read(first, lines[l].expected, sizeof lines[l].expected - 1) > 1, "read");
    close(first);
  }
  pthread_t t[16];
  for (int i = 0; i < threads; i++) need(!pthread_create(&t[i], NULL, visits, (void *)(intptr_t)(i + 1)), "pthread_create");
  for (int i = 0; i < threads; i++) pthread_join(t[i], NULL);
  int64_t k = count < SAMPLES ? count : SAMPLES;
  qsort(times, (size_t)k, sizeof *times, by_time);
  printf("%.0f answers a second, middle %.0f us, 99th in 100 %.0f us", (double)answers / seconds, times[k / 2] / 1e3, times[k * 99 / 100] / 1e3);
  if (one_in) {
    double slowest = times[k - 1] / 1e3;
    int64_t few = 0;
    for (int64_t i = 0; i < k; i++) if ((times[i] & 1) == SHORT) times[few++] = times[i];
    printf(", slowest %.0f us, 99th in 100 of the short ones %.0f us, %.2f in 100 long", slowest, few ? times[few * 99 / 100] / 1e3 : 0, 100.0 * (double)(k - few) / (double)k);
  }
  puts("");
}
