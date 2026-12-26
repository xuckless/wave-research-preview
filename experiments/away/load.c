// load PORT SECONDS  SHORT_CONNECTIONS SHORT_RATE  LONG_CONNECTIONS LONG_RATE LONG_PATH
//
// Two kinds of requests, each on connections of its own. A rate is for all of a kind in a second, and zero asks again at once.
// With a rate each time counts from when the request was due, so a server that stands still is not asked less.
#include <arpa/inet.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef struct { const char *path; double every, first; double *took; long count, room, bad; } client;
static int port;
static double begins, ends;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }
static void sleep_until(double at) {
  double left = at - now();
  if (left > 0) nanosleep(&(struct timespec){(time_t)left, (long)((left - (time_t)left) * 1e9)}, NULL);
}
static void *asks(void *with) {
  client *c = with;
  char ask[256], got[4096];
  int size = snprintf(ask, sizeof ask, "GET %s HTTP/1.1\r\nHost: a\r\n\r\n", c->path), one = 1;
  int s = socket(AF_INET, SOCK_STREAM, 0);
  struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  if (connect(s, (struct sockaddr *)&to, sizeof to)) return perror("connect"), exit(1), NULL;
  for (double due = begins + c->first;; due += c->every) {
    if (c->every > 0) sleep_until(due); else due = now();
    if (due >= ends) break;
    if (write(s, ask, size) != size) exit(1);
    // All answers of the trial come in one piece.
    ssize_t n = read(s, got, sizeof got);
    if (n < 12) return fprintf(stderr, "the server left\n"), exit(1), NULL;
    c->bad += memcmp(got + 9, "200", 3) != 0;
    if (c->count == c->room) c->took = realloc(c->took, (c->room = c->room * 2 + 1024) * sizeof(double));
    c->took[c->count++] = now() - due;
  }
  return close(s), NULL;
}
static int by_size(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

int main(int count, char **args) {
  if (count != 8) return 2;
  port = atoi(args[1]);
  static client all[1024];
  pthread_t threads[1024];
  int many[2] = {atoi(args[3]), atoi(args[5])}, n = 0;
  double rate[2] = {atof(args[4]), atof(args[6])};
  begins = now() + 0.1, ends = begins + atof(args[2]);
  for (int k = 0; k < 2; k++)
    for (int i = 0; i < many[k]; i++, n++) {
      double every = rate[k] > 0 ? many[k] / rate[k] : 0;
      all[n] = (client){.path = k ? args[7] : "/", .every = every, .first = every * i / many[k]};
      pthread_create(&threads[n], NULL, asks, &all[n]);
    }
  for (int i = 0; i < n; i++) pthread_join(threads[i], NULL);
  for (int k = 0, at = 0; k < 2; at += many[k++]) {
    long sum = 0, bad = 0;
    for (int i = at; i < at + many[k]; i++) sum += all[i].count, bad += all[i].bad;
    double *took = malloc((sum + 1) * sizeof(double));
    long to = 0;
    for (int i = at; i < at + many[k]; i++) for (long j = 0; j < all[i].count; j++) took[to++] = all[i].took[j];
    qsort(took, sum, sizeof(double), by_size);
#define PART(P) (sum ? took[(long)((sum - 1) * (P))] * 1e3 : 0)
    // How many, how many that did not go well, and in ms the middle, the slowest hundredth, thousandth and the slowest.
    printf("%ld %ld %.3f %.3f %.3f %.3f\n", sum, bad, PART(0.5), PART(0.99), PART(0.999), PART(1.0));
  }
  return 0;
}
