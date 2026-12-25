// The C rival: kqueue by hand. `server echo|http|wrong one|all` listens on a free loopback port and prints it.
// `all` is one kqueue and one thread per core; the first thread also accepts and deals the connections out.
// `wrong` is an echo that spoils a byte, to show that the load generator notices.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/event.h>
#include <sys/socket.h>
#include <unistd.h>

#define BUFFER 16384 // the same in all three servers
#define MOST_THREADS 64

static const char REPLY[] = "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 13\r\n\r\nHello, World!";

typedef struct {
  int fd;
  size_t have;     // bytes in `in` that no reply has been made for
  const char *out; // what is still to be written
  size_t left;
  char in[BUFFER];
} conn;

// Turns what has arrived into the next thing to write. False when more must arrive first.
static int echo(conn *c) {
  c->out = c->in;
  c->left = c->have;
  c->have = 0;
  return c->left > 0;
}

static int wrong(conn *c) {
  if (c->have > 1) c->in[c->have - 1] ^= 1;
  return echo(c);
}

// Minimal HTTP: any request without a body gets the same reply. Nothing of the request is checked.
static int http(conn *c) {
  char *end = memmem(c->in, c->have, "\r\n\r\n", 4);
  if (!end) return 0;
  size_t used = (size_t)(end + 4 - c->in);
  memmove(c->in, c->in + used, c->have - used);
  c->have -= used;
  c->out = REPLY;
  c->left = sizeof REPLY - 1;
  return 1;
}

static const struct { const char *name; int (*next)(conn *); } MODES[] = {{"echo", echo}, {"http", http}, {"wrong", wrong}};

static int (*next)(conn *);
static int listener, workers = 1, queues[MOST_THREADS];

static void die(const char *what) {
  perror(what);
  exit(1);
}

static void drop(conn *c) {
  close(c->fd); // also takes it out of the kqueue
  free(c);
}

// Only one of the two filters is on at a time: reading, or waiting for room to write.
static void watch(int kq, conn *c, int writing) {
  struct kevent change[2];
  EV_SET(&change[0], c->fd, EVFILT_READ, writing ? EV_DISABLE : EV_ENABLE, 0, 0, c);
  EV_SET(&change[1], c->fd, EVFILT_WRITE, writing ? EV_ENABLE : EV_DISABLE, 0, 0, c);
  if (kevent(kq, change, 2, NULL, 0, NULL) < 0) die("kevent");
}

// Writes what it can, then makes and writes further replies. 1: all written, 0: the socket is full, -1: broken.
static int flush(conn *c) {
  do {
    while (c->left > 0) {
      ssize_t n = write(c->fd, c->out, c->left);
      if (n < 0) return errno == EAGAIN ? 0 : -1;
      c->out += n;
      c->left -= (size_t)n;
    }
  } while (next(c));
  return 1;
}

static void take(void) {
  int fd = accept(listener, NULL, NULL);
  if (fd < 0) return;
  int on = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on);
  fcntl(fd, F_SETFL, O_NONBLOCK);
  conn *c = calloc(1, sizeof *c);
  if (!c) die("calloc");
  c->fd = fd;
  static int turn;
  struct kevent change[2];
  EV_SET(&change[0], fd, EVFILT_READ, EV_ADD, 0, 0, c);
  EV_SET(&change[1], fd, EVFILT_WRITE, EV_ADD | EV_DISABLE, 0, 0, c);
  if (kevent(queues[turn++ % workers], change, 2, NULL, 0, NULL) < 0) die("kevent");
}

static void *serve(void *queue) {
  int kq = *(int *)queue;
  struct kevent events[256];
  for (;;) {
    int count = kevent(kq, NULL, 0, events, 256, NULL);
    for (int i = 0; i < count; i++) {
      conn *c = events[i].udata;
      if (!c) {
        take();
        continue;
      }
      int writing = events[i].filter == EVFILT_WRITE;
      if (!writing) {
        ssize_t n = read(c->fd, c->in + c->have, BUFFER - c->have);
        if (n < 0 && errno == EAGAIN) continue;
        if (n <= 0) {
          drop(c);
          continue;
        }
        c->have += (size_t)n;
      }
      int done = flush(c);
      if (done < 0 || (done && c->have == BUFFER)) drop(c); // the second: a request head that does not fit
      else if (writing == done) watch(kq, c, !done);
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  for (size_t i = 0; argc == 3 && i < sizeof MODES / sizeof *MODES; i++)
    if (!strcmp(argv[1], MODES[i].name)) next = MODES[i].next;
  if (!next) return fprintf(stderr, "usage: server echo|http|wrong one|all\n"), 2;
  if (!strcmp(argv[2], "all")) workers = (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (workers > MOST_THREADS) workers = MOST_THREADS;
  signal(SIGPIPE, SIG_IGN);

  struct sockaddr_in at = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  socklen_t size = sizeof at;
  listener = socket(AF_INET, SOCK_STREAM, 0);
  if (bind(listener, (struct sockaddr *)&at, size) || listen(listener, SOMAXCONN) || getsockname(listener, (struct sockaddr *)&at, &size))
    die("listen");

  for (int i = 0; i < workers; i++)
    if ((queues[i] = kqueue()) < 0) die("kqueue");
  struct kevent change;
  EV_SET(&change, listener, EVFILT_READ, EV_ADD, 0, 0, NULL);
  if (kevent(queues[0], &change, 1, NULL, 0, NULL) < 0) die("kevent");
  for (int i = 1; i < workers; i++) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, serve, &queues[i])) die("pthread_create");
  }
  printf("%d\n", ntohs(at.sin_port));
  fflush(stdout);
  serve(&queues[0]);
}
