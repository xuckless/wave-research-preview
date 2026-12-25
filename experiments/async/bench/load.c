// The one load generator, closed loop: each connection sends, waits for the whole reply, and sends again. Every byte
// is compared. `load PORT SERVER_PID echo|http SIZE CONNECTIONS THREADS WARMUP_MS MEASURE_MS` prints one line of JSON,
// then waits for the server to be stopped, so that the server closes first and no client port is left in TIME_WAIT.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <libproc.h>
#include <mach/mach_time.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/event.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define SLIDE 4096 // message n of a connection starts at its own place in the pattern, so a stale byte is seen
#define PATIENCE 30000000000ull // ns to go on trying to open one connection
#define MOST_SAMPLES (16u << 20) // per thread; keeps the process far under 1 GB

static const char REQUEST[] = "GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n";
static const char BODY[] = "Hello, World!";

typedef struct {
  int fd;
  uint32_t id, turn;
  const char *message; // being sent, and in echo also what must come back
  size_t length, sent, got;
  uint64_t started;
  char reply[1024]; // HTTP only
} conn;

typedef struct {
  conn *conns;
  int count;
  uint32_t *latency; // ns, of the replies that ended inside the window
  size_t done, room;
  double busy; // share of the window this thread spent on a core
  pthread_t thread;
} worker;

static int is_http, retries;
static size_t size, reply_bytes;
static char *pattern;
static uint64_t from, to; // the window

static void die(const char *what) {
  fprintf(stderr, "load: %s\n", what);
  exit(1);
}

static uint64_t now(void) { return clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }

static void compose(conn *c) {
  c->sent = c->got = 0;
  c->message = is_http ? REQUEST : pattern + (c->id * 131u + c->turn++ * 7919u) % SLIDE;
  c->length = is_http ? sizeof REQUEST - 1 : size;
}

// True when everything is sent.
static int push(conn *c) {
  while (c->sent < c->length) {
    ssize_t n = write(c->fd, c->message + c->sent, c->length - c->sent);
    if (n < 0 && errno == EAGAIN) return 0;
    if (n < 0) die("write failed");
    c->sent += (size_t)n;
  }
  return 1;
}

// Checks an HTTP reply so far. True when it is whole and right.
static int whole(conn *c) {
  c->reply[c->got] = 0;
  char *end = strstr(c->reply, "\r\n\r\n");
  if (!end) return 0;
  size_t head = (size_t)(end + 4 - c->reply), all = head + sizeof BODY - 1;
  if (c->got < all) return 0;
  char *length = strcasestr(c->reply, "\r\nContent-Length:");
  if (c->got > all || strncmp(c->reply, "HTTP/1.1 200 ", 13) || !length || atoi(length + 17) != (int)sizeof BODY - 1 ||
      memcmp(end + 4, BODY, sizeof BODY - 1))
    die("wrong HTTP reply");
  reply_bytes = all;
  return 1;
}

// Reads once and checks what came. True when the reply is complete.
static int pull(conn *c, char *scratch, size_t scratch_size) {
  char *into = is_http ? c->reply + c->got : scratch;
  size_t room = is_http ? sizeof c->reply - 1 - c->got : scratch_size;
  ssize_t n = read(c->fd, into, room);
  if (n < 0 && errno == EAGAIN) return 0;
  if (n <= 0) die("the server closed or broke a connection");
  if (!is_http && (c->got + (size_t)n > c->length || memcmp(scratch, c->message + c->got, (size_t)n))) die("wrong bytes echoed");
  c->got += (size_t)n;
  return is_http ? whole(c) : c->got == c->length;
}

static int ready(int fd, short events, int ms) {
  struct pollfd p = {.fd = fd, .events = events};
  return poll(&p, 1, ms) == 1;
}

// One connection, and one small exchange on it to know that the server has it: macOS now and then stops taking new
// loopback connections for some seconds, while the client is told that it is connected. So: no answer soon, try again.
static void open_one(conn *c, const struct sockaddr_in *at) {
  for (uint64_t give_up = now() + PATIENCE; now() < give_up; retries++) {
    c->fd = socket(AF_INET, SOCK_STREAM, 0);
    if (c->fd < 0) die("no socket");
    int on = 1, error = 0;
    socklen_t length = sizeof error;
    setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on);
    fcntl(c->fd, F_SETFL, O_NONBLOCK);
    if ((connect(c->fd, (const struct sockaddr *)at, sizeof *at) == 0 || errno == EINPROGRESS) && ready(c->fd, POLLOUT, 500) &&
        !getsockopt(c->fd, SOL_SOCKET, SO_ERROR, &error, &length) && !error) {
      compose(c);
      if (!is_http) c->length = 1;
      if (write(c->fd, c->message, c->length) == (ssize_t)c->length) {
        char scratch[64];
        while (ready(c->fd, POLLIN, 500))
          if (pull(c, scratch, sizeof scratch)) return;
      }
    }
    close(c->fd);
    usleep(200000);
  }
  die("a connection could not be opened");
}

static double thread_cpu(void) { return (double)clock_gettime_nsec_np(CLOCK_THREAD_CPUTIME_ID); }

static void watch(int kq, conn *c, int filter, int flags) {
  struct kevent change;
  EV_SET(&change, c->fd, filter, flags, 0, 0, c);
  if (kevent(kq, &change, 1, NULL, 0, NULL) < 0) die("kevent");
}

static void start(int kq, conn *c) {
  compose(c);
  c->started = now();
  if (!push(c)) watch(kq, c, EVFILT_WRITE, EV_ENABLE);
}

static void *drive(void *argument) {
  worker *w = argument;
  int kq = kqueue(), flying = w->count;
  static __thread char scratch[65536];
  double cpu_from = -1, cpu_to = -1;
  for (int i = 0; i < w->count; i++) {
    watch(kq, &w->conns[i], EVFILT_READ, EV_ADD);
    watch(kq, &w->conns[i], EVFILT_WRITE, EV_ADD | EV_DISABLE);
  }
  for (int i = 0; i < w->count; i++) start(kq, &w->conns[i]);
  uint64_t progress = now();
  while (flying > 0) {
    struct kevent events[256];
    struct timespec tick = {.tv_nsec = 10000000};
    int count = kevent(kq, NULL, 0, events, 256, &tick);
    uint64_t time = now();
    if (cpu_from < 0 && time >= from) cpu_from = thread_cpu();
    if (cpu_to < 0 && time >= to) cpu_to = thread_cpu();
    if (count > 0) progress = time;
    else if (time - progress > 10000000000ull) die("nothing has moved for ten seconds");
    for (int i = 0; i < count; i++) {
      conn *c = events[i].udata;
      if (events[i].filter == EVFILT_WRITE) {
        if (push(c)) watch(kq, c, EVFILT_WRITE, EV_DISABLE);
        continue;
      }
      if (!pull(c, scratch, sizeof scratch)) continue;
      if (c->sent < c->length) die("a reply came before the message was sent");
      uint64_t end = now();
      if (end >= from && end < to && w->done < MOST_SAMPLES) {
        if (w->done == w->room && !(w->latency = realloc(w->latency, (w->room = w->room * 2 + 4096) * sizeof *w->latency)))
          die("no memory");
        w->latency[w->done++] = (uint32_t)(end - c->started);
      }
      if (end < to) start(kq, c);
      else flying--;
    }
  }
  if (cpu_from < 0) die("the window was over before it was seen");
  if (cpu_to < 0) cpu_to = thread_cpu();
  if (w->done == MOST_SAMPLES) die("the window holds more replies than can be kept");
  w->busy = (cpu_to - cpu_from) / (double)(to - from);
  close(kq);
  return NULL;
}

// Seconds of CPU that the server has used, user and system.
static double server_cpu(int pid) {
  struct rusage_info_v4 usage;
  mach_timebase_info_data_t base;
  mach_timebase_info(&base);
  if (proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)&usage)) die("cannot read the server's CPU time");
  return (double)(usage.ri_user_time + usage.ri_system_time) * base.numer / base.denom / 1e9;
}

static void sleep_until(uint64_t time) {
  uint64_t at = now();
  if (at < time) nanosleep(&(struct timespec){.tv_sec = (time - at) / 1000000000, .tv_nsec = (time - at) % 1000000000}, NULL);
}

static int by_value(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc != 9) die("usage: load PORT SERVER_PID echo|http SIZE CONNECTIONS THREADS WARMUP_MS MEASURE_MS");
  struct sockaddr_in at = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = htons(atoi(argv[1]))};
  int pid = atoi(argv[2]), count = atoi(argv[5]), threads = atoi(argv[6]);
  is_http = !strcmp(argv[3], "http");
  size = strtoul(argv[4], NULL, 10);
  if (threads > count) threads = count;
  signal(SIGPIPE, SIG_IGN);

  pattern = malloc(size + SLIDE);
  conn *conns = calloc((size_t)count, sizeof *conns);
  worker *workers = calloc((size_t)threads, sizeof *workers);
  if (!pattern || !conns || !workers) die("no memory");
  arc4random_buf(pattern, size + SLIDE);
  for (int i = 0; i < count; i++) {
    conns[i].id = (uint32_t)i;
    open_one(&conns[i], &at);
    usleep(1000); // gently
  }

  from = now() + strtoull(argv[7], NULL, 10) * 1000000;
  to = from + strtoull(argv[8], NULL, 10) * 1000000;
  for (int i = 0, first = 0; i < threads; i++) {
    workers[i].conns = conns + first;
    workers[i].count = count / threads + (i < count % threads);
    first += workers[i].count;
    if (pthread_create(&workers[i].thread, NULL, drive, &workers[i])) die("no thread");
  }
  sleep_until(from);
  double before = server_cpu(pid);
  sleep_until(to);
  double cpu = server_cpu(pid) - before;

  size_t total = 0, next = 0;
  double busiest = 0;
  for (int i = 0; i < threads; i++) {
    pthread_join(workers[i].thread, NULL);
    total += workers[i].done;
    if (workers[i].busy > busiest) busiest = workers[i].busy;
  }
  if (!total) die("no reply ended inside the window");
  uint32_t *all = malloc(total * sizeof *all);
  if (!all) die("no memory");
  for (int i = 0; i < threads; i++) {
    if (workers[i].done) memcpy(all + next, workers[i].latency, workers[i].done * sizeof *all);
    next += workers[i].done;
  }
  qsort(all, total, sizeof *all, by_value);
  double seconds = (double)(to - from) / 1e9;
  printf("{\"rate\": %.0f, \"p50_us\": %.1f, \"p99_us\": %.1f, \"server_cores\": %.3f, \"cpu_us\": %.2f, \"busiest\": %.3f, "
         "\"retries\": %d, \"reply_bytes\": %zu}\n",
         total / seconds, all[total / 2] / 1e3, all[total - 1 - total / 100] / 1e3, cpu / seconds, cpu / total * 1e6, busiest,
         retries, is_http ? reply_bytes : size);
  fflush(stdout);

  // Nothing is in flight. The server is now stopped by whoever started us; each connection must end with no byte more.
  for (int i = 0; i < count; i++) {
    char extra;
    fcntl(conns[i].fd, F_SETFL, 0);
    if (!ready(conns[i].fd, POLLIN, 10000)) die("the server was not stopped");
    if (read(conns[i].fd, &extra, 1) > 0) die("bytes that nobody asked for");
    close(conns[i].fd);
  }
}
