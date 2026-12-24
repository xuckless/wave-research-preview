// Prototype (b): what a wait costs. Every row is the same work done in several ways on one thread, the median of 9 runs
// with the fastest and the slowest beside it. Absolute times are this machine's; the ratios are what matters.
#include "rt.h"
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/event.h>
#include <sys/socket.h>
#include <unistd.h>

#define RUNS 9

static int by_size(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }

// Prints nanoseconds for each of `n` units of each of `ways`, which take turns, so that what else the machine does hits
// all of them alike. With several, also how much longer than the last one each takes: the median of the ratios of a round.
typedef struct { const char *what; void (*f)(long); } way;
static void rows(long n, const way *ways, int count) {
  double t[8][RUNS], r[8][RUNS];
  for (int w = 0; w < count; w++) ways[w].f(n / 10 + 1);
  for (int i = 0; i < RUNS; i++) {
    for (int w = 0; w < count; w++) {
      uint64_t from = now();
      ways[w].f(n);
      t[w][i] = (double)(now() - from) / (double)n;
    }
    for (int w = 0; w < count; w++) r[w][i] = t[w][i] / t[count - 1][i];
  }
  for (int w = 0; w < count; w++) {
    qsort(t[w], RUNS, sizeof(double), by_size), qsort(r[w], RUNS, sizeof(double), by_size);
    printf("  %-52s %9.1f ns  (%.1f to %.1f)", ways[w].what, t[w][RUNS / 2], t[w][0], t[w][RUNS - 1]);
    if (count > 1 && w < count - 1) printf("  x %.2f (%.2f to %.2f)", r[w][RUNS / 2], r[w][0], r[w][RUNS - 1]);
    puts("");
  }
}
static void row(const char *what, long n, void (*f)(long)) { rows(n, &(way){what, f}, 1); }

// ---- without the kernel: two tasks that wake each other

static task *peers[2];
static void wake_other(task *t) {
  task *other = peers[peers[0] == t];
  if (other) ready(other);
}
static step finished(task *t) { return wake_other(t), peers[peers[1] == t] = NULL, DONE; }

// Wakes the other one and waits to be woken, `n` times, at the bottom of `deep` calls that wait.
static int deep;
typedef struct { bool paused; long i, n; } turns_f;
static step take_turns(task *t, turns_f *f) {
  for (; f->i < f->n; f->i++) {
    if (!f->paused) return wake_other(t), f->paused = true, PAUSED;
    f->paused = false;
  }
  return DONE;
}

// First way: a resumed task goes down again through every call to the one that waited.
typedef struct { int at; turns_f turns; } level_f;
__attribute__((noinline)) static step level(task *t, level_f *f, int d) {
  step s = d > 1 ? level(t, f + 1, d - 1) : take_turns(t, &f->turns);
  if (s == PAUSED) return f->at = 1, PAUSED;
  return f->at = 0, s;
}
typedef struct { level_f levels[64]; } down_f;
static step down(task *t, void *frame) {
  return level(t, ((down_f *)frame)->levels, deep) == PAUSED ? PAUSED : finished(t);
}

// Second way: each frame knows its caller's. A resumed task starts at the call that waited, and each call that is finished
// goes on in the one around it. Going down for the first time is the same plain call.
typedef struct head { step (*run)(task *, struct head *); struct head *up; } head;
typedef struct { head h; int at; turns_f turns; } rung_f;
typedef struct { head h, *waits; rung_f rungs[64]; } up_f;
__attribute__((noinline)) static step rung(task *t, head *h) {
  rung_f *f = (rung_f *)h;
  up_f *all = (up_f *)t->frame;
  if (f->at) return f->at = 0, DONE;
  if (f > all->rungs) {
    f->at = 1;
    if (rung(t, &f[-1].h) == PAUSED) return PAUSED;
    return f->at = 0, DONE;
  }
  return take_turns(t, &f->turns) == PAUSED ? (all->waits = h, PAUSED) : DONE;
}
static step up(task *t, void *frame) {
  up_f *f = frame;
  if (!f->waits && rung(t, &f->rungs[deep - 1].h) == PAUSED) return PAUSED;
  for (head *h = f->waits; h && h != &f->h; h = h->up)
    if (h->run(t, h) == PAUSED) return PAUSED;
  return finished(t);
}

typedef struct { int at; long n; bool upwards; nursery all; } two_f;
static step two(task *t, void *frame) {
  two_f *f = frame;
  if (!f->at) {
    f->at = 1;
    nursery_open(t, &f->all, 0);
    for (int i = 0; i < 2; i++) {
      if (f->upwards) {
        up_f *u = spawn(t, &f->all, up, sizeof *u);
        u->rungs[0].turns.n = f->n;
        for (int k = 0; k < deep; k++) u->rungs[k].h = (head){rung, k + 1 < deep ? &u->rungs[k + 1].h : &u->h};
      } else ((down_f *)spawn(t, &f->all, down, sizeof(down_f)))->levels[deep - 1].turns.n = f->n;
      peers[i] = f->all.s.children;
    }
  }
  return nursery_join(t, &f->all);
}
// Only the queue is measured: this loop never asks the driver.
static void turns(long n, bool upwards) {
  exec x = {0};
  x.tail = &x.head;
  task *root = get(sizeof *root + sizeof(two_f));
  root->x = &x, root->run = two;
  *(two_f *)root->frame = (two_f){.n = n / 2, .upwards = upwards};
  ready(root);
  for (bool over = false; !over;) {
    CHECK(x.head);
    task *t = pick(&x);
    if (t == root) over = two(root, root->frame) != PAUSED;
    else resume(&x, t);
  }
  put(root);
}
static void turns_down(long n) { turns(n, false); }
static void turns_up(long n) { turns(n, true); }

// The same with a thread for each task, which pass a baton.
static struct { pthread_mutex_t m; pthread_cond_t c[2]; int whose; } baton = {PTHREAD_MUTEX_INITIALIZER, {PTHREAD_COND_INITIALIZER, PTHREAD_COND_INITIALIZER}, 0};
static long baton_n;
static void *runner(void *p) {
  int me = p != NULL;
  pthread_mutex_lock(&baton.m);
  for (long i = 0; i < baton_n; i++) {
    while (baton.whose != me) pthread_cond_wait(&baton.c[me], &baton.m);
    baton.whose = !me;
    pthread_cond_signal(&baton.c[!me]);
  }
  pthread_mutex_unlock(&baton.m);
  return NULL;
}
static void turns_threads(long n) {
  pthread_t other;
  baton_n = n / 2, baton.whose = 0;
  pthread_create(&other, NULL, runner, &baton);
  runner(NULL);
  pthread_join(other, NULL);
}

// ---- over loopback TCP: `pairs` connections, each with a message going to and fro

static int pairs, size, (*ends)[2];
static uint8_t *bytes;

static void connect_all(void) {
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  socklen_t len = sizeof a;
  int l = socket(AF_INET, SOCK_STREAM, 0), on = 1;
  CHECK(!bind(l, (void *)&a, sizeof a) && !listen(l, 128) && !getsockname(l, (void *)&a, &len));
  ends = malloc((size_t)pairs * sizeof *ends);
  for (int i = 0; i < pairs; i++) {
    ends[i][0] = socket(AF_INET, SOCK_STREAM, 0);
    if (connect(ends[i][0], (void *)&a, sizeof a)) perror("connect"), exit(1);
    CHECK((ends[i][1] = accept(l, NULL, NULL)) >= 0);
    for (int k = 0; k < 2; k++) setsockopt(ends[i][k], IPPROTO_TCP, TCP_NODELAY, &on, sizeof on);
  }
  close(l);
}
static void close_all(void) {
  for (int i = 0; i < pairs; i++) close(ends[i][0]), close(ends[i][1]);
  free(ends);
}

// As the compiler would write it: `net.read` gives a new block each time, `net.write` sends all.
typedef struct { int at; bool writes; conn c; long left; int64_t got; string data; union { net_read_f read; net_write_f write; } callee; } side_f;
static step side(task *t, void *frame) {
  side_f *f = frame;
  switch (f->at) {
  case 0:
    for (; f->left; f->left--, f->writes = !f->writes) {
      if (f->writes) {
        f->callee.write = (net_write_f){0};
        f->at = 1;
  case 1:
        if (net_write(t, &f->callee.write, &f->c, bytes, size) == PAUSED) return PAUSED;
        CHECK(!f->callee.write.error);
        continue;
      }
      for (f->got = 0; f->got < size; f->got += f->data.len) {
        f->callee.read = (net_read_f){0};
        f->at = 2;
  case 2:
        if (net_read(t, &f->callee.read, &f->c, size) == PAUSED) return PAUSED;
        f->data = f->callee.read.ok;
        CHECK(!f->callee.read.error && f->data.len);
        put(f->data.data);
      }
    }
  }
  return DONE;
}
typedef struct { int at; long n; nursery all; } sides_f;
static step sides(task *t, void *frame) {
  sides_f *f = frame;
  if (!f->at) {
    f->at = 1;
    nursery_open(t, &f->all, 0);
    for (int i = 0; i < 2 * pairs; i++) *(side_f *)spawn(t, &f->all, side, sizeof(side_f)) = (side_f){.writes = i % 2 == 0, .c.fd = ends[i / 2][i % 2], .left = 2 * f->n};
  }
  return nursery_join(t, &f->all);
}
static void net_lowered(long n) {
  sides_f f = {.n = n / pairs + 1};
  run(sides, sizeof f, &f);
}

// By hand against libratev: one record for each socket. `lent` leaves out the copies.
struct sock { int fd; long left; int got; bool sending; uint64_t id; uint8_t *lent; };
static bool lend;
static void begin(int64_t d, struct sock *s, uint64_t i, bool sending) {
  struct ratev_op op = {.user = i, .fd = s->fd, .opcode = sending ? RATEV_SEND : RATEV_RECV, .len = (uint64_t)(size - s->got)};
  s->sending = sending;
  int r = lend ? ratev_driver_push_buf_at(d, &op, s->id, (size_t)s->got, (size_t)(size - s->got))
               : ratev_driver_push(d, &op, sending ? bytes + s->got : NULL, sending ? (size_t)(size - s->got) : 0);
  CHECK(!r);
}
static void net_hand(long n) {
  int64_t d = ratev_driver_open(4096);
  struct sock *all = calloc((size_t)pairs * 2 + 1, sizeof *all);
  uint8_t *into = malloc((size_t)size);
  for (int i = 1; i <= 2 * pairs; i++) {
    all[i] = (struct sock){.fd = ends[(i - 1) / 2][(i - 1) % 2], .left = 2 * (n / pairs + 1)};
    if (lend) CHECK(!ratev_buf_alloc(d, (size_t)size, &all[i].id, &all[i].lent)), memcpy(all[i].lent, bytes, (size_t)size);
    begin(d, &all[i], (uint64_t)i, i % 2);
  }
  for (int open = 2 * pairs; open;) {
    struct ratev_done done[64];
    int k = ratev_driver_poll(d, done, 64, 1, 0, -1);
    for (int j = 0; j < k; j++) {
      struct sock *s = &all[done[j].user];
      size_t room;
      CHECK(done[j].result > 0);
      if (lend) ratev_driver_take_buf(d, done[j].user, &s->id, &s->lent, &room);
      else ratev_driver_take(d, done[j].user, into, (size_t)size);
      if ((s->got += done[j].result) < size) {
        begin(d, s, done[j].user, s->sending);
        continue;
      }
      s->got = 0;
      if (--s->left == 0) open--;
      else begin(d, s, done[j].user, !s->sending);
    }
  }
  for (int i = 1; lend && i <= 2 * pairs; i++) ratev_buf_free(d, all[i].id);
  ratev_driver_close(d);
  free(all), free(into);
}
static void net_copied(long n) { lend = false, net_hand(n); }
static void net_lent(long n) { lend = true, net_hand(n); }

// By hand against kqueue: the filters stay in place, and a socket is read when it is known to have something.
static void net_kqueue(long n) {
  int q = kqueue(), open = 2 * pairs;
  struct sock *all = calloc((size_t)pairs * 2, sizeof *all);
  uint8_t *into = malloc((size_t)size);
  struct kevent ev[64];
  for (int i = 0; i < 2 * pairs; i++) {
    all[i] = (struct sock){.fd = ends[i / 2][i % 2], .left = 2 * (n / pairs + 1), .sending = i % 2 == 0};
    fcntl(all[i].fd, F_SETFL, fcntl(all[i].fd, F_GETFL) | O_NONBLOCK);
    EV_SET(&ev[0], all[i].fd, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, &all[i]);
    EV_SET(&ev[1], all[i].fd, EVFILT_WRITE, EV_ADD | EV_CLEAR, 0, 0, &all[i]);
    CHECK(!kevent(q, ev, 2, NULL, 0, NULL));
  }
  while (open) {
    int k = kevent(q, NULL, 0, ev, 64, NULL);
    for (int j = 0; j < k; j++) {
      struct sock *s = ev[j].udata;
      while (s->left) {
        ssize_t r = s->sending ? send(s->fd, bytes + s->got, (size_t)(size - s->got), 0) : recv(s->fd, into, (size_t)(size - s->got), 0);
        if (r < 0 && errno == EAGAIN) break;
        CHECK(r > 0);
        if ((s->got += (int)r) < size) continue;
        s->got = 0;
        if (--s->left == 0) open--;
        s->sending = !s->sending;
        if (!s->sending) break; // there is no answer yet
      }
    }
  }
  close(q);
  free(all), free(into);
}

// ---- what else a wait needs

static void heap_blocks(long n) { for (long i = 0; i < n; i++) { void *volatile p = calloc(1, 512); free(p); } }
static void asks(long n) {
  int64_t d = ratev_driver_open(64);
  struct ratev_done done[4];
  for (long i = 0; i < n; i++) ratev_driver_poll(d, done, 4, 1, 0, 0);
  ratev_driver_close(d);
}
static void asks_kqueue(long n) {
  int q = kqueue();
  struct kevent ev;
  struct timespec none = {0};
  for (long i = 0; i < n; i++) kevent(q, NULL, 0, &ev, 1, &none);
  close(q);
}
static void nops(long n) {
  int64_t d = ratev_driver_open(64);
  struct ratev_done done[4];
  for (long i = 0; i < n; i++) ratev_driver_push(d, &(struct ratev_op){.opcode = RATEV_NOP}, NULL, 0), ratev_driver_poll(d, done, 4, 1, 0, -1);
  ratev_driver_close(d);
}

int main(int count, char **args) {
  (void)args;
  setvbuf(stdout, NULL, _IOLBF, 0);
  if (count == 1) printf("a wait that another task ends, no kernel\n");
  for (int i = 0; count == 1 && i < 3; i++) {
    char what[64];
    deep = (int[]){1, 8, 64}[i];
    snprintf(what, sizeof what, "%d calls deep, resumed from the top", deep);
    row(what, 4000000 / (1 + deep / 8), turns_down);
    snprintf(what, sizeof what, "%d calls deep, resumed where it waited", deep);
    row(what, 4000000 / (1 + deep / 8), turns_up);
  }
  if (count == 1) row("a thread for each task, passing a baton", 60000, turns_threads);
  printf("parts\n");
  row("a block of 512 bytes, made and freed", 4000000, heap_blocks);
  row("asking the driver for news when there is none", 20000, asks);
  row("asking kqueue for news when there is none", 20000, asks_kqueue);
  row("an operation that does nothing, through the driver", 20000, nops);

  bytes = malloc(1 << 20);
  memset(bytes, 7, 1 << 20);
  static const struct { int pairs, size; long n; } cases[] = {{1, 64, 8000}, {64, 64, 16000}, {64, 4096, 16000}, {16, 65536, 4000}};
  for (int i = 0; i < 4; i++) {
    pairs = cases[i].pairs, size = cases[i].size;
    printf("a message of %d bytes there and back, %d connection%s\n", size, pairs, pairs > 1 ? "s" : "");
    connect_all();
    rows(cases[i].n, (way[]){{"tasks lowered by hand, on libratev", net_lowered}, {"by hand on libratev", net_copied}, {"by hand on libratev, lent buffers", net_lent}, {"by hand on kqueue", net_kqueue}}, 4);
    close_all();
  }
}
