// Stands in for libratev, and opens nothing: it answers at random, as far as the contract in ratev.h allows. So whatever a
// kernel does once in a million runs happens all the time here: what was called back may happen all the same, sends go out
// in parts, and whoever wanted to connect has left again. Every connection sends 0, 1, 2, … and wants to get the same, so
// that a lost byte is noticed. SEED chooses the answers.
#include "ratev.h"
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { SOCKETS = 64, OPS = 64, FIRST = 1000, PERIOD = 251 };
/// By number less FIRST. `next` is the byte that comes, `wants` the one that is to be sent, and `ends` says that none is.
static struct { enum { FREE, SOCKET, LISTENER, CONN } is; uint64_t next, wants; int64_t left; bool ends; } sockets[SOCKETS];
/// ENDED: it was handed out, and waits to be taken.
static struct { enum { NONE, RUNS, ENDED } is; bool called_back; struct ratev_op op; uint64_t due; int result; uint8_t *data; size_t len; } ops[OPS];
static uint64_t seed;
static _Atomic bool told;

static uint64_t draw(uint64_t below) {
  if (!seed) seed = getenv("SEED") ? strtoull(getenv("SEED"), NULL, 10) + 1 : 1;
  seed = seed * 6364136223846793005u + 1442695040888963407u;
  return (seed >> 33) % below;
}
static void wrong(const char *what) {
  fprintf(stderr, "the driver was used wrongly: %s\n", what);
  _exit(3);
}
uint64_t ratev_clock_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static int opened(int is) {
  for (int i = 0; i < SOCKETS; i++) if (!sockets[i].is) {
    memset(&sockets[i], 0, sizeof sockets[i]);
    sockets[i].is = is, sockets[i].left = (int64_t)draw(3000);
    return FIRST + i;
  }
  wrong("sockets were not closed");
  return -1;
}
static int is(int fd) { return fd >= FIRST && fd < FIRST + SOCKETS ? sockets[fd - FIRST].is : FREE; }
static void want(int fd, int what) { if (is(fd) != what) wrong("a socket of another kind, or none"); }

int ratev_listen(const void *addr, size_t len, int32_t backlog) { return opened(LISTENER); }
int ratev_socket(uint32_t family) { return draw(20) ? opened(SOCKET) : -RATEV_EMFILE; }
int ratev_local_port(int32_t fd) { return want(fd, LISTENER), 1; }
int ratev_close(int32_t fd) {
  if (!is(fd)) wrong("closed what is not open");
  for (int i = 0; i < OPS; i++) if (ops[i].is && ops[i].op.fd == fd) wrong("closed under an operation");
  sockets[fd - FIRST].is = FREE;
  return 0;
}

int64_t ratev_driver_open(uint32_t entries) { return 7; }
int ratev_driver_notify(int64_t driver) { return told = true, 0; }
int ratev_driver_close(int64_t driver) {
  for (int i = 0; i < OPS; i++) if (ops[i].is) wrong("closed with an operation in flight");
  for (int i = 0; i < SOCKETS; i++) if (sockets[i].is) wrong("a socket is open in the end");
  return 0;
}
static int find(uint64_t user) {
  for (int i = 0; i < OPS; i++) if (ops[i].is && ops[i].op.user == user) return i;
  return -1;
}
int ratev_driver_push(int64_t driver, const struct ratev_op *op, const uint8_t *data, size_t len) {
  if (draw(16) == 0) return -RATEV_EBUSY;
  if (op->opcode == RATEV_CANCEL) {
    int i = find(op->addr);
    if (i < 0) wrong("called back what is not there");
    // It may be too late.
    if (ops[i].is == RUNS && !ops[i].called_back) ops[i].called_back = true, ops[i].due = ratev_clock_ns() + draw(60000);
    return 0;
  }
  if (!op->user || (uint32_t)op->user >= 1 << 20 || find(op->user) >= 0) wrong("a bad number for an operation");
  if (draw(200) == 0) return -RATEV_ENOBUFS;
  want(op->fd, op->opcode == RATEV_CONNECT ? SOCKET : op->opcode == RATEV_READABLE || op->opcode == RATEV_ACCEPT ? LISTENER : CONN);
  // One may read while another writes, and no more than that.
  bool reads = op->opcode == RATEV_RECV;
  for (int k = 0; k < OPS; k++) if (ops[k].is && ops[k].op.fd == op->fd && (ops[k].op.opcode == RATEV_RECV) == reads) wrong("two operations on one half");
  if (is(op->fd) == CONN && !reads && sockets[op->fd - FIRST].ends) wrong("used a half that sends no more");
  int i = 0;
  while (ops[i].is) if (++i == OPS) wrong("operations were not taken");
  ops[i].is = RUNS, ops[i].called_back = false, ops[i].op = *op, ops[i].len = len, ops[i].due = ratev_clock_ns() + draw(300000);
  ops[i].data = memcpy(malloc(len + 1), data ? data : (const uint8_t *)"", len);
  return 0;
}
int ratev_driver_wait(int64_t driver, uint32_t min_complete) { return 0; }

/// What becomes of an operation whose time has come.
static int result(int i) {
  struct ratev_op *op = &ops[i].op;
  if (ops[i].called_back && draw(2)) return -RATEV_ECANCELED;
  int s = op->fd - FIRST;
  switch (op->opcode) {
    case RATEV_READABLE: return 1;
    case RATEV_ACCEPT: return draw(4) == 0 ? -RATEV_EAGAIN : draw(8) == 0 ? -RATEV_ECONNABORTED : draw(20) == 0 ? -RATEV_EMFILE : opened(CONN);
    case RATEV_CONNECT: return draw(6) == 0 ? -RATEV_ECONNREFUSED : (sockets[s].is = CONN, 0);
    case RATEV_SEND: {
      if (draw(50) == 0) return -RATEV_ECONNRESET;
      size_t n = ops[i].len > 1 && draw(2) ? 1 + draw(ops[i].len) : ops[i].len;
      for (size_t k = 0; k < n; k++) if (ops[i].data[k] != sockets[s].wants++ % PERIOD) wrong("other bytes were sent");
      return (int)n;
    }
    case RATEV_SHUTDOWN:
      if (op->len != RATEV_SHUT_WRITE) wrong("ended another half");
      return draw(10) == 0 ? -RATEV_ENOTCONN : (sockets[s].ends = true, 0);
    case RATEV_RECV: {
      int64_t n = 1 + (int64_t)draw(op->len < 700 ? op->len : 700);
      if (n > sockets[s].left) n = sockets[s].left;
      sockets[s].left -= n;
      ops[i].data = realloc(ops[i].data, (size_t)n + 1);
      for (int64_t k = 0; k < n; k++) ops[i].data[k] = (uint8_t)(sockets[s].next++ % PERIOD);
      return (int)n;
    }
    default: wrong("an operation that `net` has no use for"); return 0;
  }
}
int ratev_driver_poll(int64_t driver, struct ratev_done *out, size_t cap, uint32_t min_complete, uint32_t min_usec, int64_t max_ns) {
  uint64_t start = ratev_clock_ns(), now;
  int count = 0;
  do {
    now = ratev_clock_ns();
    for (int i = 0; i < OPS && count < (int)cap; i++) if (ops[i].is == RUNS && ops[i].due <= now) {
      ops[i].is = ENDED, ops[i].result = result(i);
      out[count++] = (struct ratev_done){ops[i].op.user, ops[i].result, 0};
    }
    if (count || !max_ns || (told && !(told = false))) break;
    usleep(20);
  } while (max_ns < 0 || now - start < (uint64_t)max_ns);
  return count;
}
int ratev_driver_take(int64_t driver, uint64_t user, uint8_t *out, size_t len) {
  int i = find(user);
  if (i < 0 || ops[i].is != ENDED) wrong("took what has not ended");
  if (ops[i].op.opcode == RATEV_RECV && ops[i].result > 0) {
    if (len != (size_t)ops[i].result) wrong("left bytes behind");
    memcpy(out, ops[i].data, len);
  }
  memset(ops[i].data, 0xdd, ops[i].len);
  free(ops[i].data);
  ops[i].is = NONE;
  return 0;
}
