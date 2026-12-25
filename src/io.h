// What the tasks of a program wait for outside of it, copied below tasks.h into programs that have any of it: calls that
// block, on helper threads, and sockets, through the driver, which is libratev. Both end a wait with `wave_over`.
//
// An operation here is one wait for its task, however many the driver needs for it: what comes next is asked for as soon as
// the last one has ended, whatever the task does. So nothing here knows how a task pauses.
//
// The driver copies what is sent when it is told, and hands out what came once it is done. No memory of the program is
// ever known to the kernel, and an operation that was called back ends only with the driver's own answer.
#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>

// ---- calls that block

/// So many run at once. The rest stand in line.
enum { HELPERS = 64 };
#define WAVE_HELPER_STACK ((size_t)8 << 20)

typedef struct wave_call {
  wave_wait w;              // comes first
  void (*run)(void *);
  void *with;
  void (*over)(wave_tasks *, struct wave_call *); // back among the tasks
  struct wave_call *next;
  bool begun;
} wave_call;
typedef struct { wave_call *first, *last; } wave_line;

/// It is never taken down, because a lookup that nobody waits for any more may outlast the tasks.
static struct {
  pthread_mutex_t lock;     // around all of it
  pthread_cond_t more;
  wave_line line, over;
  int64_t waiting;          // in the line
  int64_t threads, idle;
  int64_t driver;           // whose thread is told when a call is over
} wave_helpers = {.lock = PTHREAD_MUTEX_INITIALIZER, .more = PTHREAD_COND_INITIALIZER};

static void wave_line_add(wave_line *l, wave_call *c) {
  c->next = NULL;
  if (l->first) l->last->next = c; else l->first = c;
  l->last = c;
}
static wave_call *wave_line_take(wave_line *l) {
  wave_call *c = l->first;
  if (c) l->first = c->next;
  return c;
}

static void *wave_help(void *unused) {
  pthread_mutex_lock(&wave_helpers.lock);
  for (;;) {
    wave_call *c = wave_line_take(&wave_helpers.line);
    if (!c) {
      wave_helpers.idle++;
      pthread_cond_wait(&wave_helpers.more, &wave_helpers.lock);
      wave_helpers.idle--;
      continue;
    }
    wave_helpers.waiting--;
    c->begun = true;
    pthread_mutex_unlock(&wave_helpers.lock);
    c->run(c->with);
    pthread_mutex_lock(&wave_helpers.lock);
    wave_line_add(&wave_helpers.over, c);
    // Refused once the driver is closed, and then nobody waits.
    ratev_driver_notify(wave_helpers.driver);
  }
  return unused;
}
static void wave_call_begin(wave_call *c, void (*run)(void *), void *with, void (*over)(wave_tasks *, wave_call *), wave_at at) {
  c->run = run, c->with = with, c->over = over, c->begun = false;
  pthread_mutex_lock(&wave_helpers.lock);
  wave_line_add(&wave_helpers.line, c);
  bool another = ++wave_helpers.waiting > wave_helpers.idle && wave_helpers.threads < HELPERS;
  if (another) wave_helpers.threads++;
  else pthread_cond_signal(&wave_helpers.more);
  pthread_mutex_unlock(&wave_helpers.lock);
  if (!another) return;
  pthread_t thread;
  pthread_attr_t how;
  pthread_attr_init(&how);
  if (pthread_attr_setstacksize(&how, WAVE_HELPER_STACK) || pthread_attr_setdetachstate(&how, PTHREAD_CREATE_DETACHED) || pthread_create(&thread, &how, wave_help, NULL))
    wave_trap(at, "the system has no thread left for a call that blocks");
  pthread_attr_destroy(&how);
}
/// Takes a call out of the line, unless a thread has begun it.
static bool wave_call_end(wave_call *c) {
  pthread_mutex_lock(&wave_helpers.lock);
  bool begun = c->begun;
  if (!begun) {
    wave_call *before = NULL;
    for (wave_call *at = wave_helpers.line.first; at != c; at = at->next) before = at;
    if (before) before->next = c->next; else wave_helpers.line.first = c->next;
    if (wave_helpers.line.last == c) wave_helpers.line.last = before;
    wave_helpers.waiting--;
  }
  pthread_mutex_unlock(&wave_helpers.lock);
  return !begun;
}

static void wave_call_over(wave_tasks *x, wave_call *c) {
  x->io.out--;
  wave_over(&c->w, HAPPENED);
}
/// Runs `run(with)` on a helper thread. Once begun it cannot be called back, so whatever `with` leads to stays where it is
/// until the call returns.
static step wave_on_helper(task *t, wave_call *c, wave_wait_kind kind, void (*run)(void *), void *with, wave_at at) {
  if (!wave_begins(t, &c->w, kind, at)) return GONE;
  // Simulated time stands still meanwhile.
  if (t->x->clock == VIRTUAL) return run(with), wave_at_once(&c->w, HAPPENED);
  t->x->io.out++;
  wave_call_begin(c, run, with, wave_call_over, at);
  return wave_pause(&c->w);
}
static void wave_call_leaves(wave_wait *w) {
  if (!wave_call_end((wave_call *)w)) return;
  w->who->x->io.out--;
  wave_over(w, CALLED_OFF);
}

// ---- files

typedef struct { wave_call call; str path, more; string text; int64_t size; wave_names names; int code; } wave_file_call;
static void wave_file_open(void *p) { wave_file_call *f = p; f->code = file_read(f->path, &f->text); }
static void wave_file_open_under(void *p) { wave_file_call *f = p; f->code = file_read_under(f->path, f->more, &f->text); }
static void wave_file_size(void *p) { wave_file_call *f = p; f->code = file_size(f->path, &f->size); }
static void wave_file_persist(void *p) { wave_file_call *f = p; f->code = file_write(f->path, f->more); }
static void wave_file_list(void *p) { wave_file_call *f = p; f->names = (wave_names){(void *)wave_nowhere, 0, 0}, f->code = dir_read(f->path, &f->names); }

// ---- sockets

/// What the driver has under a number. `next` counts the free ones, and zero is none.
struct wave_asked { struct wave_net *of; uint32_t age, next; };

struct wave_lookup;
/// One operation of `net`.
typedef struct wave_net {
  wave_wait w;              // comes first
  struct ratev_op op;       // what the driver is told, or has. It has it as long as `user` is set
  struct wave_lookup *lookup;
  int fd;                   // what it gives, or -1
  int error;                // RATEV_E… or NO_HOST, or 0
  str left;                 // what is still to be written
  string read;
} wave_net;

/// The addresses that a name has. A helper thread finds them, unless the name is an address.
typedef struct wave_lookup {
  wave_call call;           // comes first, and its wait is nobody's
  wave_net *of;             // null once nobody waits for it
  bool runs;
  int error;
  struct ratev_addr *found;
  int64_t count, tried;
  uint16_t port;
  char host[];
} wave_lookup;

/// The variants of `net_err` in `std.wave`, in order.
enum { NET_BAD_ADDRESS, NET_UNKNOWN_HOST, NET_REFUSED, NET_UNREACHABLE, NET_DISCONNECTED, NET_IN_USE, NET_DENIED, NET_EXHAUSTED, NET_NOT_TEXT, NET_IO_FAILED };
/// Beside the numbers of the driver: a name that has no address, and bytes that are no text.
enum { NO_HOST = 1 << 16, NO_TEXT };
static const struct { int code; uint8_t tag; } wave_net_errors[] = {
  {RATEV_EINVAL, NET_BAD_ADDRESS}, {NO_HOST, NET_UNKNOWN_HOST}, {NO_TEXT, NET_NOT_TEXT}, {RATEV_ECONNREFUSED, NET_REFUSED},
  {RATEV_EHOSTUNREACH, NET_UNREACHABLE}, {RATEV_ENETUNREACH, NET_UNREACHABLE}, {RATEV_ENETDOWN, NET_UNREACHABLE}, {RATEV_ETIMEDOUT, NET_UNREACHABLE},
  {RATEV_ECONNRESET, NET_DISCONNECTED}, {RATEV_EPIPE, NET_DISCONNECTED}, {RATEV_ENOTCONN, NET_DISCONNECTED}, {RATEV_ECONNABORTED, NET_DISCONNECTED},
  {RATEV_EADDRINUSE, NET_IN_USE}, {RATEV_EACCES, NET_DENIED}, {RATEV_EPERM, NET_DENIED},
  // The last is for a connection that finds no free port.
  {RATEV_EMFILE, NET_EXHAUSTED}, {RATEV_ENFILE, NET_EXHAUSTED}, {RATEV_ENOBUFS, NET_EXHAUSTED}, {RATEV_ENOMEM, NET_EXHAUSTED}, {RATEV_EADDRNOTAVAIL, NET_EXHAUSTED},
};
static uint8_t wave_net_tag(int code) {
  for (size_t i = 0; i < sizeof wave_net_errors / sizeof *wave_net_errors; i++) if (wave_net_errors[i].code == code) return wave_net_errors[i].tag;
  return NET_IO_FAILED;
}
#define NET_ERR(E, code) ((E){.tag = wave_net_tag(code), .as.v9._0 = (code)})

/// The driver copies what it sends, so a long text goes to it in parts.
enum { SENDS = 128 << 10, READS = 64 << 10, BACKLOG = 1024 };

static void wave_lookup_drop(wave_lookup *l) {
  if (!l) return;
  free(l->found);
  free(l);
}

/// Settles an operation. `result` is that of its last part.
static void wave_net_over(wave_net *n, int result) {
  bool off = n->w.state == CALLED_BACK && result == -RATEV_ECANCELED;
  if (result < 0) {
    if (n->w.kind == IN_CONNECT && n->fd >= 0) ratev_close(n->fd);
    string_drop(&n->read);
    n->fd = -1, n->read = string_empty, n->error = -result;
  }
  wave_lookup_drop(n->lookup);
  n->w.who->x->io.out--;
  wave_over(&n->w, off ? CALLED_OFF : HAPPENED);
}
/// The next part of an operation. One that was called back has none.
static void wave_net_ask(wave_net *n, enum ratev_opcode opcode) {
  if (n->w.state == CALLED_BACK) return wave_net_over(n, -RATEV_ECANCELED);
  n->op.opcode = opcode;
  wave_enqueue(&n->w.who->x->io.asked, &n->w);
}
/// Without it a small message waits for the answer to the one before.
static void wave_no_delay(int fd) { setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &(int){1}, sizeof(int)); }

/// Tries the addresses one after the other. `result` says how the last one went.
static void wave_net_dial(wave_net *n, int result) {
  wave_lookup *l = n->lookup;
  while (result < 0 && l->tried < l->count) {
    if (n->fd >= 0) ratev_close(n->fd);
    n->fd = result = ratev_socket(l->found[l->tried++].family);
    if (result < 0) continue;
    wave_no_delay(n->fd);
    n->op.fd = n->fd;
    return wave_net_ask(n, RATEV_CONNECT);
  }
  wave_net_over(n, result);
}
static void wave_net_bind(wave_net *n) {
  int result = -RATEV_EINVAL;
  for (int64_t i = 0; result < 0 && i < n->lookup->count; i++) result = ratev_listen(&n->lookup->found[i], sizeof(struct ratev_addr), BACKLOG);
  // It is an address, and not one of this computer.
  if (result == -RATEV_EADDRNOTAVAIL) result = -RATEV_EINVAL;
  n->fd = result;
  wave_net_over(n, result);
}
/// The addresses are known, or it is known that there are none.
static void wave_net_found(wave_net *n) {
  if (n->lookup->error) wave_net_over(n, -n->lookup->error);
  else if (n->w.kind == IN_LISTEN) wave_net_bind(n);
  else wave_net_dial(n, -RATEV_EINVAL);
}

/// A part of an operation has ended.
static void wave_net_next(wave_net *n, int result) {
  switch (n->w.kind) {
    case IN_CONNECT:
      // The other address may answer, but not to a task that was called back.
      if (result < 0 && n->w.state != CALLED_BACK) return wave_net_dial(n, result);
      break;
    case IN_ACCEPT:
      if (n->op.opcode == RATEV_READABLE && result > 0) return wave_net_ask(n, RATEV_ACCEPT);
      // Whoever wanted to connect has left again. That is no failure of the listener.
      if (result == -RATEV_EAGAIN || result == -RATEV_ECONNABORTED) return wave_net_ask(n, RATEV_READABLE);
      if (result >= 0) wave_no_delay(n->fd = result);
      break;
    case IN_READ_ALL:
      if (result > 0) return wave_net_ask(n, RATEV_RECV);
      break;
    case IN_WRITE:
      if (result < 0) break;
      n->left.data += result, n->left.len -= result;
      if (n->left.len) return wave_net_ask(n, RATEV_SEND);
      break;
    case IN_READ: break;
    case IN_SLEEP: case IN_SIGNAL: case IN_RECV: case IN_RESERVE: case IN_DRAIN: case IN_JOIN: case IN_C: case IN_FILE: case IN_LISTEN: __builtin_unreachable();
  }
  wave_net_over(n, result);
}

/// Tells the driver what an operation needs next, or that it is called back.
static void wave_net_tell(wave_tasks *x, wave_net *n) {
  struct wave_io *io = &x->io;
  struct ratev_op op = {.opcode = RATEV_CANCEL, .addr = n->op.user};
  const void *data = NULL;
  size_t len = 0;
  uint32_t i = 0;
  if (n->w.state == WAITING) {
    if (!io->slots_free) {
      int64_t cap = io->slots_cap ? 2 * io->slots_cap : 64;
      if (cap > RATEV_MAX_HELD) wave_trap(n->w.at, "too many operations of `net` at once");
      io->slots = io->slots_cap ? wave_check(realloc(io->slots, wave_bytes(cap, sizeof *io->slots))) : wave_alloc(cap, sizeof *io->slots);
      // The driver keeps number 0 for itself.
      for (int64_t k = cap - 1; k >= (io->slots_cap ? io->slots_cap : 1); k--) io->slots[k] = (struct wave_asked){.next = io->slots_free}, io->slots_free = (uint32_t)k;
      io->slots_cap = cap;
    }
    i = io->slots_free;
    io->slots_free = io->slots[i].next;
    io->slots[i].of = n;
    n->op.user = (uint64_t)io->slots[i].age << 32 | i;
    op = n->op;
    if (op.opcode == RATEV_SEND) data = n->left.data, len = n->left.len < SENDS ? (size_t)n->left.len : SENDS;
    if (op.opcode == RATEV_CONNECT) data = &n->lookup->found[n->lookup->tried - 1], len = sizeof(struct ratev_addr);
  }
  int code;
  // Its queue is full: that empties it.
  while ((code = ratev_driver_push(io->driver, &op, data, len)) == -RATEV_EBUSY) ratev_driver_wait(io->driver, 0);
  if (!code) return;
  if (op.opcode == RATEV_CANCEL) wave_trap(n->w.at, "out of memory");
  io->slots[i] = (struct wave_asked){.age = io->slots[i].age, .next = io->slots_free};
  io->slots_free = i;
  n->op.user = 0;
  wave_net_next(n, code);
}

/// Room for `more` bytes behind those that are there.
static uint8_t *wave_string_room(string *s, int64_t more) {
  int64_t cap = s->len + more + 1;
  if (cap > s->cap) {
    if (cap < 2 * s->cap) cap = 2 * s->cap;
    s->data = s->cap ? wave_check(realloc(s->data, (size_t)cap)) : wave_alloc(cap, 1);
    s->cap = cap;
  }
  return s->data + s->len;
}
/// The driver is done with something, and what it kept for that is free again.
static void wave_net_land(wave_tasks *x, const struct ratev_done *d) {
  // What the driver says to a CANCEL is of no use: the operation has an answer of its own.
  if (!d->user) return;
  uint32_t i = (uint32_t)d->user;
  struct wave_asked *slot = &x->io.slots[i];
  wave_net *n = slot->of;
  if (UNLIKELY(!n || slot->age != d->user >> 32)) wave_trap(0, "the driver answered twice");
  int64_t got = n->op.opcode == RATEV_RECV && d->result > 0 ? d->result : 0;
  ratev_driver_take(x->io.driver, d->user, got ? wave_string_room(&n->read, got) : NULL, (size_t)got);
  if (got) n->read.len += got, n->read.data[n->read.len] = 0;
  *slot = (struct wave_asked){.age = (slot->age + 1) & INT32_MAX, .next = x->io.slots_free};
  x->io.slots_free = i;
  n->op.user = 0;
  wave_net_next(n, d->result);
}

static void wave_net_call_back(wave_wait *w) {
  wave_net *n = (wave_net *)w;
  if (w->state == CALLED_BACK) return;
  w->state = CALLED_BACK;
  if (n->op.user) return wave_enqueue(&w->who->x->io.asked, w);
  wave_lookup *l = n->lookup;
  if (!l || !l->runs) wave_dequeue(w);
  else if (!wave_call_end(&l->call)) l->of = NULL, n->lookup = NULL; // it is let go of when it ends
  wave_net_over(n, -RATEV_ECANCELED);
}

// ---- names

static void wave_lookup_run(void *p) {
  wave_lookup *l = p;
  struct addrinfo *all = NULL;
  int64_t count = 0;
  if (getaddrinfo(l->host, NULL, &(struct addrinfo){.ai_socktype = SOCK_STREAM}, &all)) all = NULL;
  for (struct addrinfo *a = all; a; a = a->ai_next) count++;
  l->found = wave_check(calloc((size_t)count + 1, sizeof *l->found));
  for (struct addrinfo *a = all; a; a = a->ai_next) {
    struct ratev_addr *to = &l->found[l->count];
    to->port = l->port;
    if (a->ai_family == AF_INET) to->family = RATEV_AF_INET, memcpy(to->bytes, &((struct sockaddr_in *)a->ai_addr)->sin_addr, 4);
    else if (a->ai_family == AF_INET6) to->family = RATEV_AF_INET6, to->scope = ((struct sockaddr_in6 *)a->ai_addr)->sin6_scope_id, memcpy(to->bytes, &((struct sockaddr_in6 *)a->ai_addr)->sin6_addr, 16);
    else continue;
    l->count++;
  }
  if (all) freeaddrinfo(all);
  if (!l->count) l->error = NO_HOST;
}
static void wave_lookup_over(wave_tasks *x, wave_call *c) {
  (void)x;
  wave_lookup *l = (wave_lookup *)c;
  l->runs = false;
  if (l->of) wave_net_found(l->of); else wave_lookup_drop(l);
}
/// Splits `host:port`. An address that has colons itself stands in brackets.
static bool wave_host_port(str s, str *host, uint16_t *port) {
  int64_t colon = s.len - 1, number = 0;
  while (colon >= 0 && s.data[colon] != ':') colon--;
  if (colon < 1 || s.len - colon < 2 || s.len - colon > 6) return false;
  for (int64_t i = colon + 1; i < s.len; i++) {
    if (s.data[i] < '0' || s.data[i] > '9') return false;
    number = number * 10 + s.data[i] - '0';
  }
  bool brackets = s.data[0] == '[' && s.data[colon - 1] == ']';
  *host = brackets ? (str){s.data + 1, colon - 2} : (str){s.data, colon};
  *port = (uint16_t)number;
  return number <= UINT16_MAX && host->len > 0 && host->len < NI_MAXHOST && !memchr(host->data, 0, (size_t)host->len) && (brackets || !memchr(host->data, ':', (size_t)host->len));
}

// ---- how an operation begins

/// Whether it does. From then on it ends by `wave_net_over`, also if there is nothing to wait for.
static bool wave_net_begins(task *t, wave_net *n, wave_wait_kind kind, wave_at at) {
  *n = (wave_net){.fd = -1, .read = string_empty};
  if (!wave_begins(t, &n->w, kind, at)) return false;
  if (t->x->clock == VIRTUAL) wave_trap(at, "there is no network on simulated time yet, so neither a `test` nor a run with a seed can use `net`");
  t->x->io.out++;
  wave_pause(&n->w);
  return true;
}
static step wave_net_open(task *t, wave_net *n, wave_wait_kind kind, str address, wave_at at) {
  if (!wave_net_begins(t, n, kind, at)) return GONE;
  str host;
  uint16_t port;
  if (!wave_host_port(address, &host, &port) || (kind == IN_CONNECT && !port)) return wave_net_over(n, -RATEV_EINVAL), PAUSED;
  // Not counted with what the program allocates: a helper thread may still have it when that ends.
  wave_lookup *l = n->lookup = wave_check(calloc(1, sizeof *l + (size_t)host.len + 1));
  memcpy(l->host, host.data, (size_t)host.len);
  l->port = port, l->of = n;
  struct ratev_addr own = {.port = port};
  own.family = inet_pton(AF_INET, l->host, own.bytes) == 1 ? RATEV_AF_INET : inet_pton(AF_INET6, l->host, own.bytes) == 1 ? RATEV_AF_INET6 : RATEV_AF_NONE;
  if (own.family == RATEV_AF_NONE) {
    l->runs = true;
    wave_call_begin(&l->call, wave_lookup_run, l, wave_lookup_over, at);
    return PAUSED;
  }
  l->found = wave_check(malloc(sizeof own));
  *l->found = own, l->count = 1;
  wave_net_found(n);
  return PAUSED;
}
static step wave_net_accept(task *t, wave_net *n, int listener, wave_at at) {
  if (!wave_net_begins(t, n, IN_ACCEPT, at)) return GONE;
  n->op.fd = listener;
  wave_net_ask(n, RATEV_READABLE);
  return PAUSED;
}
static step wave_net_read(task *t, wave_net *n, wave_wait_kind kind, int fd, int64_t most, wave_at at) {
  if (UNLIKELY(most < 1)) wave_trap(at, "`net.read` asks for at least one byte, not for %lld", (long long)most);
  if (!wave_net_begins(t, n, kind, at)) return GONE;
  n->op.fd = fd, n->op.len = most < RATEV_MAX_DATA ? (uint64_t)most : RATEV_MAX_DATA;
  wave_net_ask(n, RATEV_RECV);
  return PAUSED;
}
/// `data` is lent until the operation ends.
static step wave_net_write(task *t, wave_net *n, int fd, str data, wave_at at) {
  if (!wave_net_begins(t, n, IN_WRITE, at)) return GONE;
  n->op.fd = fd, n->left = data;
  if (data.len) wave_net_ask(n, RATEV_SEND); else wave_net_over(n, 0);
  return PAUSED;
}

static int64_t wave_net_port(int listener) {
  union { struct sockaddr any; struct sockaddr_in four; struct sockaddr_in6 six; } a = {0};
  getsockname(listener, &a.any, &(socklen_t){sizeof a});
  return ntohs(a.any.sa_family == AF_INET6 ? a.six.sin6_port : a.four.sin_port);
}

// ---- how the scheduler asks

/// Only on the thread that opened the driver.
static void wave_io_work(wave_tasks *x) {
  for (wave_wait *w; (w = x->io.asked.first);) wave_dequeue(w), wave_net_tell(x, (wave_net *)w);
  struct ratev_done done[TURNS];
  int got = ratev_driver_poll(x->io.driver, done, TURNS, 1, 0, x->first ? 0 : x->io.patience);
  if (UNLIKELY(got < 0)) wave_trap(0, "the driver of `net` failed: %d", -got);
  for (int i = 0; i < got; i++) wave_net_land(x, &done[i]);
  pthread_mutex_lock(&wave_helpers.lock);
  wave_line over = wave_helpers.over;
  wave_helpers.over = (wave_line){0};
  pthread_mutex_unlock(&wave_helpers.lock);
  for (wave_call *c; (c = wave_line_take(&over));) c->over(x, c);
}
static void wave_io_for_another(wave_tasks *x) {
  wave_io_work(x);
  pthread_mutex_lock(&x->io.lock);
  x->io.looked = true;
  pthread_cond_signal(&x->io.answer);
  pthread_mutex_unlock(&x->io.lock);
}
/// Where each task has a thread, another than the driver's may be the one that finds nothing to do. The main task then waits
/// for its turn, and its thread looks meanwhile.
static void wave_io_look(wave_tasks *x, int64_t patience) {
  if (x->clock == VIRTUAL || (!patience && !x->io.out)) return;
  x->io.patience = patience;
  if (pthread_equal(pthread_self(), x->io.thread)) return wave_io_work(x);
  x->io.looked = false;
  wave_tell(&x->own, LOOKS);
  pthread_mutex_lock(&x->io.lock);
  while (!x->io.looked) pthread_cond_wait(&x->io.answer, &x->io.lock);
  pthread_mutex_unlock(&x->io.lock);
}

static void wave_io_open(wave_tasks *x) {
  if (x->clock == VIRTUAL) return;
  pthread_mutex_init(&x->io.lock, NULL);
  pthread_cond_init(&x->io.answer, NULL);
  x->io.thread = pthread_self();
  x->io.driver = ratev_driver_open(256);
  if (x->io.driver < 0) wave_trap(0, "the driver of `net` did not start: %lld", (long long)-x->io.driver);
  pthread_mutex_lock(&wave_helpers.lock);
  wave_helpers.driver = x->io.driver;
  pthread_mutex_unlock(&wave_helpers.lock);
}
/// Every task has ended, and an operation ends before its task does. So the driver has nothing left.
static void wave_io_close(wave_tasks *x) {
  if (x->clock == VIRTUAL) return;
  x->io.patience = 0;
  wave_io_work(x);
  ratev_driver_close(x->io.driver);
  if (x->io.slots_cap) wave_free(x->io.slots);
  pthread_mutex_destroy(&x->io.lock);
  pthread_cond_destroy(&x->io.answer);
}
