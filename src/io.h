// What the tasks of a program wait for outside of it, copied below net.h into programs that have any of it: calls that
// block, on helper threads, and sockets, through the driver, which is libratev. Both end a wait with `wave_over`.
//
// An operation here is one wait for its task, however many the driver needs for it: what comes next is asked for as soon as
// the last one has ended, whatever the task does. So nothing here knows how a task pauses.
//
// The driver copies what is sent when it is told, and hands out what came once it is done. No memory of the program is
// ever known to the kernel, and an operation that was called back ends only with the driver's own answer.
//
// To compile this C by hand, link it with the files that vendor/libratev/ORIGIN names.
#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/resource.h>
#include <sys/socket.h>

// ---- calls that block

/// How the files that the program may have open are shared out: an eighth is the most threads that have tasks, each with up
/// to two for its driver. A half is for the items of a loop, so that each can hold one, and a quarter for calls that open one.
typedef enum { FOR_CALLS = 4, FOR_ITEMS = 2, FOR_THREADS = 8 } wave_files_for;
static int64_t wave_files(wave_files_for part) {
  struct rlimit files;
  if (getrlimit(RLIMIT_NOFILE, &files) || files.rlim_cur > INT32_MAX) return INT32_MAX;
  return files.rlim_cur < part ? 1 : (int64_t)files.rlim_cur / part;
}

/// At most so many run at once, or as many as `wave_files` has for them. The rest stand in line.
enum { HELPERS = 64 };
#define WAVE_HELPER_STACK ((size_t)8 << 20)

typedef struct wave_call {
  wave_wait w;              // comes first
  void (*run)(void *);
  void *with;
  void (*over)(wave_tasks *, struct wave_call *); // back among the tasks
  struct wave_call *next;
  bool begun;
  struct wave_home *home;   // of the task that made it
  struct wave_pool *pool;
} wave_call;
typedef struct { wave_call *first, *last; } wave_line;

/// Where the calls that tasks of one thread made come back to when they are over, and the driver that is told. A lookup that
/// nobody waits for any more may outlast the tasks, and then its helper thread frees both.
typedef struct wave_home {
  wave_line over;
  int64_t driver, calls;    // of which none has come back and been seen
  bool left;                // the tasks are gone
} wave_home;
/// Threads that take calls out of a line.
typedef struct wave_pool {
  pthread_cond_t more;
  wave_line line;
  int64_t waiting;          // in the line
  int64_t threads, idle, most;
  int64_t (*room)(void);    // how many there may be
  bool (*starts)(int64_t number); // one more, which runs `wave_help`
} wave_pool;
/// Around all pools and what comes back from them.
static pthread_mutex_t wave_helpers_lock = PTHREAD_MUTEX_INITIALIZER;
#ifdef WAVE_AWAY
/// For the work of isolates, see away.h.
static wave_pool wave_workers;
#endif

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

WAVE_CODE(WAVE_BEGINS) static void *wave_help(void *of) {
  wave_pool *pool = of;
  wave_listen_here();
  pthread_mutex_lock(&wave_helpers_lock);
  for (;;) {
    wave_call *c = wave_line_take(&pool->line);
    if (!c) {
      pool->idle++;
      pthread_cond_wait(&pool->more, &wave_helpers_lock);
      pool->idle--;
      continue;
    }
    pool->waiting--;
    c->begun = true;
    pthread_mutex_unlock(&wave_helpers_lock);
    c->run(c->with);
    pthread_mutex_lock(&wave_helpers_lock);
    wave_home *home = c->home;
    if (home->left) {
      c->over(NULL, c);
      if (!--home->calls) free(home);
      continue;
    }
    wave_line_add(&home->over, c);
    ratev_driver_notify(home->driver);
  }
  return NULL;
}
static int64_t wave_helpers_room(void) { return WAVE_LEAST(HELPERS, wave_files(FOR_CALLS)); }
static bool wave_helper_starts(int64_t number);
static wave_pool wave_helpers = {.more = PTHREAD_COND_INITIALIZER, .room = wave_helpers_room, .starts = wave_helper_starts};
static bool wave_helper_starts(int64_t number) {
  (void)number;
  pthread_t thread;
  pthread_attr_t how;
  pthread_attr_init(&how);
  bool starts = !pthread_attr_setstacksize(&how, WAVE_HELPER_STACK) && !pthread_attr_setdetachstate(&how, PTHREAD_CREATE_DETACHED) && !wave_thread_start(&thread, &how, wave_help, &wave_helpers);
  pthread_attr_destroy(&how);
  return starts;
}
static void wave_call_begin(wave_tasks *x, wave_pool *pool, wave_call *c, void (*run)(void *), void *with, void (*over)(wave_tasks *, wave_call *), wave_at at) {
  c->run = run, c->with = with, c->over = over, c->begun = false, c->home = x->io.home, c->pool = pool;
  pthread_mutex_lock(&wave_helpers_lock);
  c->home->calls++;
  wave_line_add(&pool->line, c);
  if (!pool->most) pool->most = pool->room();
  bool another = ++pool->waiting > pool->idle && pool->threads < pool->most, failed = false;
  if (!another) pthread_cond_signal(&pool->more);
  // Those that are there do what they can.
  else if (pool->starts(pool->threads + 1)) pool->threads++;
  else failed = !pool->threads;
  pthread_mutex_unlock(&wave_helpers_lock);
  if (failed) wave_trap(at, "the system has no thread left for a call that blocks");
}
/// Takes a call out of the line, unless a thread has begun it.
static bool wave_call_end(wave_call *c) {
  pthread_mutex_lock(&wave_helpers_lock);
  bool begun = c->begun;
  if (!begun) {
    wave_call *before = NULL;
    wave_line *line = &c->pool->line;
    for (wave_call *at = line->first; at != c; at = at->next) before = at;
    if (before) before->next = c->next; else line->first = c->next;
    if (line->last == c) line->last = before;
    c->pool->waiting--;
    c->home->calls--;
  }
  pthread_mutex_unlock(&wave_helpers_lock);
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
  wave_call_begin(t->x, &wave_helpers, c, run, with, wave_call_over, at);
  return wave_pause(&c->w);
}

// ---- files

typedef struct {
  wave_call call;
  str path, more;
  wave_source file, *from;
  const wave_source *lent;
#ifdef WAVE_STAYS
  wave_source was;          // `from` before
#endif
  string text;
  int64_t size, place;
  int fd;
  wave_facts facts;
  wave_names names;
  int code;
  wave_pace pace;
} wave_file_call;
/// What was opened at once goes on from there.
static bool wave_file_is_open(wave_file_call *f) {
  if (!f->file.more) return false;
  f->code = file_more(&f->file, &f->file.next, FIRST_BYTES, WHERE_IT_WAS, MAY_WAIT);
  if (f->code) file_close(&f->file);
  return true;
}
static void wave_file_open(void *p) { wave_file_call *f = p; if (!wave_file_is_open(f)) f->code = file_open(f->path, &f->file, f->pace); }
static void wave_file_open_under(void *p) { wave_file_call *f = p; if (!wave_file_is_open(f)) f->code = file_open_under(f->path, f->more, &f->file, f->pace); }
/// `size` is how much is wanted here.
static void wave_file_next(void *p) {
  wave_file_call *f = p;
  if (f->pace == AT_ONCE) { f->code = file_next(f->from, f->size, &f->text, AT_ONCE); return; }
  f->code = file_more(f->from, &f->text, f->size, WHERE_IT_WAS, MAY_WAIT);
  if (f->code) string_drop(&f->text);
}
static void wave_file_read_at(void *p) { wave_file_call *f = p; f->code = file_read_at(f->lent, f->place, f->size, &f->text, f->pace); }
static void wave_file_facts(void *p) { wave_file_call *f = p; f->code = file_facts(f->path, false, &f->facts, f->pace); }
static void wave_file_facts_behind(void *p) { wave_file_call *f = p; f->code = file_facts(f->path, true, &f->facts, f->pace); }
static void wave_file_real_path(void *p) { wave_file_call *f = p; f->code = file_real_path(f->path, &f->text, f->pace); }
static void wave_term_read(void *p) { wave_file_call *f = p; f->code = term_read(f->size, &f->text, f->pace); }
static void wave_file_size(void *p) { wave_file_call *f = p; f->code = file_size(f->path, &f->size, f->pace); }
/// What is in memory costs less than the way to a helper and back, so that is asked for here first.
static step wave_file_now(task *t, wave_file_call *f, void (*run)(void *), wave_at at) {
  if (!wave_begins(t, &f->call.w, IN_FILE, at)) return GONE;
#ifdef WAVE_STAYS
  if (f->from) f->was = *f->from;
#endif
  f->pace = AT_ONCE, run(f);
  if (f->code != WOULD_WAIT) return wave_at_once(&f->call.w, HAPPENED);
  return f->pace = MAY_WAIT, wave_on_helper(t, &f->call, IN_FILE, run, f, at);
}
#ifndef WAVE_ACROSS
static bool wave_is_alone(const task *t) { return (void)t, false; }
#endif
/// The system may have the path in memory and the names in it not, so this may take a while.
static step wave_file_list_near(task *t, wave_file_call *f, void (*run)(void *), wave_at at) {
  if (wave_is_alone(t)) return wave_file_now(t, f, run, at);
  return f->pace = MAY_WAIT, wave_on_helper(t, &f->call, IN_FILE, run, f, at);
}
static void wave_call_leaves(wave_wait *w) {
  if (!wave_call_end((wave_call *)w)) return;
  if (w->kind == IN_FILE) {
    wave_file_call *f = (wave_file_call *)w;
    if (f->file.more) file_close(&f->file);
    // Nothing that was read is lost for whoever reads the file afterwards.
    if (f->from) f->from->next = f->text, f->from->at = 0;
  }
  w->who->x->io.out--;
  wave_over(w, CALLED_OFF);
}
static void wave_directory_make(void *p) { wave_file_call *f = p; f->code = directory_make(f->path); }
static void wave_directory_remove(void *p) { wave_file_call *f = p; f->code = directory_remove(f->path); }
static void wave_file_remove(void *p) { wave_file_call *f = p; f->code = file_remove(f->path); }
static void wave_file_rename(void *p) { wave_file_call *f = p; f->code = file_rename(f->path, f->more); }
static void wave_append_open(void *p) { wave_file_call *f = p; f->fd = -1, f->code = append_open(f->path, &f->fd); }
static void wave_append_write(void *p) { wave_file_call *f = p; f->code = append_write(f->fd, f->more); }
static void wave_file_persist(void *p) { wave_file_call *f = p; f->code = file_write(f->path, f->more); }
static void wave_file_list(void *p) { wave_file_call *f = p; f->names = (wave_names){(void *)wave_nowhere, 0, 0}, f->code = dir_read(f->path, &f->names, f->pace); }

// ---- sockets

/// What the driver has under a number. `next` counts the free ones, and zero is none.
struct wave_asked { struct wave_net *of; uint32_t age, next; };

struct wave_lookup;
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

static const struct { int code; uint8_t tag; } wave_net_errors[] = {
  {RATEV_EINVAL, NET_BAD_ADDRESS}, {RATEV_ECONNREFUSED, NET_REFUSED},
  {RATEV_EHOSTUNREACH, NET_UNREACHABLE}, {RATEV_ENETUNREACH, NET_UNREACHABLE}, {RATEV_ENETDOWN, NET_UNREACHABLE}, {RATEV_ETIMEDOUT, NET_UNREACHABLE},
  {RATEV_ECONNRESET, NET_DISCONNECTED}, {RATEV_EPIPE, NET_DISCONNECTED}, {RATEV_ENOTCONN, NET_DISCONNECTED}, {RATEV_ECONNABORTED, NET_DISCONNECTED},
  {RATEV_EADDRINUSE, NET_IN_USE}, {RATEV_EACCES, NET_DENIED}, {RATEV_EPERM, NET_DENIED},
  // The last is for a connection that finds no free port.
  {RATEV_EMFILE, NET_EXHAUSTED}, {RATEV_ENFILE, NET_EXHAUSTED}, {RATEV_ENOBUFS, NET_EXHAUSTED}, {RATEV_ENOMEM, NET_EXHAUSTED}, {RATEV_EADDRNOTAVAIL, NET_EXHAUSTED},
};
static uint8_t wave_system_tag(int code) {
  for (size_t i = 0; i < sizeof wave_net_errors / sizeof *wave_net_errors; i++) if (wave_net_errors[i].code == code) return wave_net_errors[i].tag;
  return NET_IO_FAILED;
}

/// The driver copies what it sends, so a long text goes to it in parts.
enum { SENDS = 128 << 10, BACKLOG = 1024 };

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
#ifdef WAVE_PROC
  if (n->child) return wave_child_next(n, result);
  if (n->w.kind == IN_ASKED) return wave_wish_heard(result);
#endif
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
      if (result <= 0) break;
      if (n->read.len > n->most) return wave_net_over(n, -WAVE_NET(NET_TOO_MUCH));
      n->op.len = (uint64_t)wave_net_wants(n);
      return wave_net_ask(n, RATEV_RECV);
    case IN_WRITE:
      if (result < 0) break;
      n->left.data += result, n->left.len -= result;
      *n->half = n->left.len ? CUT_OFF : n->on;
      if (n->left.len) return wave_net_ask(n, RATEV_SEND);
      break;
    case IN_FINISH:
      if (result >= 0) *n->half = FINISHED;
      break;
    case IN_READ: break;
#ifdef WAVE_PROC
    case IN_START: case IN_PIECE: case IN_END: case IN_STOP: case IN_RUN: case IN_ASKED:
#endif
    case IN_SLEEP: case IN_SIGNAL: case IN_RECV: case IN_RESERVE: case IN_DRAIN: case IN_JOIN: case IN_PLACE: case IN_C: case IN_FILE: case IN_LISTEN:
#ifdef WAVE_ACROSS
    case IN_PARTS:
#endif
#ifdef WAVE_AWAY
    case IN_WORK:
#endif
      __builtin_unreachable();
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
      io->slots = io->slots_cap ? wave_resize(io->slots, io->slots_cap, cap, sizeof *io->slots) : wave_alloc(cap, sizeof *io->slots);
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

static void wave_net_leave(wave_wait *w) {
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
  if (!l->count) l->error = WAVE_NET(NET_UNKNOWN_HOST);
}
static void wave_lookup_over(wave_tasks *x, wave_call *c) {
  (void)x;
  wave_lookup *l = (wave_lookup *)c;
  l->runs = false;
  if (l->of) wave_net_found(l->of); else wave_lookup_drop(l);
}
// ---- how an operation begins

static void wave_net_look_up(wave_net *n) {
  str host;
  uint16_t port;
  if (!wave_host_port(n->left, &host, &port) || (n->w.kind == IN_CONNECT && !port)) return wave_net_over(n, -RATEV_EINVAL);
  // Not counted with what the program allocates: a helper thread may still have it when that ends.
  wave_lookup *l = n->lookup = wave_check(calloc(1, sizeof *l + (size_t)host.len + 1));
  memcpy(l->host, host.data, (size_t)host.len);
  l->port = port, l->of = n;
  struct ratev_addr own = {.port = port};
  own.family = inet_pton(AF_INET, l->host, own.bytes) == 1 ? RATEV_AF_INET : inet_pton(AF_INET6, l->host, own.bytes) == 1 ? RATEV_AF_INET6 : RATEV_AF_NONE;
  if (own.family == RATEV_AF_NONE) {
    l->runs = true;
    return wave_call_begin(n->w.who->x, &wave_helpers, &l->call, wave_lookup_run, l, wave_lookup_over, n->w.at);
  }
  l->found = wave_check(malloc(sizeof own));
  *l->found = own, l->count = 1;
  wave_net_found(n);
}
/// From here on it ends by `wave_net_over`, also if there is nothing to wait for.
static void wave_net_begin(wave_net *n) {
  n->w.who->x->io.out++;
  n->op.fd = n->on;
  if (n->on < 0) return wave_net_over(n, -wave_no_more(n));
  switch (n->w.kind) {
    case IN_LISTEN: case IN_CONNECT: return wave_net_look_up(n);
    case IN_ACCEPT: return wave_net_ask(n, RATEV_READABLE);
    case IN_READ: case IN_READ_ALL:
      n->op.len = wave_net_wants(n) < RATEV_MAX_DATA ? (uint64_t)wave_net_wants(n) : RATEV_MAX_DATA;
      return wave_net_ask(n, RATEV_RECV);
    case IN_WRITE: return n->left.len ? wave_net_ask(n, RATEV_SEND) : wave_net_over(n, 0);
    case IN_FINISH:
      n->op.len = RATEV_SHUT_WRITE;
      return wave_net_ask(n, RATEV_SHUTDOWN);
#ifdef WAVE_PROC
    case IN_START: case IN_PIECE: case IN_END: case IN_STOP: case IN_RUN: case IN_ASKED:
#endif
    case IN_SLEEP: case IN_SIGNAL: case IN_RECV: case IN_RESERVE: case IN_DRAIN: case IN_JOIN: case IN_PLACE: case IN_C: case IN_FILE:
#ifdef WAVE_ACROSS
    case IN_PARTS:
#endif
#ifdef WAVE_AWAY
    case IN_WORK:
#endif
      __builtin_unreachable();
  }
}

// ---- how the scheduler asks

/// Only on the thread that opened the driver.
static void wave_io_work(wave_tasks *x) {
  for (wave_wait *w; (w = x->io.asked.first);) wave_dequeue(w), wave_net_tell(x, (wave_net *)w);
  struct ratev_done done[TURNS];
  int got = ratev_driver_poll(x->io.driver, done, TURNS, 1, 0, x->first ? 0 : x->io.patience);
  // A signal ends a wait early, such as the one that lets a stopped program go on.
  if (UNLIKELY(got < 0 && got != -RATEV_EINTR)) wave_trap(0, "the driver of `net` failed: %d", -got);
  for (int i = 0; i < got; i++) wave_net_land(x, &done[i]);
  pthread_mutex_lock(&wave_helpers_lock);
  wave_line over = x->io.home->over;
  x->io.home->over = (wave_line){0};
  for (wave_call *c = over.first; c; c = c->next) x->io.home->calls--;
  pthread_mutex_unlock(&wave_helpers_lock);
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
  if (!patience && !x->io.out) return;
  x->io.patience = patience;
  if (pthread_equal(pthread_self(), x->io.thread)) return wave_io_work(x);
  x->io.looked = false;
  wave_tell(&x->own, LOOKS);
  pthread_mutex_lock(&x->io.lock);
  while (!x->io.looked) pthread_cond_wait(&x->io.answer, &x->io.lock);
  pthread_mutex_unlock(&x->io.lock);
}

/// `net`, `fs`, waiting C and the threads of an `await par for` all need it, so none of them is blamed.
COLD static void wave_no_driver(int error) {
  const char *why = "for a reason that it does not name";
  switch (error) {
#define WAVE_WHY(name, value) case value: why = strerror(name); break;
    RATEV_ERRORS(WAVE_WHY)
#undef WAVE_WHY
  }
  wave_trap(0, "the system refused what tasks need to wait for files, sockets and other threads: %s%s", why, error == RATEV_EMFILE ? ". `ulimit -n` says how many this program may have open, and can allow more" : "");
}
#ifdef WAVE_LIBRARY
/// A child of `fork` has none of the helper threads, and of what they had to do only what this thread waits for, which is
/// nothing. A helper tells the driver while it holds this lock, and the driver has a lock of its own, which it
/// registered before.
static wave_fork wave_helpers_fork;
static void wave_helpers_hold(void) {
  if (wave_fork_begins(&wave_helpers_fork)) pthread_mutex_lock(&wave_helpers_lock);
  wave_fork_holds(&wave_helpers_fork);
}
static void wave_helpers_let_go(void) { if (wave_fork_ends(&wave_helpers_fork)) pthread_mutex_unlock(&wave_helpers_lock); }
static void wave_pool_forget(wave_pool *pool) {
  pool->line = (wave_line){0};
  pool->waiting = pool->threads = pool->idle = 0;
  pthread_cond_init(&pool->more, NULL);
}
static void wave_helpers_forget(void) {
  wave_pool_forget(&wave_helpers);
#ifdef WAVE_AWAY
  wave_pool_forget(&wave_workers);
#endif
  wave_helpers_let_go();
}
static wave_first wave_helpers_once = WAVE_FIRST;
static void wave_helpers_first(void) {
#ifndef WAVE_CHECKED
  // As for the hands of `par for`: whoever holds this lock may want that of the slabs.
  wave_once(&wave_shelves_once, wave_shelves_first);
#endif
  wave_must("to tell of a `fork`", pthread_atfork(wave_helpers_hold, wave_helpers_let_go, wave_helpers_forget));
}
#endif
static void wave_io_open(wave_tasks *x) {
  if (x->clock == VIRTUAL) return;
  pthread_mutex_init(&x->io.lock, NULL);
  pthread_cond_init(&x->io.answer, NULL);
  x->io.thread = pthread_self();
  x->io.driver = ratev_driver_open(256);
#ifdef WAVE_ACROSS
  // Whoever started that thread goes on without it.
  if (x->number && x->io.driver < 0) return;
#endif
  if (x->io.driver < 0) wave_no_driver((int)-x->io.driver);
#ifdef WAVE_LIBRARY
  wave_once(&wave_helpers_once, wave_helpers_first);
#else
#ifdef __linux__
#ifdef WAVE_ACROSS
  if (!x->number)
#endif
  // The table of open files has room for 64. When it grows, every thread that opens one stands still until all cores have
  // seen the new one, which is many milliseconds. Before there is a second thread it costs nothing.
  close(fcntl(0, F_DUPFD_CLOEXEC, (int)WAVE_LEAST(1023, wave_files(1) - 1)));
#endif
#endif
  // Not counted with what the program allocates, since it may outlast that.
  x->io.home = wave_check(calloc(1, sizeof *x->io.home));
  x->io.home->driver = x->io.driver;
}
/// Every task has ended, and an operation ends before its task does. So the driver has nothing left.
static void wave_io_close(wave_tasks *x) {
  if (x->clock == VIRTUAL) return;
  x->io.patience = 0;
  wave_io_work(x);
  pthread_mutex_lock(&wave_helpers_lock);
  // Some may have ended since.
  for (wave_call *c; (c = wave_line_take(&x->io.home->over)); x->io.home->calls--) c->over(x, c);
  x->io.home->left = true;
  bool last = !x->io.home->calls;
  pthread_mutex_unlock(&wave_helpers_lock);
  if (last) free(x->io.home);
  ratev_driver_close(x->io.driver);
#ifdef WAVE_PROC
#ifdef WAVE_ACROSS
  if (!x->number)
#endif
  wave_wishes_close();
#endif
  if (x->io.slots_cap) wave_free(x->io.slots, x->io.slots_cap, sizeof *x->io.slots);
  pthread_mutex_destroy(&x->io.lock);
  pthread_cond_destroy(&x->io.answer);
}
