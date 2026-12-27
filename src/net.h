// Operations of `net`, copied below tasks.h into programs that have any. On real time src/io.h does them. On simulated
// time the network is one computer that has only itself to talk to, and it is all here: an operation is tried whenever the
// runtime looks, until it has happened. src/interp/loopback.rs is the same in the interpreter.
//
// Only a program that is made to be checked has simulated time. From any other one Clang takes that network out.

/// The variants of `net_err` in `std.wave`, in order.
enum { NET_BAD_ADDRESS, NET_UNKNOWN_HOST, NET_REFUSED, NET_UNREACHABLE, NET_DISCONNECTED, NET_IN_USE, NET_DENIED, NET_EXHAUSTED, NET_NOT_TEXT, NET_TOO_MUCH, NET_IO_FAILED };
/// An error that no system has a number for, as `error` below.
#define WAVE_NET(tag) ((1 << 16) + (tag))
#define NET_ERR(E, code) ((E){.tag = wave_net_tag(code), .as.v10._0 = (code)})

/// As much as is read at once.
enum { READS = 64 << 10 };

/// One operation of `net`.
typedef struct wave_net {
  wave_wait w;              // comes first
#ifdef WAVE_IO
  struct ratev_op op;       // what the driver is told, or has. It has it as long as `user` is set
  struct wave_lookup *lookup;
#endif
#ifdef WAVE_PROC
  struct wave_child *child; // an operation of `proc`: src/proc.h does all but talk to the driver
#endif
  int on;                   // the socket that it uses
  int32_t *half;            // of a `write` or `finish`: the half that it uses
  int fd;                   // the one that it gives, or -1
  int error;                // RATEV_E… or WAVE_NET(…), or 0
  int64_t most;             // of a `read`: what is asked for. Of a `read_all`: how much is not too much
  str left;                 // the address, or what is still to be written. It is lent until the operation ends
  string read;
} wave_net;

/// The halves of a connection, from a pointer to all of it or to one of them: what is read comes first, what is written last.
#define WAVE_INCOMING(c) ((int32_t *)(c))
#define WAVE_OUTGOING(c) ((int32_t *)((c) + 1) - 1)
/// What stands in the writing half in place of its socket once it sends no more. CUT_OFF: a part of a `write` went out and
/// the rest did not. Whatever came next would be read as that rest.
enum { FINISHED = -1, CUT_OFF = -2 };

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
  // 1025 is what C's own lookup has room for.
  return number <= UINT16_MAX && host->len > 0 && host->len < 1025 && !memchr(host->data, 0, (size_t)host->len) && (brackets || !memchr(host->data, ':', (size_t)host->len));
}
/// How much is to come next at most. A `read_all` asks for one byte past its limit, to know whether there is one.
static int64_t wave_net_wants(const wave_net *n) {
  if (n->w.kind == IN_READ) return n->most;
  return n->most - n->read.len < READS ? n->most - n->read.len + 1 : READS;
}
/// Room for `more` bytes behind those that are there.
static uint8_t *wave_string_room(string *s, int64_t more) {
  int64_t cap = s->len + more + 1;
  if (cap > s->cap) {
    if (cap < 2 * s->cap) cap = 2 * s->cap;
    s->data = s->cap ? wave_resize(s->data, s->cap, cap, 1) : wave_alloc(cap, 1);
    s->cap = cap;
  }
  return s->data + s->len;
}

// ---- the network on simulated time

/// The bytes that fit into one direction of a connection before they are read.
enum { ROOM = 64 << 10 };
/// So many connections wait at a listener. The next `connect` waits too.
enum { PENDING = 128 };
/// What port 0 is given, one after the other.
enum { FIRST_PORT = 49152, PORTS = 65536 - FIRST_PORT };
/// All names of the computer.
static const char *const wave_hosts[] = {"localhost", "127.0.0.1", "0.0.0.0", "::1", "::"};

struct wave_socket {
  /// ENDS: it sends no more. CUT: a connection whose other end was closed before it had read everything.
  enum { LISTENS, OPEN_END, ENDS, CUT, CLOSED } state;
  int port;                 // of a listener
  int other;                // of a connection: its other end
  int next;                 // among the listeners, or among what waits at one
  int first, last, waiting; // what waits at a listener
  uint8_t *unread;          // room for ROOM bytes, in a circle
  int64_t start, len;
};
/// No socket has number 0.
static int wave_socket_new(wave_loop *l, struct wave_socket s) {
  if (l->sockets.len == l->sockets.cap) wave_grow((wave_list *)&l->sockets, sizeof s);
  if (!l->sockets.len) l->sockets.data[l->sockets.len++] = (struct wave_socket){.state = CLOSED};
  l->sockets.data[l->sockets.len] = s;
  return (int)l->sockets.len++;
}
/// The listener at a port, or 0.
static int wave_listener_at(const wave_loop *l, int port) {
  int i = l->listeners;
  while (i && l->sockets.data[i].port != port) i = l->sockets.data[i].next;
  return i;
}
/// How many of `count` bytes go at once: all, unless a seed says otherwise.
static int64_t wave_some_of(wave_tasks *x, int64_t count) { return count - wave_draw(x, count); }

/// WAITS_ON: it cannot go on yet. MOVED: a part of it is done.
typedef enum { WAITS_ON, MOVED, ENDED } wave_tried;

static wave_tried wave_try_listen(wave_loop *l, wave_net *n, int port) {
  if (!port) {
    int64_t i = 0;
    while (i < PORTS && wave_listener_at(l, port = FIRST_PORT + (int)((l->given + i) % PORTS))) i++;
    if (i == PORTS) return n->error = WAVE_NET(NET_EXHAUSTED), ENDED;
    l->given += i + 1;
  }
  if (wave_listener_at(l, port)) return n->error = WAVE_NET(NET_IN_USE), ENDED;
  l->listeners = n->fd = wave_socket_new(l, (struct wave_socket){.state = LISTENS, .port = port, .next = l->listeners});
  return ENDED;
}
static wave_tried wave_try_connect(wave_loop *l, wave_net *n, int port) {
  int at = wave_listener_at(l, port);
  if (!at) return n->error = WAVE_NET(NET_REFUSED), ENDED;
  if (l->sockets.data[at].waiting == PENDING) return WAITS_ON;
  int far = n->fd = wave_socket_new(l, (struct wave_socket){.state = OPEN_END});
  far = l->sockets.data[n->fd].other = wave_socket_new(l, (struct wave_socket){.state = OPEN_END, .other = far});
  struct wave_socket *to = &l->sockets.data[at];
  if (to->waiting++) l->sockets.data[to->last].next = far; else to->first = far;
  to->last = far;
  return ENDED;
}
static wave_tried wave_try_read(wave_tasks *x, wave_net *n) {
  struct wave_socket *all = x->loop.sockets.data, *s = &all[n->on];
  if (s->state == CUT) return n->error = WAVE_NET(NET_DISCONNECTED), ENDED;
  if (!s->len) return all[s->other].state == CLOSED || all[s->other].state == ENDS ? ENDED : WAITS_ON;
  int64_t wants = wave_net_wants(n), count = wave_some_of(x, s->len < wants ? s->len : wants), first = count < ROOM - s->start ? count : ROOM - s->start;
  uint8_t *to = wave_string_room(&n->read, count);
  memcpy(to, s->unread + s->start, (size_t)first);
  memcpy(to + first, s->unread, (size_t)(count - first));
  n->read.data[n->read.len += count] = 0;
  s->start = (s->start + count) % ROOM, s->len -= count;
  if (n->w.kind == IN_READ) return ENDED;
  return n->read.len > n->most ? n->error = WAVE_NET(NET_TOO_MUCH), ENDED : MOVED;
}
static wave_tried wave_try_write(wave_tasks *x, wave_net *n) {
  if (!n->left.len) return ENDED;
  struct wave_socket *all = x->loop.sockets.data, *to = &all[all[n->on].other];
  if (all[n->on].state == CUT || to->state == CLOSED) return n->error = WAVE_NET(NET_DISCONNECTED), ENDED;
  int64_t fits = n->left.len < ROOM - to->len ? n->left.len : ROOM - to->len;
  if (!fits) return WAITS_ON;
  if (!to->unread) to->unread = wave_alloc(ROOM, 1);
  int64_t count = wave_some_of(x, fits), end = (to->start + to->len) % ROOM, first = count < ROOM - end ? count : ROOM - end;
  memcpy(to->unread + end, n->left.data, (size_t)first);
  memcpy(to->unread, n->left.data + first, (size_t)(count - first));
  to->len += count, n->left.data += count, n->left.len -= count;
  *n->half = n->left.len ? CUT_OFF : n->on;
  return n->left.len ? MOVED : ENDED;
}
static wave_tried wave_try_finish(wave_tasks *x, wave_net *n) {
  struct wave_socket *s = &x->loop.sockets.data[n->on];
  if (s->state == CUT) return n->error = WAVE_NET(NET_DISCONNECTED), ENDED;
  s->state = ENDS, *n->half = FINISHED;
  return ENDED;
}

/// What an operation on a half that sends no more gives. To finish twice changes nothing.
static int wave_no_more(const wave_net *n) { return n->w.kind == IN_FINISH && n->on == FINISHED ? 0 : WAVE_NET(NET_DISCONNECTED); }

static wave_tried wave_net_try(wave_tasks *x, wave_net *n) {
  wave_loop *l = &x->loop;
  if (n->on < 0) return n->error = wave_no_more(n), ENDED;
  switch (n->w.kind) {
    case IN_LISTEN: case IN_CONNECT: {
      str host;
      uint16_t port;
      if (!wave_host_port(n->left, &host, &port) || (n->w.kind == IN_CONNECT && !port)) return n->error = WAVE_NET(NET_BAD_ADDRESS), ENDED;
      for (size_t i = 0; i < sizeof wave_hosts / sizeof *wave_hosts; i++)
        if (str_eq(host, (str){(const uint8_t *)wave_hosts[i], (int64_t)strlen(wave_hosts[i])})) return n->w.kind == IN_LISTEN ? wave_try_listen(l, n, port) : wave_try_connect(l, n, port);
      return n->error = WAVE_NET(NET_UNKNOWN_HOST), ENDED;
    }
    case IN_ACCEPT: {
      struct wave_socket *at = &l->sockets.data[n->on];
      if (!at->waiting) return WAITS_ON;
      at->waiting--, n->fd = at->first, at->first = l->sockets.data[n->fd].next;
      return ENDED;
    }
    case IN_READ: case IN_READ_ALL: return wave_try_read(x, n);
    case IN_WRITE: return wave_try_write(x, n);
    case IN_FINISH: return wave_try_finish(x, n);
    case IN_SLEEP: case IN_SIGNAL: case IN_RECV: case IN_RESERVE: case IN_DRAIN: case IN_JOIN: case IN_PLACE:
#ifdef WAVE_IO
    case IN_C: case IN_FILE:
#endif
#ifdef WAVE_ACROSS
    case IN_PARTS:
#endif
#ifdef WAVE_PROC
    case IN_START: case IN_PIECE: case IN_END: case IN_STOP: case IN_RUN: case IN_ASKED:
#endif
      break;
  }
  __builtin_unreachable();
}
/// Tries every operation once, in the order in which they began, and says whether anything came of it.
static bool wave_try_all(wave_tasks *x) {
  bool any = false;
  for (wave_wait *w = x->loop.asked.first, *next; w; w = next) {
    next = w->next;
    wave_net *n = (wave_net *)w;
    wave_tried tried = wave_net_try(x, n);
    any |= tried != WAITS_ON;
    if (tried != ENDED) continue;
    if (n->error) string_drop(&n->read), n->read = string_empty;
    wave_dequeue(w);
    wave_over(w, HAPPENED);
  }
  return any;
}

/// What was on its way there is lost, as a system may lose it.
static void wave_cut(struct wave_socket *s) { if (s->state == OPEN_END || s->state == ENDS) s->state = CUT, s->len = 0; }
static void wave_unread_drop(struct wave_socket *s) { if (s->unread) wave_free(s->unread, ROOM, 1); }
static void wave_hang_up(wave_loop *l, int i) {
  struct wave_socket *all = l->sockets.data, *s = &all[i];
  if (s->state == LISTENS) {
    int *at = &l->listeners;
    while (*at != i) at = &all[*at].next;
    *at = s->next;
    for (int c = s->first; s->waiting--; c = all[c].next) all[c].state = CLOSED, wave_cut(&all[all[c].other]), wave_unread_drop(&all[c]);
  } else if (s->len) wave_cut(&all[s->other]);
  s->state = CLOSED;
  wave_unread_drop(s);
}
static void wave_loop_close(wave_loop *l) { if (l->sockets.cap) wave_free(l->sockets.data, l->sockets.cap, sizeof *l->sockets.data); }

// ---- how an operation begins

#ifdef WAVE_IO
static uint8_t wave_system_tag(int code);
static void wave_net_begin(wave_net *n);
static void wave_net_leave(wave_wait *w);
#else
// A `test` is always on simulated time, and never comes here.
static uint8_t wave_system_tag(int code) { return (void)code, NET_IO_FAILED; }
static void wave_net_begin(wave_net *n) { (void)n; }
static void wave_net_leave(wave_wait *w) { (void)w; }
static int ratev_local_port(int socket) { return socket; }
static void ratev_close(int socket) { (void)socket; }
#endif

static uint8_t wave_net_tag(int code) { return code < WAVE_NET(0) ? wave_system_tag(code) : (uint8_t)(code - WAVE_NET(0)); }

/// Every operation. `text` is lent until it ends.
static step wave_net_start(task *t, wave_net *n, wave_wait_kind kind, int on, int32_t *half, str text, int64_t most, wave_at at) {
  *n = (wave_net){.on = on, .half = half, .fd = -1, .most = most, .left = text, .read = string_empty};
  if (!wave_begins(t, &n->w, kind, at)) return GONE;
  wave_pause(&n->w);
  if (wave_on_loop(t->x)) wave_enqueue(&t->x->loop.asked, &n->w); else wave_net_begin(n);
  return PAUSED;
}
#ifdef WAVE_PROC
static void wave_child_call_back(wave_net *n);
static void wave_wish_leaves(wave_net *n);
static void wave_child_next(wave_net *n, int result);
#endif
/// The task was cancelled.
static void wave_net_call_back(wave_wait *w) {
#ifdef WAVE_PROC
  if (((wave_net *)w)->child) return wave_child_call_back((wave_net *)w);
  if (w->kind == IN_ASKED) return wave_wish_leaves((wave_net *)w);
#endif
  if (!wave_on_loop(w->who->x)) return wave_net_leave(w);
  wave_dequeue(w);
  string_drop(&((wave_net *)w)->read);
  wave_over(w, CALLED_OFF);
}
static int64_t wave_net_port(task *t, int listener) { return wave_on_loop(t->x) ? t->x->loop.sockets.data[listener].port : ratev_local_port(listener); }
static void wave_socket_close(task *t, int socket) { if (wave_on_loop(t->x)) wave_hang_up(&t->x->loop, socket); else ratev_close(socket); }
static void wave_net_close(task *t, int socket) {
  WAVE_HAD(t, A_SOCKET, .socket = socket);
  WAVE_OUTSIDE(t);
  wave_socket_close(t, socket);
  WAVE_INSIDE(t);
}
