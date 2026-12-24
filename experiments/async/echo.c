// Prototype (a): waiting functions lowered by hand to state machines, over libratev and loopback TCP. `echo_loop`,
// `timed_echo`, `session` and `serve` are those of examples/echo.wave without the isolate, which 0.3 does not have.
// Clients talk, stay silent, stop reading, or are cancelled at a random moment, so that reads, writes, connects and calls
// on a helper thread are all cancelled while they are in flight. At the end nothing may be left: no block, no socket.
#include "rt.h"
#include <sys/socket.h>
#include <unistd.h>

#define TRY_AWAIT(state, call) \
  f->at = state; /* fallthrough */ \
  case state: \
  switch (call) { case PAUSED: return PAUSED; case GONE: goto gone; case DONE: break; }

// Long enough for every client that behaves.
#if __has_feature(thread_sanitizer)
static uint64_t session_ns = 5000 * 1000000ull;
#else
static uint64_t session_ns = 1500 * 1000000ull;
#endif

/* fn echo_loop(c: mut conn) fails net_err needs { suspend, io.net, alloc } {
       while true {
           let data = try await net.read(mut c, 4096)
           if len(data) == 0 { break }
           try await net.write(mut c, data)
       }
   } */
typedef struct {
  int at, error;
  conn *c;
  string data;
  union { net_read_f read; net_write_f write; } callee; // they never overlap, so they share the room
} echo_loop_f;
static step echo_loop(task *t, echo_loop_f *f) {
  switch (f->at) {
  case 0:
    for (;;) {
      f->callee.read = (net_read_f){0};
      TRY_AWAIT(1, net_read(t, &f->callee.read, f->c, 4096))
      if (f->callee.read.error) return f->error = f->callee.read.error, DONE;
      f->data = f->callee.read.ok;
      if (f->data.len == 0) {
        put(f->data.data);
        break;
      }
      f->callee.write = (net_write_f){0};
      TRY_AWAIT(2, net_write(t, &f->callee.write, f->c, f->data.data, f->data.len))
      put(f->data.data);
      if (f->callee.write.error) return f->error = f->callee.write.error, DONE;
    }
  }
  return DONE;
gone: // each `await` has its own way out: what is live differs
  if (f->at == 2) put(f->data.data);
  return GONE;
}

/* fn timed_echo(c: mut conn) fails net_err | timed_out needs { … } {
       try await nursery n within ms(…) { try await echo_loop(mut c) }
   } */
typedef struct { int at, error; conn *c; nursery n; bool cut; echo_loop_f loop; } timed_echo_f;
static step timed_echo(task *t, timed_echo_f *f) {
  switch (f->at) {
  case 0:
    nursery_open(t, &f->n, session_ns);
    f->loop = (echo_loop_f){.c = f->c};
    TRY_AWAIT(1, echo_loop(t, &f->loop))
    if (f->loop.error) nursery_fail(&f->n, f->loop.error);
    goto join;
  case 2:
    goto join;
  }
gone:
  f->cut = true;
join:
  f->at = 2;
  if (nursery_join(t, &f->n) == PAUSED) return PAUSED;
  f->error = f->n.error;
  // The block was cut short by its own nursery, which then failed, or by one further out.
  return f->cut && !f->error ? GONE : DONE;
}

/* fn session(c: move conn) needs { … } {
       defer await net.close(move c)
       await timed_echo(mut c) catch e { … }
   } */
static _Atomic long timed_out_sessions;
typedef struct { int at; conn c; scope shield; bool cut; union { timed_echo_f echo; net_close_f close; } callee; } session_f;
static step session(task *t, void *frame) {
  session_f *f = frame;
  switch (f->at) {
  case 0:
    f->callee.echo = (timed_echo_f){.c = &f->c};
    TRY_AWAIT(1, timed_echo(t, &f->callee.echo))
    timed_out_sessions += f->callee.echo.error == TIMED_OUT;
    goto leave_all;
  case 2:
    goto closing;
  }
gone:
  f->cut = true;
leave_all:
  enter(t, &f->shield, true);
  f->callee.close = (net_close_f){0};
  f->at = 2;
closing:
  if (net_close(t, &f->callee.close, f->c) == PAUSED) return PAUSED;
  leave(t, &f->shield);
  return f->cut ? GONE : DONE;
}

/* fn serve(server: mut listener) fails net_err needs { … } {
       try await nursery n {
           while true {
               let c = try await net.accept(mut server)
               spawn(n, fn[move c] { await session(move c) })
           }
       }
   } */
typedef struct { int at, listener; nursery n; bool cut; net_accept_f accept; } serve_f;
static step serve(task *t, void *frame) {
  serve_f *f = frame;
  switch (f->at) {
  case 0:
    nursery_open(t, &f->n, 0);
    for (;;) {
      f->accept = (net_accept_f){0};
      TRY_AWAIT(1, net_accept(t, &f->accept, f->listener))
      if (f->accept.error) {
        nursery_fail(&f->n, f->accept.error);
        goto join;
      }
      ((session_f *)spawn(t, &f->n, session, sizeof(session_f)))->c = f->accept.ok;
    }
  case 2:
    goto join;
  }
gone:
  f->cut = true;
join:
  f->at = 2;
  if (nursery_join(t, &f->n) == PAUSED) return PAUSED;
  return f->cut ? GONE : DONE;
}

// ---- clients

enum kind { TALKS, SILENT, DEAF, FICKLE };
static _Atomic long rounds_done, bytes_checked, deaf_ended, silent_ended;

static uint32_t next(uint32_t *seed) { return *seed = *seed * 1664525u + 1013904223u; }
static void doze(void *us) { usleep(*(useconds_t *)us); } // stands for getaddrinfo

/* fn client(kind, port, seed) {
       await resolve()                       // a C function that blocks
       let c = try await net.connect(addr)
       defer await net.close(move c)
       for round in 0..n { write a message; read until it has all come back; compare }
   } */
typedef struct {
  int at, port, round, rounds, error;
  enum kind kind;
  uint32_t seed;
  useconds_t us;
  conn c;
  string message;
  int64_t back;
  bool cut;
  scope shield;
  union { pausing help; net_connect_f connect; net_read_f read; net_write_f write; net_close_f close; } callee;
} talk_f;
static step talk(task *t, talk_f *f) {
  switch (f->at) {
  case 0:
    f->us = next(&f->seed) % 300;
    f->callee.help = (pausing){0};
    f->at = 1;
  case 1:
    switch (on_helper(t, &f->callee.help, doze, &f->us)) { case PAUSED: return PAUSED; case GONE: return GONE; case DONE: break; }
    f->callee.connect = (net_connect_f){0};
    f->at = 2;
  case 2:
    switch (net_connect(t, &f->callee.connect, f->port)) { case PAUSED: return PAUSED; case GONE: return GONE; case DONE: break; }
    if (f->callee.connect.error) return f->error = f->callee.connect.error, DONE;
    f->c = f->callee.connect.ok;
    for (; f->round < f->rounds; f->round++) {
      f->message.len = f->kind == DEAF ? 16 << 20 : 1 + next(&f->seed) % (f->round % 4 == 3 ? 300000 : 6000);
      f->message.data = get((size_t)f->message.len);
      for (int64_t i = 0; i < f->message.len; i++) f->message.data[i] = (uint8_t)(i * 7 + f->round);
      f->callee.write = (net_write_f){0};
      if (f->kind != SILENT) {
        TRY_AWAIT(3, net_write(t, &f->callee.write, &f->c, f->message.data, f->message.len))
        if (f->callee.write.error) {
          f->error = f->callee.write.error;
          goto leave_message;
        }
      }
      for (f->back = 0; f->back < f->message.len;) {
        f->callee.read = (net_read_f){0};
        TRY_AWAIT(4, net_read(t, &f->callee.read, &f->c, 65536))
        if (f->callee.read.error || !f->callee.read.ok.len) {
          put(f->callee.read.ok.data);
          f->error = NET_FAILED;
          goto leave_message;
        }
        for (int64_t i = 0; i < f->callee.read.ok.len; i++) CHECK(f->callee.read.ok.data[i] == f->message.data[f->back + i]);
        f->back += f->callee.read.ok.len, bytes_checked += f->callee.read.ok.len;
        put(f->callee.read.ok.data);
      }
      put(f->message.data);
      rounds_done++;
    }
    goto leave_all;
  case 5:
    goto closing;
  }
gone:
  f->cut = true;
leave_message:
  put(f->message.data);
leave_all:
  enter(t, &f->shield, true);
  f->callee.close = (net_close_f){0};
  f->at = 5;
closing:
  if (net_close(t, &f->callee.close, f->c) == PAUSED) return PAUSED;
  leave(t, &f->shield);
  return f->cut ? GONE : DONE;
}

/* nursery n within … { await talk(…) } catch e { } */
typedef struct { int at; uint64_t within; nursery n; bool cut; talk_f talk; } client_f;
static _Atomic long clients_cut;
static step client(task *t, void *frame) {
  client_f *f = frame;
  switch (f->at) {
  case 0:
    nursery_open(t, &f->n, f->within);
    TRY_AWAIT(1, talk(t, &f->talk))
    if (f->talk.kind == SILENT) CHECK(f->talk.error == NET_FAILED), silent_ended++;
    else if (f->talk.kind == DEAF) CHECK(f->talk.error == NET_FAILED), deaf_ended++;
    else if (f->talk.kind == TALKS) CHECK(!f->talk.error);
    goto join;
  case 2:
    goto join;
  }
gone:
  f->cut = true, clients_cut++;
join:
  f->at = 2;
  return nursery_join(t, &f->n);
}

/* nursery n { spawn(n, fn[mut c] { net.read(mut c, 8) }); spawn(n, fn() { fail }) }
   The read is called back in the round it was made in, and its bytes are there already. So it happened, and the task gets
   them although it is cancelled: they would be lost otherwise. */
static _Atomic long late_reads;
typedef struct { conn *c; net_read_f read; } late_f;
static step late(task *t, void *frame) {
  late_f *f = frame;
  step s = net_read(t, &f->read, f->c, 8);
  if (s != DONE) return s;
  CHECK(cancelled(t) && !f->read.error && f->read.ok.len == 5 && !memcmp(f->read.ok.data, "bytes", 5));
  put(f->read.ok.data), late_reads++;
  return DONE;
}
static step fails(task *t, void *frame) { return (void)frame, nursery_fail(t->in, FINISHED), DONE; }

/* try await nursery all {
       spawn(all, fn[mut server] { try await serve(mut server) })
       await nursery some { for i in 0..count { spawn(some, fn() { await client(i) }) } }
       fail finished                         // the only way to stop a server that never ends by itself
   } */
typedef struct { int at, count, listener, error, pair[2]; uint32_t seed; conn c; nursery all, some; } main_f;
static step wave_main(task *t, void *frame) {
  main_f *f = frame;
  switch (f->at) {
  case 0:
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, f->pair) && write(f->pair[0], "bytes", 5) == 5);
    f->c.fd = f->pair[1];
    nursery_open(t, &f->some, 0);
    ((late_f *)spawn(t, &f->some, late, sizeof(late_f)))->c = &f->c;
    spawn(t, &f->some, fails, 0);
    f->at = 3;
  case 3:
    if (nursery_join(t, &f->some) == PAUSED) return PAUSED;
    CHECK(f->some.error == FINISHED);
    close(f->pair[0]), close(f->pair[1]);
    nursery_open(t, &f->all, 0);
    ((serve_f *)spawn(t, &f->all, serve, sizeof(serve_f)))->listener = f->listener;
    nursery_open(t, &f->some, 0);
    for (int i = 0; i < f->count; i++) {
      client_f *c = spawn(t, &f->some, client, sizeof *c);
      enum kind kind = i % 4 == 3 ? FICKLE : i % 16 == 1 ? SILENT : i % 16 == 2 ? DEAF : TALKS;
      c->talk = (talk_f){.port = ratev_local_port(f->listener), .kind = kind, .seed = f->seed + (uint32_t)i * 77, .rounds = kind == FICKLE ? 1000 : 6};
      if (kind == FICKLE) c->within = 1 + next(&c->talk.seed) % (i % 8 == 7 ? 400000 : 300000000); // the first kind ends while it resolves or connects
    }
    f->at = 1;
  case 1:
    if (nursery_join(t, &f->some) == PAUSED) return PAUSED;
    nursery_fail(&f->all, FINISHED);
    f->at = 2;
  case 2:
    if (nursery_join(t, &f->all) == PAUSED) return PAUSED;
    f->error = f->all.error;
  }
  return DONE;
}

// Two threads run it at once, each with a runtime of its own. They share only the driver's own tables and the counts.
static void *both(void *seed) {
  main_f f = {.count = 64, .listener = ratev_tcp_listen(0x7f000001, 0, 128), .seed = *(uint32_t *)seed};
  CHECK(f.listener >= 0);
  run(wave_main, sizeof f, &f);
  CHECK(f.error == FINISHED);
  ratev_close(f.listener);
  return NULL;
}

int main(int count, char **args) {
  int repeats = count > 1 ? atoi(args[1]) : 1;
  for (uint32_t i = 0; i < (uint32_t)repeats; i++) {
    pthread_t other;
    uint32_t a = i * 2 + 1, b = i * 2 + 2;
    pthread_create(&other, NULL, both, &a);
    both(&b);
    pthread_join(other, NULL);
    CHECK(live_blocks == 0 && live_fds == 0 && late_reads == 2 * i + 2);
  }
  printf("%ld rounds, %ld MB compared; %ld sessions timed out, %ld silent and %ld deaf clients cut off, %ld clients cancelled\n", rounds_done, bytes_checked >> 20,
         timed_out_sessions, silent_ended, deaf_ended, clients_cut);
  printf("%ld operations cancelled in flight, %ld happened although they were called back; nothing left over\n", in_flight_cancelled, landed_anyway);
  printf("frames in bytes: echo_loop %zu, timed_echo %zu, session %zu, serve %zu; a task adds %zu\n", sizeof(echo_loop_f), sizeof(timed_echo_f), sizeof(session_f),
         sizeof(serve_f), sizeof(task));
}
