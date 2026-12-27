// Runs small programs of tasks on src/tasks.h in both lowerings: with a thread for each task, and as state machines. It
// is started by tasks.py, which makes the programs up and compares what they do with a model of its own.
//   tasks programs FILE    one program a line; for each it prints how each lowering ran
//   tasks alone NAME       one of the rows at the end
//   tasks cost             what a spawn, a switch and a message take
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/types.h>
/// What still works when the system gives no more threads is asked without taking all it has.
enum { MOST_THREADS = 500 };
static int threads_left = MOST_THREADS;
static int create_some(pthread_t *t, const pthread_attr_t *how, void *(*run)(void *), void *arg) { return threads_left-- > 0 ? pthread_create(t, how, run, arg) : 35; }
#define pthread_create create_some
/// A place is its number here.
#define WAVE_PLACE(at) (at)
#include "runtime.h"
#include "tasks.h"
#include "crash.h"

enum { CHANNELS = 3, SIGNALS = 2, DEEP = 24, LEVELS = 80, DEFERS = 6, MOST_TASKS = 200, MOST_NOTES = 4000 };
#define MS(n) ((int64_t)(n) * 1000000)
#define CHECK(c) ((c) ? (void)0 : (printf("%s:%d: %s\n", __FILE__, __LINE__, #c), fflush(stdout), _Exit(3)))

// ---- a program

typedef struct node { char op; int id, a, b; struct node *body, *next; } node;

static node *read_block(FILE *f) {
  node *first = NULL, **end = &first;
  char op;
  while (fscanf(f, " %c", &op) == 1 && op != '}') {
    node *s = *end = calloc(1, sizeof *s);
    CHECK(s && fscanf(f, "%d %d %d {", &s->id, &s->a, &s->b) == 3);
    s->op = op;
    s->body = read_block(f);
    end = &s->next;
  }
  return first;
}

/// What all tasks of a program share.
typedef struct {
  wave_tasks x;
  wave_channel *channels[CHANNELS];
  bool drained[CHANNELS];
  int receiving[CHANNELS];
  wave_signal signals[SIGNALS];
  int count, notes;
} world;
/// What a task takes along: a sender for each channel or none, and the nurseries around it.
typedef struct { world *w; const node *body; nursery *around[DEEP]; bool sized[DEEP]; int depth; wave_sender *senders[CHANNELS]; } captures;

static void note(task *t, int id, const char *what) {
  if (((captures *)t->frame)->w->notes++ < MOST_NOTES) printf("%llu.%d%s@%llu ", (unsigned long long)t->id, id, what, (unsigned long long)wave_now(t->x) / 1000000);
}
/// Items are blocks of memory, so that one which is lost or freed twice is seen.
static int *item_new(int value) { int *p = wave_alloc(1, sizeof *p); return *p = value, p; }
static void item_drop(void *p) { printf("~%d ", **(int **)p); wave_free(*(int **)p, 1, sizeof(int)); }

static wave_at place(const node *s) { return (wave_at)s->id << 40 | 1; }

/// How a block ended.
typedef enum { FINE, FAILS, CUT } ending;

static void note_taken(task *t, const node *s, int *item) {
  char text[24];
  snprintf(text, sizeof text, "<%d", *item);
  note(t, s->id, text);
  wave_free(item, 1, sizeof *item);
}
/// A task whose frame begins as zero, in that slot if the nursery has so many.
static void *spawn_in(task *t, nursery *n, task *slot, step (*run)(task *, void *), wave_at at) {
  void *frame = slot ? wave_spawn_in(t, n, slot, run, at) : wave_spawn(t, n, run, at);
  return n->room ? memset(frame, 0, n->room) : frame;
}
static void *spawn(task *t, nursery *n, step (*run)(task *, void *), wave_at at) { return spawn_in(t, n, NULL, run, at); }
/// The places of a nursery of a fixed size, which the compiler puts into a frame. Nothing if it grows.
static char *places(nursery *n, int count) {
  if (!count) return NULL;
  char *slots = aligned_alloc(16, (size_t)count * (sizeof(task) + n->room));
  CHECK(slots);
  wave_add_slots(n, slots, count);
  return slots;
}
/// Statements that need no wait. The rest are written once for each lowering.
static void at_once(task *t, captures *c, const node *s) {
  world *w = c->w;
  switch (s->op) {
    case 'N': wave_notify(&w->signals[s->a]); break;
    case 'O': if (c->senders[s->a]) { int *item = item_new(s->id); note(t, s->id, wave_offer(c->senders[s->a], &item) ? "+" : "-"); } break;
    case 'X': wave_sender_drop(c->senders[s->a]), c->senders[s->a] = NULL; break;
  }
}
static captures *start_task(task *t, captures *c, const node *s, task *slot, step (*run)(task *, void *)) {
  captures *k = spawn_in(t, c->around[c->depth - 1 - s->a], slot, run, place(s));
  // Lexically, what is around the task is what is around the nursery it belongs to.
  *k = (captures){.w = c->w, .body = s->body, .depth = c->depth - s->a};
  memcpy(k->around, c->around, sizeof k->around);
  memcpy(k->sized, c->sized, sizeof k->sized);
  for (int i = 0; i < CHANNELS; i++) {
    if (!c->senders[i]) continue;
    if (s->b >> i & 1) k->senders[i] = wave_sender_copy(c->senders[i]);
    else if (s->b >> (i + CHANNELS) & 1) k->senders[i] = c->senders[i], c->senders[i] = NULL;
    wave_sender_hold(k->senders[i], wave_task_of(k));
  }
  return k;
}
/// The end of a task: what it owns goes, and a failure is told to its nursery.
static void finish(task *t, captures *c, ending how) {
  for (int i = 0; i < CHANNELS; i++) wave_sender_drop(c->senders[i]);
  note(t, 0, (const char *[]){"fine", "fails", "cut"}[how]);
  if (t->in && how == FAILS) wave_fail(t->in);
}
/// What a nursery comes to, once `wave_join` has said how.
static ending joined(task *t, const node *s, nursery *n, step how) {
  if (how == GONE) return CUT;
  note(t, s->id, (const char *[]){"over", "failed", "late"}[n->end]);
  return n->end != OPEN && s->b & 1 ? FAILS : FINE;
}

// ---- with a thread for each task: as a compiler would write it for a stack

static ending block(task *t, captures *c, const node *s);
static step task_on_thread(task *t, void *frame) {
  captures *c = frame;
  finish(t, c, block(t, c, c->body));
  return DONE;
}
static ending statement(task *t, captures *c, const node *s) {
  world *world = c->w;
  wave_wait w;
  wave_at at = place(s);
  switch (s->op) {
    case 'S': if (wave_await(&w, wave_sleep(t, &w, MS(s->a), at)) == GONE) return CUT; note(t, s->id, ""); return FINE;
    case 'W': if (wave_await(&w, wave_wait_for(t, &w, &world->signals[s->a], at)) == GONE) return CUT; note(t, s->id, ""); return FINE;
    case 'R': {
      if (world->drained[s->a]) return FINE;
      int *item;
      world->receiving[s->a]++;
      step how = wave_await(&w, wave_recv(t, &w, world->channels[s->a], &item, at));
      world->receiving[s->a]--;
      if (how == GONE) return CUT;
      if (w.state == HAPPENED) note_taken(t, s, item); else note(t, s->id, "none");
      return FINE;
    }
    case 'T': {
      if (!c->senders[s->a]) return FINE;
      if (wave_await(&w, wave_reserve(t, &w, c->senders[s->a], at)) == GONE) return CUT;
      if (w.state == REFUSED) return note(t, s->id, "closed"), FAILS;
      note(t, s->id, "room");
      wave_slot slot = {world->channels[s->a]};
      // The slot borrows from the sender, so the block keeps that.
      ending how = block(t, c, s->body);
      if (s->b && how == FINE) { int *item = item_new(s->id); wave_put(&slot, &item); }
      wave_slot_drop(&slot);
      return how;
    }
    case 'D': {
      wave_channel *channel = world->channels[s->a];
      if (world->drained[s->a] || world->receiving[s->a]) return FINE;
      world->drained[s->a] = true;
      scope shield;
      wave_shield(t, &shield);
      wave_await(&w, wave_drain(t, &w, channel, at));
      for (int *item; wave_channel_take(channel, &item);) note_taken(t, s, item);
      wave_leave(&shield);
      wave_receiver_drop(channel);
      note(t, s->id, "drained");
      return FINE;
    }
    case 'Y': {
      nursery n;
      wave_nursery_open(t, &n, sizeof(captures), at);
      char *slots = places(&n, s->b >> 1);
      if (s->a >= 0) wave_within(&n, MS(s->a));
      c->sized[c->depth] = slots;
      c->around[c->depth++] = &n;
      if (block(t, c, s->body) == FAILS) wave_fail(&n);
      c->depth--;
      step ended = wave_await(&w, wave_join(t, &w, &n, at));
      free(slots);
      return joined(t, s, &n, ended);
    }
    case 'P': {
      if (c->w->count++ >= MOST_TASKS) return FINE;
      task *slot = NULL;
      if (c->sized[c->depth - 1 - s->a]) {
        wave_await(&w, wave_take_place(t, &w, c->around[c->depth - 1 - s->a], at));
        slot = w.into;
      }
      start_task(t, c, s, slot, task_on_thread);
      // It has started, and now the cancel counts.
      return slot && t->scope->cancelled ? CUT : FINE;
    }
    case 'L': for (int i = 0; i < s->a; i++) { ending how = block(t, c, s->body); if (how != FINE) return how; } return FINE;
    case 'E': return FAILS;
    default: at_once(t, c, s); return FINE;
  }
}
static ending block(task *t, captures *c, const node *s) {
  const node *later[DEFERS];
  int n = 0;
  ending how = FINE;
  for (; s && how == FINE; s = s->next)
    if (s->op == 'F') later[n++] = s->body; else how = statement(t, c, s);
  while (n) {
    scope shield;
    wave_shield(t, &shield);
    CHECK(block(t, c, later[--n]) == FINE);
    wave_leave(&shield);
  }
  return how;
}

// ---- as state machines: the same statements, with all that lives across a pause in the frame

/// One block that is under way, and the statement in it. `at` counts the pauses that the statement has passed.
typedef struct { const node *s, *later[DEFERS]; int n, at, round; ending how; bool in_defer; wave_wait w; nursery nursery; char *places; scope shield; wave_slot slot; int *item; } level;
/// The captures come first, so that both lowerings start a task alike.
typedef struct { captures c; int top; bool begun; level levels[LEVELS]; } machine;

static void push(machine *m, const node *body) { CHECK(++m->top < LEVELS); m->levels[m->top] = (level){.s = body}; }

static step task_as_machine(task *t, void *frame) {
  machine *m = frame;
  captures *c = &m->c;
  world *world = c->w;
  if (!m->begun) m->begun = true, m->top = -1, push(m, c->body);
  for (;;) {
    level *l = &m->levels[m->top];
    const node *s = l->s;
    step how;
// Goes on with the next statement, or ends the block.
#define NEXT { l->at = 0, l->s = s->next; continue; }
#define LEAVE(e) { l->how = (e), l->at = 0, l->s = NULL; continue; }
// The operation runs once. When it pauses, the machine returns, and comes back to ask how it ended.
#define WAIT(call) if (l->at == 0) { l->at = 1; if ((how = (call)) == PAUSED) return PAUSED; } else how = wave_waited(&l->w);
    if (!s) {
      if (l->in_defer) wave_leave(&l->shield), l->in_defer = false;
      if (l->n) { wave_shield(t, &l->shield), l->in_defer = true; push(m, l->later[--l->n]); continue; }
      if (m->top-- == 0) return finish(t, c, l->how), DONE;
      // The block that this one was in goes on, or ends in the same way.
      level *up = l - 1;
      if (up->s && up->s->op != 'Y' && up->s->op != 'T' && l->how != FINE) up->how = l->how, up->s = NULL;
      else if (up->s && (up->s->op == 'Y' || up->s->op == 'T')) up->round = l->how;
      continue;
    }
    switch (s->op) {
      case 'F': l->later[l->n++] = s->body; NEXT
      case 'S':
        WAIT(wave_sleep(t, &l->w, MS(s->a), place(s)))
        if (how == GONE) LEAVE(CUT)
        note(t, s->id, "");
        NEXT
      case 'W':
        WAIT(wave_wait_for(t, &l->w, &world->signals[s->a], place(s)))
        if (how == GONE) LEAVE(CUT)
        note(t, s->id, "");
        NEXT
      case 'R':
        if (l->at == 0) {
          if (world->drained[s->a]) NEXT
          world->receiving[s->a]++;
        }
        WAIT(wave_recv(t, &l->w, world->channels[s->a], &l->item, place(s)))
        world->receiving[s->a]--;
        if (how == GONE) LEAVE(CUT)
        if (l->w.state == HAPPENED) note_taken(t, s, l->item); else note(t, s->id, "none");
        NEXT
      case 'T':
        if (l->at == 0 && !c->senders[s->a]) NEXT
        if (l->at < 2) {
          WAIT(wave_reserve(t, &l->w, c->senders[s->a], place(s)))
          if (how == GONE) LEAVE(CUT)
          if (l->w.state == REFUSED) { note(t, s->id, "closed"); LEAVE(FAILS) }
          note(t, s->id, "room");
          l->slot = (wave_slot){world->channels[s->a]};
          l->at = 2;
          push(m, s->body);
          continue;
        }
        if (s->b && l->round == FINE) { int *item = item_new(s->id); wave_put(&l->slot, &item); }
        wave_slot_drop(&l->slot);
        if (l->round != FINE) LEAVE(l->round)
        NEXT
      case 'D': {
        wave_channel *channel = world->channels[s->a];
        if (l->at == 0) {
          if (world->drained[s->a] || world->receiving[s->a]) NEXT
          world->drained[s->a] = true;
          wave_shield(t, &l->shield);
        }
        WAIT(wave_drain(t, &l->w, channel, place(s)))
        while (wave_channel_take(channel, &l->item)) note_taken(t, s, l->item);
        wave_leave(&l->shield);
        wave_receiver_drop(channel);
        note(t, s->id, "drained");
        NEXT
      }
      case 'Y':
        if (l->at == 0) {
          wave_nursery_open(t, &l->nursery, sizeof(machine), place(s));
          l->places = places(&l->nursery, s->b >> 1);
          if (s->a >= 0) wave_within(&l->nursery, MS(s->a));
          c->sized[c->depth] = l->places;
          c->around[c->depth++] = &l->nursery;
          l->at = 2;
          push(m, s->body);
          continue;
        }
        if (l->at == 2) {
          if (l->round == FAILS) wave_fail(&l->nursery);
          c->depth--;
          l->at = 0;
        }
        WAIT(wave_join(t, &l->w, &l->nursery, place(s)))
        free(l->places);
        l->round = joined(t, s, &l->nursery, how);
        if (l->round != FINE) LEAVE(l->round)
        NEXT
      case 'P': {
        bool sized = c->sized[c->depth - 1 - s->a];
        if (l->at == 0 && c->w->count++ >= MOST_TASKS) NEXT
        if (sized) { WAIT(wave_take_place(t, &l->w, c->around[c->depth - 1 - s->a], place(s))) }
        start_task(t, c, s, sized ? l->w.into : NULL, task_as_machine);
        if (sized && t->scope->cancelled) LEAVE(CUT)
        NEXT
      }
      case 'L':
        if (l->at == 0) l->round = 0, l->at = 1;
        if (l->round++ == s->a) NEXT
        push(m, s->body);
        continue;
      case 'E': LEAVE(FAILS)
      default: at_once(t, c, s); NEXT
    }
  }
}
// ---- running them

typedef struct { uint64_t seed; int caps[CHANNELS]; node *body; } program;

static void run_program(const program *p, bool machines) {
  world *w = calloc(1, sizeof *w);
  machine *m = calloc(1, sizeof *m);
  CHECK(w && m);
  printf(machines ? "machine " : "thread ");
  threads_left = MOST_THREADS;
  task *t = wave_tasks_open(&w->x, VIRTUAL, p->seed);
  m->c = (captures){.w = w, .body = p->body};
  t->frame = m;
  for (int i = 0; i < CHANNELS; i++) w->channels[i] = wave_channel_new(t, p->caps[i], sizeof(int *), item_drop, NULL, &m->c.senders[i], 1);
  if (machines) t->run = task_as_machine, wave_drive(t);
  else task_on_thread(t, m);
  for (int i = 0; i < CHANNELS; i++) if (!w->drained[i]) wave_receiver_drop(w->channels[i]);
  wave_tasks_close(&w->x);
  printf("end%s\n", wave_live ? " LEAK" : "");
  wave_live = 0;
  free(m), free(w);
}

/// A trap ends the process, so the programs run in a child, and another one goes on after the program that trapped.
static int run_programs(int count, char **args) {
  (void)count;
  FILE *f = fopen(args[2], "r");
  CHECK(f);
  int n = 0;
  CHECK(fscanf(f, "%d", &n) == 1);
  static program *all; // never freed, and LeakSanitizer finds it here
  all = calloc((size_t)n, sizeof *all);
  CHECK(all);
  for (int i = 0; i < n; i++) {
    CHECK(fscanf(f, "%llu %d %d %d {", (unsigned long long *)&all[i].seed, &all[i].caps[0], &all[i].caps[1], &all[i].caps[2]) == 4);
    all[i].body = read_block(f);
  }
  fclose(f);
  volatile int *at = mmap(0, sizeof *at, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  CHECK(at != MAP_FAILED);
  dup2(1, 2);
  for (*at = 0; *at < 2 * n; ++*at) {
    fflush(stdout);
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
      for (; *at < 2 * n; ++*at) {
        alarm(20);
        run_program(&all[*at / 2], *at % 2);
      }
      fflush(stdout);
      _Exit(0);
    }
    int status = 0;
    waitpid(child, &status, 0);
    if (WIFEXITED(status) && (WEXITSTATUS(status) == TRAPPED || !WEXITSTATUS(status))) continue;
    printf("BROKEN %d\n", status);
    fflush(stdout);
  }
  return 0;
}

// ---- what no random program shows

/// Tasks for all of these: each takes `n` along.
typedef struct { int64_t n; int64_t *sum; wave_signal *signal; char *itself; } counted;

static step adds_one(task *t, void *frame) { (void)t; *((counted *)frame)->sum += 1; return DONE; }
static step waits(task *t, void *frame) {
  wave_wait w;
  if (wave_await(&w, wave_wait_for(t, &w, ((counted *)frame)->signal, 1)) == DONE) *((counted *)frame)->sum += 1;
  return DONE;
}
static void join(task *t, nursery *n) { wave_wait w; wave_await(&w, wave_join(t, &w, n, 1)); }

/// Tasks that never wait need one thread, and the memory of one after another.
static void alone_many(task *t) {
  nursery n;
  int64_t sum = 0;
  wave_nursery_open(t, &n, sizeof(counted), 1);
  for (int round = 0; round < 1000; round++) {
    for (int i = 0; i < 100; i++) ((counted *)spawn(t, &n, adds_one, 1))->sum = &sum;
    wave_wait w;
    wave_await(&w, wave_sleep(t, &w, 1, 1));
  }
  CHECK(n.slots <= 128);
  join(t, &n);
  CHECK(sum == 100000 && !t->x->idle->next);
}
static void alone_threads(task *t) {
  nursery n;
  wave_signal go = {0};
  int64_t sum = 0;
  wave_nursery_open(t, &n, sizeof(counted), 1);
  for (int i = 0; i < 40; i++) *(counted *)wave_spawn(t, &n, waits, (wave_at)(i + 1) << 40 | 1) = (counted){.sum = &sum, .signal = &go};
  threads_left = 20;
  join(t, &n);
}
/// Frames do not move while a nursery grows, and 20,000 waiting state machines are no trouble.
static step machine_waits(task *t, void *frame) {
  struct { counted c; wave_wait w; } *f = frame;
  if (!f->w.who) {
    f->c.itself = frame;
    if (wave_wait_for(t, &f->w, f->c.signal, 1) == PAUSED) return PAUSED;
  }
  CHECK(f->c.itself == frame);
  *f->c.sum += f->c.n;
  return wave_waited(&f->w);
}
typedef struct { nursery n; wave_wait w; wave_signal go; int64_t sum; int at; } grows;
static step growing(task *t, void *frame) {
  grows *f = frame;
  switch (f->at) {
    case 0:
      wave_nursery_open(t, &f->n, sizeof(counted) + sizeof(wave_wait), 1);
      for (int i = 0; i < 20000; i++) *(counted *)spawn(t, &f->n, machine_waits, 1) = (counted){.n = i, .sum = &f->sum, .signal = &f->go};
      f->at = 1;
      if (wave_sleep(t, &f->w, 5, 1) == PAUSED) return PAUSED;
    case 1:
      for (int i = 0; i < 20000; i++) wave_notify(&f->go);
      f->at = 2;
      if (wave_join(t, &f->w, &f->n, 1) == PAUSED) return PAUSED;
    default: return wave_waited(&f->w);
  }
}
static void alone_grows(task *t) {
  grows *f = calloc(1, sizeof *f);
  t->run = growing, t->frame = f;
  wave_drive(t);
  CHECK(f->sum == (int64_t)20000 * 19999 / 2);
  free(f);
}
/// The real clock: three tasks that sleep 20 ms side by side take less than 60, and none less than 20.
static step sleeps(task *t, void *frame) {
  wave_wait w;
  (void)frame;
  wave_await(&w, wave_sleep(t, &w, MS(20), 1));
  return DONE;
}
static void alone_clock(task *t) {
  t->x->clock = REAL;
  uint64_t before = wave_now(t->x);
  nursery n;
  wave_nursery_open(t, &n, 0, 1);
  wave_within(&n, MS(10000));
  for (int i = 0; i < 3; i++) spawn(t, &n, sleeps, 1);
  join(t, &n);
  uint64_t took = wave_now(t->x) - before;
  CHECK(n.end == OPEN && took >= (uint64_t)MS(20));
  if (took >= (uint64_t)MS(60)) printf("slow: %llu ns\n", (unsigned long long)took);
}
/// Io that nobody plugged in: a nursery that never ends by itself is ended by the real clock.
static void alone_late(task *t) {
  t->x->clock = REAL;
  nursery n;
  wave_signal never = {0};
  int64_t sum = 0;
  wave_nursery_open(t, &n, sizeof(counted), 1);
  wave_within(&n, MS(5));
  *(counted *)wave_spawn(t, &n, waits, 1) = (counted){.sum = &sum, .signal = &never};
  join(t, &n);
  CHECK(n.end == TIMED_OUT && sum == 0);
}
/// The five seconds may run out while nobody cleans up, as when a call into C goes on after the cancel. Nothing here waits
/// like that, so the timer is taken away by hand, as it is once it has fired. Whoever cleans up after that is late.
static step cleans_twice(task *t, void *frame) {
  (void)frame;
  wave_wait w;
  wave_signal never = {0};
  CHECK(wave_await(&w, wave_wait_for(t, &w, &never, 1)) == GONE);
  scope shield;
  wave_shield(t, &shield);
  wave_await(&w, wave_sleep(t, &w, MS(1), 1));
  wave_timer_unset(t->x, &t->in->timer);
  wave_await(&w, wave_sleep(t, &w, MS(1), 1));
  wave_leave(&shield);
  return DONE;
}
static void alone_overdue(task *t) {
  nursery n;
  wave_nursery_open(t, &n, 0, (wave_at)7 << 40 | 1);
  wave_within(&n, MS(1));
  spawn(t, &n, cleans_twice, 1);
  join(t, &n);
}
/// A task that recurses for ever hits the end of its own stack, and that is a trap too.
__attribute__((noinline)) static int64_t deep(volatile char *before, int64_t n) {
  volatile char here[4096];
  here[0] = before ? before[0] : (char)n;
  return deep(here, n + 1) + here[0];
}
static step recurses(task *t, void *frame) { (void)t, (void)frame; return deep(NULL, 0) ? DONE : GONE; }
static void alone_stack(task *t) {
  static wave_function none[1];
  wave_functions = none;
  nursery n;
  wave_nursery_open(t, &n, 0, 1);
  wave_spawn(t, &n, recurses, 1);
  join(t, &n);
}
static void nothing_to_drop(void *p) { (void)p; }
static void alone_room(task *t) {
  wave_sender *s;
  wave_channel_new(t, 0, 8, nothing_to_drop, NULL, &s, (wave_at)4 << 40 | 2);
}
/// Ends a chain of nested nurseries that no recursion could follow: 20,000 owners, each waiting for the next.
typedef struct { int64_t left; int at; nursery n; wave_wait w; int64_t *ended; } nested;
static step nests(task *t, void *frame) {
  nested *f = frame;
  if (f->at == 0) {
    f->at = 1;
    if (f->left) {
      wave_nursery_open(t, &f->n, sizeof *f, 1);
      *(nested *)wave_spawn(t, &f->n, nests, 1) = (nested){.left = f->left - 1, .ended = f->ended};
      if (wave_join(t, &f->w, &f->n, 1) == PAUSED) return PAUSED;
    } else if (wave_sleep(t, &f->w, MS(1000), 1) == PAUSED) return PAUSED;
  }
  CHECK(wave_waited(&f->w) == GONE || t->id == 0);
  ++*f->ended;
  return GONE;
}
static void alone_nested(task *t) {
  int64_t ended = 0;
  nested *f = calloc(1, sizeof *f);
  *f = (nested){.left = 20000, .ended = &ended};
  t->run = nests, t->frame = f;
  // The outermost nursery fails while all of them wait.
  t->run(t, f);
  for (bool failed = false; !f->w.state || f->w.state == WAITING;) {
    if (!t->x->first && !failed) failed = wave_fail(&f->n);
    task *c = wave_next(t->x);
    if (c != t && c->run(c, c->frame) != PAUSED) wave_ended(c);
  }
  CHECK(ended == 20000 && f->n.end == FAILED);
  free(f);
}

static const struct { const char *name; void (*run)(task *); } ALONE[] = {
  {"many", alone_many}, {"threads", alone_threads}, {"grows", alone_grows}, {"clock", alone_clock}, {"late", alone_late}, {"overdue", alone_overdue},
  {"stack", alone_stack}, {"room", alone_room}, {"nested", alone_nested},
};
static int run_alone(int count, char **args) {
  (void)count;
  for (size_t i = 0; i < sizeof ALONE / sizeof *ALONE; i++) {
    if (strcmp(ALONE[i].name, args[2])) continue;
    wave_tasks x;
    ALONE[i].run(wave_tasks_open(&x, VIRTUAL, 0));
    wave_tasks_close(&x);
    return 0;
  }
  return 2;
}

// ---- what it costs

static double seconds(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec + (double)t.tv_nsec * 1e-9; }
enum { SPAWN, SPAWN_WAITS, SWITCH, MESSAGE, MESSAGE_FULL };
typedef struct { int what; int64_t left; wave_signal *mine, *other; wave_channel *c; wave_sender *s; int64_t got; int at; wave_wait w; } worker;

static step switches(task *t, void *frame) {
  worker *f = frame;
  for (; f->left; f->left--) {
    wave_notify(f->other);
    wave_await(&f->w, wave_wait_for(t, &f->w, f->mine, 1));
  }
  wave_notify(f->other);
  return DONE;
}
static step sends(task *t, void *frame) {
  worker *f = frame;
  for (; f->left; f->left--) {
    wave_await(&f->w, wave_reserve(t, &f->w, f->s, 1));
    wave_slot slot = {f->c};
    wave_put(&slot, &f->left);
  }
  wave_sender_drop(f->s);
  return DONE;
}
static step receives(task *t, void *frame) {
  worker *f = frame;
  while (wave_await(&f->w, wave_recv(t, &f->w, f->c, &f->got, 1)), f->w.state == HAPPENED);
  return DONE;
}
static step pauses(task *t, void *frame) { worker *f = frame; wave_await(&f->w, wave_sleep(t, &f->w, 1, 1)); return DONE; }

static step switches_m(task *t, void *frame) {
  worker *f = frame;
  if (f->at) goto back;
  for (f->at = 1; f->left; f->left--) {
    wave_notify(f->other);
    if (wave_wait_for(t, &f->w, f->mine, 1) == PAUSED) return PAUSED;
  back:;
  }
  wave_notify(f->other);
  return DONE;
}
static step sends_m(task *t, void *frame) {
  worker *f = frame;
  if (f->at) goto back;
  for (f->at = 1; f->left; f->left--) {
    if (wave_reserve(t, &f->w, f->s, 1) == PAUSED) return PAUSED;
  back:;
    wave_slot slot = {f->c};
    wave_put(&slot, &f->left);
  }
  wave_sender_drop(f->s);
  return DONE;
}
static step receives_m(task *t, void *frame) {
  worker *f = frame;
  if (f->at) goto back;
  for (f->at = 1;;) {
    if (wave_recv(t, &f->w, f->c, &f->got, 1) == PAUSED) return PAUSED;
  back:
    if (f->w.state != HAPPENED) return DONE;
  }
}
static step pauses_m(task *t, void *frame) {
  worker *f = frame;
  return f->at++ ? DONE : wave_sleep(t, &f->w, 1, 1);
}
static step ends(task *t, void *frame) { (void)t, (void)frame; return DONE; }

typedef struct { int what, batch; int64_t n; bool machines; nursery nursery; wave_wait w; wave_signal a, b; int at; } bench;
static void bench_start(task *t, bench *f) {
  bool m = f->machines;
  wave_nursery_open(t, &f->nursery, sizeof(worker), 1);
  if (f->what == SWITCH) {
    *(worker *)wave_spawn(t, &f->nursery, m ? switches_m : switches, 1) = (worker){.left = f->n / 2, .mine = &f->a, .other = &f->b};
    *(worker *)wave_spawn(t, &f->nursery, m ? switches_m : switches, 1) = (worker){.left = f->n / 2, .mine = &f->b, .other = &f->a};
  } else {
    wave_sender *s;
    wave_channel *c = wave_channel_new(t, f->what == MESSAGE ? 64 : 1, 8, nothing_to_drop, NULL, &s, 1);
    *(worker *)wave_spawn(t, &f->nursery, m ? sends_m : sends, 1) = (worker){.left = f->n, .c = c, .s = s};
    *(worker *)wave_spawn(t, &f->nursery, m ? receives_m : receives, 1) = (worker){.c = c};
  }
}
static step bench_main(task *t, void *frame) {
  bench *f = frame;
  if (f->at == 1) goto spawned;
  if (f->at == 2) goto joined;
  if (f->what == SPAWN || f->what == SPAWN_WAITS) {
    wave_nursery_open(t, &f->nursery, sizeof(worker), 1);
    for (; f->n > 0; f->n -= f->batch) {
      for (int i = 0; i < f->batch; i++) spawn(t, &f->nursery, f->what == SPAWN ? ends : f->machines ? pauses_m : pauses, 1);
      f->at = 1;
      if (f->machines) { if (wave_sleep(t, &f->w, 9, 1) == PAUSED) return PAUSED; }
      else wave_await(&f->w, wave_sleep(t, &f->w, 9, 1));
    spawned:;
    }
  } else bench_start(t, f);
  f->at = 2;
  if (!f->machines) wave_await(&f->w, wave_join(t, &f->w, &f->nursery, 1));
  else if (wave_join(t, &f->w, &f->nursery, 1) == PAUSED) return PAUSED;
joined:
  return DONE;
}
static int by_size(const void *a, const void *b) { return (*(const double *)a > *(const double *)b) - (*(const double *)a < *(const double *)b); }
static int run_cost(int count, char **args) {
  (void)count, (void)args;
  static const struct { const char *name; int what, batch; int64_t threads, machines; } rows[] = {
    {"spawn a task that ends without a wait, and end it", SPAWN, 100, 1000000, 1000000},
    {"spawn a task that sleeps once, 100 at a time", SPAWN_WAITS, 100, 20000, 1000000},
    {"switch to another task", SWITCH, 0, 100000, 4000000},
    {"message, room for 64", MESSAGE, 0, 400000, 4000000},
    {"message, room for 1", MESSAGE_FULL, 0, 100000, 4000000},
  };
  printf("ns each, median of 7 (lowest to highest)\n");
  for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) {
    printf("%-50s", rows[i].name);
    for (int machines = 0; machines < 2; machines++) {
      double took[7];
      int64_t n = machines ? rows[i].machines : rows[i].threads;
      for (int k = 0; k < 7; k++) {
        wave_tasks x;
        threads_left = MOST_THREADS;
        task *t = wave_tasks_open(&x, VIRTUAL, 0);
        bench f = {.what = rows[i].what, .batch = rows[i].batch, .n = n, .machines = machines};
        t->run = bench_main, t->frame = &f;
        double before = seconds();
        if (machines) wave_drive(t); else bench_main(t, &f);
        took[k] = (seconds() - before) / (double)n * 1e9;
        wave_tasks_close(&x);
      }
      qsort(took, 7, sizeof *took, by_size);
      printf("  %s %7.1f (%.1f to %.1f)", machines ? "machine" : "thread", took[3], took[0], took[6]);
    }
    printf("\n");
    fflush(stdout);
  }
  printf("bytes: a task %zu, a nursery %zu, a wait %zu, a shield %zu, a channel %zu, a sender %zu\n", sizeof(task), sizeof(nursery), sizeof(wave_wait), sizeof(scope), sizeof(wave_channel), sizeof(wave_sender));
  return 0;
}

static int start(int count, char **args) {
  if (count > 2 && !strcmp(args[1], "alone")) return run_alone(count, args);
  if (count > 1 && !strcmp(args[1], "cost")) return run_cost(count, args);
  return 2;
}
int main(int count, char **args) {
  static const char *const paths[] = {"t"};
  wave_paths = paths;
  // Forking has to happen before there is a second thread. Each child gets by with the stack it has.
  if (count > 2 && !strcmp(args[1], "programs")) {
    static uint8_t stack[2 * GUARD];
    wave_stack_end = stack + GUARD;
    return run_programs(count, args);
  }
  return wave_main(paths, count, args, start);
}
