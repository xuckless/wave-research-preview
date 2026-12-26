// `await isolate.run`, copied behind isolate.h into programs whose tasks have any.
//
// Work begins on the thread of its task, since most is done before a helper thread would have heard of it. If it is not,
// that is thrown away, and it begins again on a helper. It has changed nothing, so nobody can tell but by the clock. The
// caller waits, so what it lent stays as it is. No task ever moves, nor does work that runs.

/// How long work has on the thread of its task, in nanoseconds. That is what one request can cost all the others there.
/// experiments/away/ has what more and less cost.
enum { FIRST_TRY = 200000 };

typedef struct wave_away {
  wave_call call;           // comes first
  void (*run)(struct wave_away *);
  int64_t most, within;
  wave_deep depth;          // of the caller
  wave_watched *there;      // of the helper that has it. This and `off` are changed with the lock of the helpers around it
  bool off;                 // the task was cancelled
  bool cut;                 // and so the work was thrown away
  bool no_place;            // it never began
} wave_away;

/// The other cores, of which nobody takes one from the tasks.
static int64_t wave_workers_room(void) {
  long cores = wave_cores();
  return cores < 3 ? 1 : WAVE_LEAST(cores - 1, MOST_HELPERS);
}
static bool wave_worker_starts(int64_t number) { return wave_thread_with_stack(FOR_WORK + (int)number - 1, wave_help, &wave_workers); }
static wave_pool wave_workers = {.more = PTHREAD_COND_INITIALIZER, .room = wave_workers_room, .starts = wave_worker_starts};

/// Whether the last work of this thread was thrown away.
static bool wave_was_cut(void) {
  bool cut = wave_thrown;
  return wave_thrown = false, cut;
}
/// Work prints, or begins an isolate that may say why it traps. Neither may happen twice.
COLD static void wave_try_over(void) { wave_cut_off(); }

/// Runs it on the thread of its task, which may itself be in an isolate.
static void wave_run_here(wave_away *w) {
  WAVE_INSIDE(w->call.w.who);
  wave_tried_in = wave_in;
  w->run(w);
  WAVE_OUTSIDE(w->call.w.who);
}
/// The same for as long as a first try may take. False if it has to begin again.
static bool wave_try_here(wave_away *w) {
  if (UNLIKELY(!wave_mine_watched)) wave_watched_begins();
  int64_t until = wave_moment() + FIRST_TRY;
  atomic_store(&wave_mine_watched->off, until);
  if (UNLIKELY(until < atomic_load(&wave_watch.next))) wave_watch_call(FIRST_TRY);
  wave_tries_first = true;
  wave_run_here(w);
  wave_tries_first = false;
  atomic_store_explicit(&wave_mine_watched->off, INT64_MAX, memory_order_relaxed);
  return !wave_was_cut();
}
#ifdef WAVE_STAYS
/// Runs it on a helper. The isolate around it pays for the memory, so its side goes along, and what is too much for that one
/// ends here and is told where the task goes on.
static void wave_run_with_side(wave_away *w) {
  task *t = w->call.w.who;
  if (!t->side) return w->run(w);
  jmp_buf here;
  for (wave_stay *s = t->stay; s; s = s->outer) s->here = s->work.own.back, s->work.own.back = &here;
  wave_side_swap(t->side);
  wave_tried_in = wave_in;
  if (!_setjmp(here)) w->run(w);
  wave_side_swap(t->side);
  wave_tried_in = NULL;
  for (wave_stay *s = t->stay; s; s = s->outer) s->work.own.back = s->here, s->here = NULL;
}
#else
#define wave_run_with_side(w) (w)->run(w)
#endif
/// The same on a helper, for as long as nobody calls it off.
static void wave_run_there(void *p) {
  wave_away *w = p;
  if (UNLIKELY(!wave_mine_watched)) wave_watched_begins();
  pthread_mutex_lock(&wave_helpers_lock);
  bool off = w->off;
  if (!off) w->there = wave_mine_watched;
  pthread_mutex_unlock(&wave_helpers_lock);
  if (!off) wave_run_with_side(w);
  pthread_mutex_lock(&wave_helpers_lock);
  w->there = NULL;
  atomic_store_explicit(&wave_mine_watched->off, INT64_MAX, memory_order_relaxed);
  pthread_mutex_unlock(&wave_helpers_lock);
  w->cut = wave_was_cut() || off;
  wave_thread_over();
}
static void wave_away_ends(wave_away *w, int state) {
  task *t = w->call.w.who;
  if (w->call.w.timer.place) wave_timer_unset(t->x, &w->call.w.timer);
  t->x->io.out--;
  wave_over(&w->call.w, state);
}
static void wave_away_over(wave_tasks *x, wave_call *c) {
  (void)x;
  wave_away_ends((wave_away *)c, ((wave_away *)c)->cut ? CALLED_OFF : HAPPENED);
}
/// It has waited for a helper as long as it might have run.
static void wave_away_waited(wave_wait *w) {
  wave_away *a = (wave_away *)w;
  if (!wave_call_end(&a->call)) return;
  a->no_place = true;
  a->run(a);
  wave_away_ends(a, HAPPENED);
}
/// The task is cancelled, and goes on once the work has seen that.
static void wave_away_leaves(wave_wait *w) {
  wave_away *a = (wave_away *)w;
  if (wave_call_end(&a->call)) return wave_away_ends(a, CALLED_OFF);
  pthread_mutex_lock(&wave_helpers_lock);
  a->off = true;
  bool runs = a->there;
  if (runs) atomic_store(&a->there->off, wave_moment());
  pthread_mutex_unlock(&wave_helpers_lock);
  if (runs) wave_watch_call(0);
}

static step wave_go_away(task *t, wave_away *w, void (*run)(wave_away *), int64_t most, int64_t within, wave_deep depth, wave_at at) {
  if (!wave_begins(t, &w->call.w, IN_WORK, at)) return GONE;
  w->run = run, w->most = most, w->within = within, w->depth = depth, w->there = NULL, w->off = w->cut = w->no_place = false;
  // Simulated time stands still meanwhile. And work that may take no longer than the first try has only that.
  if (t->x->clock == VIRTUAL || within <= FIRST_TRY) {
#ifdef WAVE_STAYS
    if (t->stay) wave_turn_ends(t);
#endif
    wave_run_here(w);
    wave_goes_on(t);
    return wave_at_once(&w->call.w, HAPPENED);
  }
  if (wave_try_here(w)) return wave_at_once(&w->call.w, HAPPENED);
#ifdef WAVE_STAYS
  if (t->stay) wave_turn_ends(t);
#endif
  t->x->io.out++;
  wave_timer_set(t->x, &w->call.w.timer, PLACE, wave_later(t->x, within));
  wave_call_begin(t->x, &wave_workers, &w->call, wave_run_there, w, wave_away_over, at);
  return wave_pause(&w->call.w);
}
