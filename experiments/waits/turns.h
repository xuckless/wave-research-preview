// What an isolate whose work waits would need, for `session` of examples/http.wave alone. trial.py puts this behind
// isolate.h and calls it from the places that it names.

typedef struct turn_work {
  wave_work w;               // comes first
  struct wave_drops drops;   // between two turns
  string printed;
  scope *scope;              // of whoever waits for it
  bool open, ended;          // ENDED: outside of a turn, so the next one does not begin
} turn_work;
enum { LONGEST = 50000000 };
/// So many bytes for each, so that trial.py can go over the limit where it wants to.
static int64_t turn_most = 16 << 20;
__attribute__((constructor)) static void turn_begins(void) { if (getenv("MOST")) turn_most = atoll(getenv("MOST")); }

/// What the runtime does for the work, without a look at the clock.
static void turn_swap_in(turn_work *w) {
  w->w.own.outer = wave_in, wave_in = wave_opened = &w->w.own;
  w->w.drops = wave_drops, wave_drops = w->drops;
  w->w.printed = wave_printed, wave_printed = w->printed;
#ifndef WAVE_CHECKED
  w->w.before = wave_mine, wave_mine = &w->w.shelves;
#endif
}
static void turn_swap_out(turn_work *w) {
  w->drops = wave_drops, wave_drops = w->w.drops;
  w->printed = wave_printed, wave_printed = w->w.printed;
#ifndef WAVE_CHECKED
  wave_mine = w->w.before;
#endif
  wave_in = wave_opened = w->w.own.outer;
}
static void turn_in(turn_work *w) {
  int64_t due = w->w.own.due = wave_moment() + LONGEST;
  w->w.due = atomic_load_explicit(&wave_mine_watched->due, memory_order_relaxed);
  if (due < w->w.due) {
    atomic_store(&wave_mine_watched->due, due);
    if (UNLIKELY(due < atomic_load(&wave_watch.next))) wave_watch_call(LONGEST);
  }
  turn_swap_in(w);
}
static void turn_out(turn_work *w) {
  atomic_store_explicit(&wave_mine_watched->due, w->w.due, memory_order_relaxed);
  turn_swap_out(w);
}
/// The scopes of the work go with it, and nothing may point to them any more.
static void turn_forget(task *t, turn_work *w) {
  while (t->scope != w->scope) {
    scope *s = t->scope;
    if (s->kind == NURSERY && ((nursery *)s)->timer.place) wave_timer_unset(t->x, &((nursery *)s)->timer);
    wave_leave(s);
  }
  t->gone = false;
  // It may have come out of the first start of an `await isolate.run` in there. Whoever comes next would be thrown away for it.
  wave_tries_first = false;
  atomic_store_explicit(&wave_mine_watched->off, INT64_MAX, memory_order_relaxed);
}
/// What belongs to all is made outside of any isolate.
static void turn_grow_timers(wave_tasks *x) {
  turn_work *w = (turn_work *)wave_in;
  if (!w) { wave_grow((wave_list *)&x->timers, sizeof(wave_timer *)); return; }
  turn_swap_out(w);
  turn_grow_timers(x);
  turn_swap_in(w);
}
/// Room for what has come for the work, or null when that is over its limit.
static uint8_t *turn_room(turn_work *w, string *s, int64_t more) {
  uint8_t *room = NULL;
  turn_swap_in(w);
  if (!_setjmp(w->w.own.back)) room = wave_string_room(s, more); else w->ended = true, *s = string_empty, fputs("over the limit in an answer\n", stderr);
  turn_swap_out(w);
  return room;
}
