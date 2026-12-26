// Work of an isolate that waits, copied behind isolate.h into programs that have any.
//
// Such work stays in its task, and its isolate stays open between two turns. Its side of the thread, which is its heap and
// the line that it prints, is there only while it goes on: `Emit::pause` puts every operation of the runtime on the side of
// the thread. So whatever the runtime makes for all tasks lies where a trap in here leaves it, and no trap comes in the
// middle of an operation. What an operation made for this work is copied in once it is over.

typedef struct wave_stay {
  wave_work work;
  struct wave_stay *outer;  // of the same task
  task *who;
  wave_box *box;            // the frame of the work
  scope *scope;             // and where that stands
  int64_t within;           // for so long it may go on without waiting
  bool ended;               // in a trap
  int64_t left;             // while it asks what is outside: how much of its time there was
  uint64_t waits;           // and how often the task had waited
  void *answer;             // of the caller, until there is a copy
  void (*answered)(void *); // drops and frees it
#ifdef WAVE_AWAY
  jmp_buf *here;            // the way back on the thread of the task, while a helper has its side
#endif
  struct { wave_thing *data; int64_t len, cap; } things; // on the ordinary heap
} wave_stay;

/// Exchanges the two sides. The other one lies in the outermost of the isolates.
static INLINE inline void wave_side_swap(wave_side *other) {
  wave_side now = wave_side_here();
  wave_side_is(other);
  *other = now;
}
static void wave_step_out(task *t) { if (t->side) wave_side_swap(t->side); }
static void wave_step_in(task *t) {
  if (!t->side) return;
  wave_side_swap(t->side);
  // What a helper did for the work was too much for this one.
  if (UNLIKELY(wave_in->why)) wave_isolate_ends();
}

/// The first deadline of a task, and of whoever runs it.
static int64_t wave_stay_due(const wave_stay *s) {
  int64_t due = INT64_MAX;
  for (; s; s = s->outer) {
    if (s->work.own.due < due) due = s->work.own.due;
    if (!s->outer && s->work.due < due) due = s->work.due;
  }
  return due;
}
/// The task waits, and what it waits for may take as long as it likes.
static void wave_turn_ends(task *t) {
  for (wave_stay *s = t->stay; s; s = s->outer) {
    // A helper that has begun with its work reads this.
    if (s->work.own.due != INT64_MAX) s->work.own.due = INT64_MAX;
  }
  atomic_store_explicit(&wave_mine_watched->due, wave_stay_due(t->stay), memory_order_relaxed);
}
/// It goes on, and its time begins again.
static void wave_turn_begins(task *t) {
  int64_t now = wave_moment();
  for (wave_stay *s = t->stay; s; s = s->outer) s->work.own.due = wave_due(now, s->within);
  int64_t due = wave_stay_due(t->stay);
  atomic_store(&wave_mine_watched->due, due);
  if (UNLIKELY(due < atomic_load(&wave_watch.next))) wave_watch_call(due - now);
}

static void wave_thing_ends(task *t, const wave_thing *g) {
  (void)t;
  switch (g->kind) {
#ifdef WAVE_NET
    case A_SOCKET: wave_socket_close(t, g->socket); return;
#endif
    case A_FILE: { wave_source file = g->file; file_close(&file); return; }
    case AN_APPENDED: append_close(g->appended); return;
#ifdef WAVE_PROC
    case A_CHILD: wave_child_end(t, g->child); return;
#endif
    case A_TEXT: { string text = g->text; string_drop(&text); return; }
    case SOME_NAMES:
      for (int64_t i = 0; i < g->names.len; i++) string_drop(&g->names.data[i].name);
      if (g->names.cap) wave_free(ROOM(g->names));
  }
}
/// Whether both are the same. A file is kept as it was after the last operation. Its number alone does not name it, since another
/// may have got the one of a file that was closed at its end.
static bool wave_thing_is(const wave_thing *a, const wave_thing *b) {
  if (a->kind != b->kind) return false;
  switch (a->kind) {
#ifdef WAVE_NET
    case A_SOCKET: return a->socket == b->socket;
#endif
    case A_FILE: return a->file.more == b->file.more && a->file.fd == b->file.fd && a->file.next.data == b->file.next.data;
    case AN_APPENDED: return a->appended == b->appended;
#ifdef WAVE_PROC
    case A_CHILD: return a->child == b->child;
#endif
    case A_TEXT: case SOME_NAMES: return false;
  }
}
/// The innermost isolate is to end `g` if nobody does so before.
static void wave_thing_in(task *t, wave_thing g) {
  wave_stay *s = t->stay;
  if (!s) return;
  bool full = s->things.len == s->things.cap;
  if (full) wave_step_out(t), wave_grow((wave_list *)&s->things, sizeof g);
  s->things.data[s->things.len++] = g;
  if (full) wave_step_in(t);
}
/// Where `g` stands in the list, or null.
static wave_thing *wave_thing_at(wave_stay *s, wave_thing g) {
  for (int64_t i = s ? s->things.len : 0; i--;) if (wave_thing_is(&s->things.data[i], &g)) return &s->things.data[i];
  return NULL;
}
/// Somebody else ends `g`, or has done so.
static void wave_thing_gone(wave_stay *s, wave_thing g) {
  wave_thing *at = wave_thing_at(s, g);
  if (at) *at = s->things.data[--s->things.len];
}
/// A file that was `was` was read.
static void wave_file_read(task *t, wave_source was, const wave_source *is) {
  wave_thing *at = wave_thing_at(t->stay, (wave_thing){A_FILE, .file = was});
  if (at) at->file = *is;
}
/// What came last is not needed any more.
static void wave_thing_done(task *t) {
  wave_step_out(t);
  wave_thing_ends(t, &t->stay->things.data[--t->stay->things.len]);
  wave_step_in(t);
}
/// What an operation made, as something that the work has. It pays for that here, and may find that it is too much.
static string wave_taken_in(task *t, string text) {
  if (!t->stay || !text.cap) return text;
  wave_thing_in(t, (wave_thing){A_TEXT, .text = text});
  string own = string_copy(str_of(text));
  wave_thing_done(t);
  return own;
}
static wave_names wave_names_taken_in(task *t, wave_names names) {
  if (!t->stay || !names.cap) return names;
  wave_thing_in(t, (wave_thing){SOME_NAMES, .names = names});
  wave_names own = {(void *)wave_nowhere, 0, 0};
  for (int64_t i = 0; i < names.len; i++) wave_names_push(&own, (wave_name){string_copy(str_of(names.data[i].name)), names.data[i].kind});
  wave_thing_done(t);
  return own;
}
/// How much of `most` bytes an operation may bring. What is more than the isolate has left need not be in memory twice to be
/// too much. A slab more, since a small text may still find room in the last one.
static int64_t wave_most_of(const task *t, int64_t most) {
  for (const wave_stay *s = t->stay; s; s = s->outer) most = WAVE_LEAST(most, (int64_t)(s->work.own.most - s->work.own.used) + (1 << 16));
  return most;
}

/// An operation that was to bring `wanted` bytes found that there is more than `most`.
static void wave_most_was(int64_t most, int64_t wanted) { if (most < wanted) wave_charge((size_t)most + 1); }

/// `takes` is what the work takes along, `count` of them.
static void wave_stay_in(task *t, wave_stay *s, jmp_buf *back, int64_t most, int64_t within, const wave_thing *takes, int count) {
  *s = (wave_stay){.outer = t->stay, .who = t, .box = t->box, .scope = t->scope, .within = within};
  wave_isolate_in(&s->work, most, within);
  s->work.own.back = back, s->work.own.stay = s;
  t->stay = s;
  if (!s->outer) t->side = &s->work.before;
  for (int i = 0; i < count; i++) wave_thing_gone(s->outer, takes[i]), wave_thing_in(t, takes[i]);
}
/// Outside. Frees an answer that was copied, or whose copy ended in a trap.
static void wave_answer_ends(wave_stay *s) {
  if (s->answer) s->answered(s->answer), s->answer = NULL;
}
/// From here on memory is that of the caller, as in `wave_isolate_out`.
static void wave_stay_out(wave_stay *s) {
  task *t = s->who;
  t->stay = s->outer;
  if (s->outer) s->work.due = wave_stay_due(s->outer); else t->side = NULL;
  wave_isolate_out(&s->work);
  wave_answer_ends(s);
}
/// The work asks a function outside: until `wave_answers` the task goes on there, as if the call of `isolate.run` had not
/// begun. A trap meanwhile is one of the caller, and throws this isolate away with all that is `under` whatever ends.
static wave_stay *wave_asks(task *t) {
  wave_stay *s = t->stay;
  s->left = s->work.own.due - wave_moment(), s->waits = t->waits;
  wave_side_swap(&s->work.before);
  t->stay = s->outer;
  if (s->outer) wave_opened = &s->work.own; else t->side = NULL;
  atomic_store_explicit(&wave_mine_watched->due, s->outer ? wave_stay_due(s->outer) : s->work.due, memory_order_relaxed);
  return s;
}
/// The work goes on. Its time stood still, and begins again if the task has waited.
static void wave_answers(wave_stay *s) {
  task *t = s->who;
  wave_opened = s->work.own.under;
  wave_side_swap(&s->work.before);
  t->stay = s;
  if (!s->outer) t->side = &s->work.before;
  int64_t left = t->waits == s->waits ? s->left : s->within;
  s->work.own.due = wave_due(wave_moment(), left);
  int64_t due = wave_stay_due(s);
  atomic_store(&wave_mine_watched->due, due);
  if (UNLIKELY(due < atomic_load(&wave_watch.next))) wave_watch_call(left);
}
/// `wave_answer_ends` from inside.
static void wave_answer_taken(wave_stay *s) {
  wave_side_swap(&s->work.before);
  wave_answer_ends(s);
  wave_side_swap(&s->work.before);
}
/// Its isolate is over, and what it left goes the same way whether or not it ended in a trap.
static void wave_stay_empty(wave_stay *s) {
  if (!s->things.cap) return;
  wave_step_out(s->who);
  while (s->things.len) wave_thing_ends(s->who, &s->things.data[--s->things.len]);
  wave_free(ROOM(s->things));
  s->things.cap = 0;
  if (s->who->side) wave_side_swap(s->who->side);
}
/// After a trap. The task is back in the scopes around the work. False on another thread, which has no
/// business there: what it did is over, and the task does this itself once it goes on.
static bool wave_stay_ends(wave_stay *s) {
#ifdef WAVE_AWAY
  if (s->here) return true;
  wave_tries_first = false;
  atomic_store_explicit(&wave_mine_watched->off, INT64_MAX, memory_order_relaxed);
#endif
  task *t = s->who;
  while (t->scope != s->scope) {
    if (t->scope->kind == NURSERY) wave_timer_unset(t->x, &((nursery *)t->scope)->timer);
    wave_leave(t->scope);
  }
  t->stay = s, t->gone = false, s->ended = true;
  return false;
}
/// A trap has come back to the scheduler: the frame around the work goes on.
static task *wave_landed(wave_tasks *x) {
  task *t = x->runs;
  return t->box = t->stay->box->up, t;
}
