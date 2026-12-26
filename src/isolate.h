// How a program goes into an isolate and out again, copied behind the rest of the runtime. The memory of one is in alloc.h.
//
// `Emit::isolated` writes the function that calls this. A trap jumps back into it, so it must not have returned, and whatever
// a thread keeps for itself between two calls must be from outside: `wave_drops` and `wave_printed` are changed for others
// meanwhile. No code of the runtime traps while it holds a lock.
typedef struct {
  wave_isolate own;
  struct wave_drops drops;
  string printed;
#ifndef WAVE_CHECKED
  wave_shelves shelves, *before;
#endif
} wave_work;

static void wave_isolate_in(wave_work *w, int64_t most) {
  wave_isolate *own = &w->own;
  // Memory comes in slabs, so that is how it is counted.
  own->outer = wave_in, own->most = ((size_t)most + 0xFFFF) & ~(size_t)0xFFFF, own->used = 0;
  own->held.prev = own->held.next = &own->held;
  own->slabs = NULL, own->foreign = NULL, own->full = false;
  w->drops = wave_drops, wave_drops = (struct wave_drops){0};
  w->printed = wave_printed, wave_printed = string_empty;
#ifdef WAVE_CHECKED
  wave_cut_next();
#else
  for (int c = 0; c < CLASSES; c++) w->shelves.of[c] = (wave_shelf){.room = ENDLESS};
  w->before = wave_mine, wave_mine = &w->shelves;
#endif
  wave_in = wave_opened = own;
}
/// From here on memory is that of the caller. What the work made can still be read.
static void wave_isolate_out(wave_work *w) {
  wave_in = w->own.outer;
  wave_drops = w->drops;
  wave_printed = w->printed;
#ifndef WAVE_CHECKED
  wave_mine = w->before;
#endif
}
static void wave_isolate_over(wave_work *w) {
  wave_opened = w->own.outer;
  wave_isolate_empty(&w->own);
}
