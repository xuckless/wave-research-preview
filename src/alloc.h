// The memory of compiled Wave. runtime.h includes it, and the compiler copies it to that place.
//
// Whoever frees a block says how large it was made, so nothing stands in front of it. A small one has the size of one of a
// few classes, and lies in a slab full of blocks of that class. A thread has a shelf of free blocks for each class. An
// empty shelf is filled with a handful from the slabs, and a full one gives a handful back. So it does not matter which
// thread frees a block, and only a handful of blocks for each class is ever kept from the others. What is not SMALL comes
// from the system's heap, on Linux at the start of a cache line.
//
// An isolate has shelves of its own, which it fills from slabs that nobody else uses, and a list of what is not SMALL. So all
// of it goes at once, whatever is still in use.
//
// A program made to be checked has every block from `malloc`, where the sanitizers see it, and checks each size.

#if defined(WAVE_CHECKED) && __has_feature(address_sanitizer)
#include <sanitizer/asan_interface.h>
#define WAVE_HIDE(p, n) __asan_poison_memory_region(p, n)
#define WAVE_REVEAL(p, n) __asan_unpoison_memory_region(p, n)
#else
#define WAVE_HIDE(p, n) ((void)0)
#define WAVE_REVEAL(p, n) ((void)0)
#endif

/// Blocks that are out, in a program made to be checked.
static _Atomic int64_t wave_live;

/// What is larger comes from `malloc`.
enum { SMALL = 1024, CLASSES = 24 };

/// 8, 16, 24 and so on up to 64, then four sizes up to each power of two. The size of a type is a multiple of its
/// alignment, and a class that holds a multiple of 16 is one too, so every block lies as its type wants.
static inline int wave_class(size_t bytes) {
  if (bytes <= 64) return (int)((bytes - 1) / 8);
  int top = 63 - __builtin_clzll(bytes - 1);
  return (int)((bytes - 1) >> (top - 2)) + 4 * (top - 5);
}
static inline uint32_t wave_class_size(int c) { return c < 8 ? (uint32_t)(c + 1) * 8 : (uint32_t)(c % 4 + 5) << (c / 4 + 2); }
/// How much whoever asks for so many bytes may have for the same price.
static inline size_t wave_rounded(size_t bytes) { return bytes > SMALL ? bytes : wave_class_size(wave_class(bytes)); }

#ifdef WAVE_ISOLATES
// ---- isolates

/// On a list of an isolate, which is a ring.
typedef struct wave_held { struct wave_held *prev, *next; } wave_held;
struct wave_isolate {
  wave_isolate *outer;
  wave_isolate *under;       // opened before it: the same, or one whose work asks what is outside of it, see `wave_asks`
  size_t most, used;         // bytes, with those of the isolates inside
  wave_held held;
  struct wave_slab *slabs;   // the one in front has room
  char *foreign;             // what C gave, and nobody else would free
  int64_t due;               // the moment when it has to end
  uint32_t why;              // it ended, as the variant of `isolate.ended`
  jmp_buf *back;
#ifdef WAVE_STAYS
  struct wave_stay *stay;    // if its work waits, see stay.h
  uint8_t *first;            // the end of the piece that its heap begins with, of which so much is `left`
  uint32_t left;
#endif
};
enum { TOO_MUCH = 1, TOO_LATE, NO_PLACE };
/// The innermost one whose memory is there. While its result is copied, nobody works in it any more.
static WAVE_OWN wave_isolate *wave_opened;

static void wave_held_in(wave_held *h) {
  wave_held *first = &wave_in->held;
  h->prev = first, h->next = first->next;
  h->next->prev = h, first->next = h;
}
static void wave_held_out(wave_held *h) { h->prev->next = h->next, h->next->prev = h->prev; }

COLD static void wave_isolate_full(wave_isolate *i) {
  // What is inside of it ends too.
  wave_in = i;
  i->why = TOO_MUCH;
  wave_trap(0, "out of memory: the isolate has no more than it was given");
}
COLD static void wave_no_memory(void) {
  if (wave_in) wave_isolate_full(wave_in);
  wave_trap(0, "out of memory");
}
/// Each isolate pays for those inside of it.
static void wave_charge(size_t bytes) {
  for (wave_isolate *i = wave_in; i; i = i->outer) if (UNLIKELY(bytes > i->most - i->used)) wave_isolate_full(i);
  for (wave_isolate *i = wave_in; i; i = i->outer) i->used += bytes;
}
static void wave_repay(wave_isolate *i, size_t bytes) { for (; i; i = i->outer) i->used -= bytes; }
#endif

#ifdef WAVE_CHECKED
/// In front of each block.
#ifdef WAVE_ISOLATES
typedef struct { wave_held list; wave_isolate *of; _Alignas(16) size_t bytes; } wave_made;
#else
typedef struct { _Alignas(16) size_t bytes; } wave_made;
#endif
#ifdef WAVE_ISOLATES
/// With WAVE_CUT in the environment each isolate traps where it takes or gives back a block, the next one always later. So a
/// program that starts its work until that comes to an end is cut off everywhere.
static struct { int64_t last, left; } wave_cuts;
static void wave_cut_next(void) { if (getenv("WAVE_CUT")) wave_cuts.last += 1 + wave_cuts.last / 16, wave_cuts.left = wave_cuts.last; }
static void wave_cut_here(void) { if (wave_in && wave_cuts.left && !--wave_cuts.left) wave_trap(0, "cut off"); }
#endif
/// Other blocks of an isolate change the list in front of it.
#define WAVE_FRONT(m) ((uint8_t *)((m) + 1) - 16)

static void *wave_get(size_t bytes) {
#ifdef WAVE_ISOLATES
  wave_cut_here();
  wave_charge(bytes);
#endif
  wave_made *m = bytes > SIZE_MAX - sizeof *m ? NULL : malloc(sizeof *m + bytes);
  if (!m) return NULL;
  wave_live++;
  m->bytes = bytes;
#ifdef WAVE_ISOLATES
  if ((m->of = wave_in)) wave_held_in(&m->list);
#endif
  WAVE_HIDE(WAVE_FRONT(m), 16);
  return m + 1;
}
static void wave_put_back(void *p, size_t bytes) {
#ifdef WAVE_ISOLATES
  wave_cut_here();
#endif
  wave_made *m = (wave_made *)p - 1;
  WAVE_REVEAL(WAVE_FRONT(m), 16);
#ifdef WAVE_ISOLATES
  if (m->of != wave_in) wave_in = NULL, wave_trap(0, "a mistake in `wave`: a block is freed on the wrong side of an isolate");
  if (wave_in) wave_held_out(&m->list), wave_repay(wave_in, bytes);
#endif
  if (m->bytes != bytes) wave_trap(0, "a mistake in `wave`: a block of %zu bytes is freed as one of %zu", m->bytes, bytes);
  wave_live--;
  free(m);
}
/// It always moves, so that whoever still has the old place is found out.
static void *wave_get_more(void *p, size_t old, size_t bytes) {
  void *to = wave_get(bytes);
  if (!to) return NULL;
  memcpy(to, p, old < bytes ? old : bytes);
  wave_put_back(p, old);
  return to;
}
/// For a block that needs fewer bytes from now on, and is freed as one of so many.
static void *wave_get_less(void *p, size_t old, size_t bytes) {
#ifdef WAVE_ISOLATES
  if (wave_in) return wave_get_more(p, old, bytes);
#endif
  if (bytes <= SMALL) return wave_get_more(p, old, bytes);
  wave_made *m = (wave_made *)p - 1;
  WAVE_REVEAL(WAVE_FRONT(m), 16);
  m->bytes = bytes;
  WAVE_HIDE(WAVE_FRONT(m), 16);
  return p;
}
#ifdef WAVE_ISOLATES
static void wave_held_free(wave_held *h) { wave_live--, free(h); }
static bool wave_let_out(void *p, int64_t count, size_t size) {
  size_t bytes = (size_t)count * size;
  if (bytes <= SMALL) return false;
  wave_charge(bytes);
  wave_made *m = (wave_made *)p - 1;
  wave_held_out(&m->list);
  if ((m->of = wave_in)) wave_held_in(&m->list);
  return true;
}
static void wave_slabs_free(struct wave_slab *s) { (void)s; }
#endif
#else

// ---- slabs, which all threads share

/// A slab begins at a multiple of its size, so each block leads to it. The system is asked for a region of them.
enum { SLAB = 1 << 16, REGION = 16 * SLAB };
typedef struct wave_block { struct wave_block *next; } wave_block;
typedef struct wave_slab {
  _Alignas(64) struct wave_slab *prev;
  struct wave_slab *next;    // among those of its class with a free block, or among the empty ones
  wave_block *free;
  uint32_t used;             // blocks that are out, also those on a shelf
  uint32_t untouched;        // bytes at its end that never were a block
} wave_slab;

/// As many empty slabs are kept as are in use, but at least SPARE. The others go back to the system.
enum { SPARE = 64 };
static struct {
  pthread_mutex_t lock;      // around all of it
  wave_slab *open[CLASSES], *empty;
  int64_t used, spare;
} wave_slabs = {.lock = PTHREAD_MUTEX_INITIALIZER};

static void wave_slab_in(wave_slab **list, wave_slab *s) {
  s->prev = NULL, s->next = *list;
  if (*list) (*list)->prev = s;
  *list = s;
}
static void wave_slab_out(wave_slab **list, wave_slab *s) {
  if (s->prev) s->prev->next = s->next; else *list = s->next;
  if (s->next) s->next->prev = s->prev;
}
static inline bool wave_slab_full(const wave_slab *s, uint32_t size) { return !s->free && s->untouched < size; }

/// False when the system has no memory left.
static bool wave_slab_region(void) {
  uint8_t *got = mmap(NULL, REGION + SLAB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (got == MAP_FAILED) return false;
  size_t before = -(uintptr_t)got % SLAB;
  if (before) munmap(got, before);
  munmap(got + before + REGION, SLAB - before);
  for (size_t at = REGION; at; wave_slabs.spare++) wave_slab_in(&wave_slabs.empty, (wave_slab *)(got + before + (at -= SLAB)));
  return true;
}
/// An empty slab, or null.
static wave_slab *wave_slab_begin(void) {
  if (!wave_slabs.empty && !wave_slab_region()) return NULL;
  wave_slab *s = wave_slabs.empty;
  wave_slab_out(&wave_slabs.empty, s);
  wave_slabs.spare--, wave_slabs.used++;
  *s = (wave_slab){.untouched = SLAB - sizeof *s};
  return s;
}
/// The same for a class.
static wave_slab *wave_slab_open(int c) {
  wave_slab *s = wave_slab_begin();
  if (s) wave_slab_in(&wave_slabs.open[c], s);
  return s;
}
static void wave_slab_end(wave_slab *s) {
  wave_slab_in(&wave_slabs.empty, s);
  wave_slabs.spare++, wave_slabs.used--;
  while (wave_slabs.spare > SPARE && wave_slabs.spare > wave_slabs.used) {
    s = wave_slabs.empty;
    wave_slab_out(&wave_slabs.empty, s);
    wave_slabs.spare--;
    munmap(s, SLAB);
  }
}
static void wave_slab_close(wave_slab *s, int c) {
  wave_slab_out(&wave_slabs.open[c], s);
  wave_slab_end(s);
}

// ---- shelves, of which each thread has its own

/// `room` is for so many more. Without any and without a free block, the thread has no shelves yet. A shelf has room for
/// two handfuls.
typedef struct { wave_block *free; uint32_t room, handful; } wave_shelf;
typedef struct { wave_shelf of[CLASSES]; } wave_shelves;

static wave_shelves wave_no_shelves;
static _Thread_local wave_shelves *wave_mine = &wave_no_shelves;
static pthread_key_t wave_shelves_key;
static wave_first wave_shelves_once = WAVE_FIRST;

/// Bytes in the first handful of a class, and in the largest. A thread that comes back takes twice as many: with 4 KB at a
/// time, ten threads that grow trees wait for the lock most of the time, and take four times as long as one.
enum { FEW = 1 << 12, MANY = 1 << 17 };
static void wave_shelf_grow(wave_shelf *mine, int c) {
  if (mine->handful * wave_class_size(c) <= MANY / 2) mine->room += 2 * mine->handful, mine->handful *= 2;
}

static inline void *wave_shelf_take(wave_shelf *mine) {
  wave_block *b = mine->free;
  if (b) mine->free = b->next, mine->room++;
  return b;
}
static inline void wave_shelf_put(wave_shelf *mine, void *p) {
  wave_block *b = p;
  b->next = mine->free, mine->free = b, mine->room--;
}
/// Gives a handful back, or all there is.
static void wave_shelf_clear(wave_shelf *mine, int c, bool all) {
  uint32_t size = wave_class_size(c), most = all ? UINT32_MAX : mine->handful;
  pthread_mutex_lock(&wave_slabs.lock);
  for (; mine->free && most--; mine->room++) {
    wave_block *b = mine->free;
    mine->free = b->next;
    wave_slab *s = (wave_slab *)((uintptr_t)b & -(uintptr_t)SLAB);
    if (wave_slab_full(s, size)) wave_slab_in(&wave_slabs.open[c], s);
    b->next = s->free, s->free = b;
    if (!--s->used) wave_slab_close(s, c);
  }
  pthread_mutex_unlock(&wave_slabs.lock);
}
/// The thread has ended. Another destructor may need memory after this one, and then this one runs again.
static void wave_shelves_end(void *all) {
  wave_mine = &wave_no_shelves;
  for (int c = 0; c < CLASSES; c++) wave_shelf_clear(&((wave_shelves *)all)->of[c], c, true);
  free(all);
}
#ifdef WAVE_LIBRARY
static wave_fork wave_slabs_fork;
static void wave_slabs_hold(void) {
  if (wave_fork_begins(&wave_slabs_fork)) pthread_mutex_lock(&wave_slabs.lock);
  wave_fork_holds(&wave_slabs_fork);
}
static void wave_slabs_let_go(void) { if (wave_fork_ends(&wave_slabs_fork)) pthread_mutex_unlock(&wave_slabs.lock); }
#endif
static void wave_shelves_first(void) {
  wave_must("to keep something for each thread", pthread_key_create(&wave_shelves_key, wave_shelves_end));
#ifdef WAVE_LIBRARY
  wave_must("to tell of a `fork`", pthread_atfork(wave_slabs_hold, wave_slabs_let_go, wave_slabs_let_go));
#endif
}
static void wave_shelves_begin(void) {
  wave_once(&wave_shelves_once, wave_shelves_first);
  // When a thread ends, macOS may take `wave_mine` before the shelves.
  wave_mine = pthread_getspecific(wave_shelves_key);
  if (wave_mine) return;
  wave_mine = malloc(sizeof *wave_mine);
  if (!wave_mine || pthread_setspecific(wave_shelves_key, wave_mine)) wave_trap(0, "out of memory");
  for (int c = 0; c < CLASSES; c++) wave_mine->of[c] = (wave_shelf){.room = 2 * (FEW / wave_class_size(c)), .handful = FEW / wave_class_size(c)};
}

#ifdef WAVE_ISOLATES
// ---- the shelves of an isolate

#ifdef WAVE_STAYS
/// Many that wait hold little, so their heap begins with less than a slab.
enum { FIRST = 1024 };
static void *wave_get_large(size_t bytes);
/// A block out of that, or null if it has no room for one.
static void *wave_first_piece(uint32_t size) {
  wave_isolate *i = wave_in;
  if (!i->first) {
    uint8_t *p = wave_get_large(FIRST);
    if (!p) return NULL;
    i->first = p + FIRST, i->left = FIRST;
  }
  uint32_t left = size % 16 ? i->left : i->left / 16 * 16;
  if (left < size) return NULL;
  i->left = left - size;
  return i->first - left;
}
#endif

/// No shelf there is ever full, since nobody else wants the blocks.
enum { ENDLESS = UINT32_MAX };

/// Takes a block that nobody had. The isolate gives none of them back before it ends.
static void *wave_isolate_fill(int c) {
  uint32_t size = wave_class_size(c);
  wave_slab *s = wave_in->slabs;
#ifdef WAVE_STAYS
  if (!s && wave_in->stay) {
    void *p = wave_first_piece(size);
    if (p) return p;
  }
#endif
  // Its blocks are of all sizes, and what holds a multiple of 16 lies on one.
  uint32_t left = !s ? 0 : size % 16 ? s->untouched : s->untouched / 16 * 16;
  if (left < size) {
    wave_charge(SLAB);
    pthread_mutex_lock(&wave_slabs.lock);
    s = wave_slab_begin();
    pthread_mutex_unlock(&wave_slabs.lock);
    if (!s) return NULL;
    s->next = wave_in->slabs, wave_in->slabs = s;
    left = s->untouched;
  }
  s->untouched = left - size;
  return (uint8_t *)s + SLAB - left;
}
static void wave_slabs_free(wave_slab *s) {
  if (!s) return;
  pthread_mutex_lock(&wave_slabs.lock);
  for (wave_slab *next; s; s = next) next = s->next, wave_slab_end(s);
  pthread_mutex_unlock(&wave_slabs.lock);
}
#endif

/// Takes a block, and a handful for the shelf, unless it is not empty after all.
__attribute__((noinline)) static void *wave_shelf_fill(int c) {
#ifdef WAVE_ISOLATES
  if (wave_in) return wave_isolate_fill(c);
#endif
  if (wave_mine == &wave_no_shelves) wave_shelves_begin();
  wave_shelf *mine = &wave_mine->of[c];
  if (mine->free) return wave_shelf_take(mine);
  wave_shelf_grow(mine, c);
  uint32_t size = wave_class_size(c), want = mine->handful + 1, got = 0;
  wave_block *first = NULL, **end = &first;
  pthread_mutex_lock(&wave_slabs.lock);
  while (got < want) {
    wave_slab *s = wave_slabs.open[c];
    if (!s && !(s = wave_slab_open(c))) break;
    uint32_t before = got;
    for (; got < want && s->free; got++) *end = s->free, end = &s->free->next, s->free = *end;
    for (; got < want && s->untouched >= size; got++, s->untouched -= size) *end = (wave_block *)((uint8_t *)s + SLAB - s->untouched), end = &(*end)->next;
    s->used += got - before;
    if (wave_slab_full(s, size)) wave_slab_out(&wave_slabs.open[c], s);
  }
  pthread_mutex_unlock(&wave_slabs.lock);
  if (!got) return NULL;
  *end = NULL;
  mine->free = first->next;
  mine->room -= got - 1;
  return first;
}
/// Puts a block on a shelf that is full.
__attribute__((noinline)) static void wave_shelf_full(void *p, int c) {
  if (wave_mine == &wave_no_shelves) wave_shelves_begin();
  wave_shelf *mine = &wave_mine->of[c];
#ifdef WAVE_ISOLATES
  if (wave_in) mine->room = ENDLESS;
#endif
  if (!mine->room) wave_shelf_clear(mine, c, false), wave_shelf_grow(mine, c);
  wave_shelf_put(mine, p);
}

// ---- blocks

/// glibc puts a large block 16 bytes behind a multiple of 32, where every other vector of 32 bytes lies in two lines.
/// macOS mostly starts them on a line, and no kernel there was faster for being sure of it.
#ifdef __APPLE__
enum { LINE = 16 };
#else
enum { LINE = 64 };
#endif
static void *wave_get_line(size_t bytes) {
  if (LINE == 16) return malloc(bytes);
  void *p;
  return posix_memalign(&p, LINE, bytes) ? NULL : p;
}
/// macOS keeps the pages of many blocks that `realloc` made longer or shorter, also when all are free: up to 64 of them, and
/// 1 GB after lists of 16 MB. It was seen from 4.5 MB on. A block that is new gives its pages to the next one.
enum { KEPT = 4 << 20 };
static void *wave_line_more(void *p, size_t old, size_t bytes) {
#ifdef __APPLE__
  if (old >= KEPT || bytes >= KEPT) {
    void *to = malloc(bytes);
    if (to) memcpy(to, p, old < bytes ? old : bytes), free(p);
    return to;
  }
#endif
  return realloc(p, bytes);
}
#ifdef WAVE_ISOLATES
/// Behind a large block of an isolate, so that one that leaves is like any other: whoever frees it says how large it is.
typedef struct { wave_held list; void *block; } wave_tail;
enum { TAIL = sizeof(wave_tail) + 8 };
static wave_tail *wave_tail_of(void *p, size_t bytes) { return (wave_tail *)((uint8_t *)p + (bytes + 7) / 8 * 8); }
static void wave_tail_in(void *p, size_t bytes) {
  wave_tail *t = wave_tail_of(p, bytes);
  t->block = p;
  wave_held_in(&t->list);
}
static void *wave_get_large(size_t bytes) {
  if (!wave_in) return wave_get_line(bytes);
  wave_charge(bytes);
  void *p = wave_get_line(bytes + TAIL);
  if (p) wave_tail_in(p, bytes);
  return p;
}
static void wave_held_free(wave_held *h) { free(((wave_tail *)h)->block); }
static void wave_free_large(void *p, size_t bytes) {
  if (wave_in) wave_held_out(&wave_tail_of(p, bytes)->list), wave_repay(wave_in, bytes);
  free(p);
}
static void *wave_more_large(void *p, size_t old, size_t bytes) {
  if (!wave_in) return wave_line_more(p, old, bytes);
  if (bytes > old) wave_charge(bytes - old); else wave_repay(wave_in, old - bytes);
  wave_held_out(&wave_tail_of(p, old)->list);
  void *new = wave_line_more(p, old + TAIL, bytes + TAIL);
  // It is on the list whether or not there is memory.
  if (new) wave_tail_in(new, bytes); else wave_tail_in(p, old);
  return new;
}
/// Gives a block of an isolate that is over to the one around it, or to nobody. False for a small one, whose slab goes.
static bool wave_let_out(void *p, int64_t count, size_t size) {
  size_t bytes = (size_t)count * size;
  if (bytes <= SMALL) return false;
  wave_charge(bytes);
  wave_held_out(&wave_tail_of(p, bytes)->list);
  if (wave_in) wave_tail_in(p, bytes);
  return true;
}
#else
#define wave_get_large(bytes) wave_get_line(bytes)
#define wave_free_large(p, bytes) free(p)
#define wave_more_large(p, old, bytes) wave_line_more(p, old, bytes)
#endif

/// Null when there is no memory left.
static INLINE inline void *wave_get(size_t bytes) {
  if (UNLIKELY(bytes > SMALL)) return wave_get_large(bytes);
  int c = wave_class(bytes);
  wave_shelf *mine = &wave_mine->of[c];
  return UNLIKELY(!mine->free) ? wave_shelf_fill(c) : wave_shelf_take(mine);
}
static INLINE inline void wave_put_back(void *p, size_t bytes) {
  if (UNLIKELY(bytes > SMALL)) return wave_free_large(p, bytes);
  int c = wave_class(bytes);
  wave_shelf *mine = &wave_mine->of[c];
  if (UNLIKELY(!mine->room)) return wave_shelf_full(p, c);
  wave_shelf_put(mine, p);
}
static void *wave_get_more(void *p, size_t old, size_t bytes) {
  if (old <= SMALL && bytes <= SMALL && wave_class(old) == wave_class(bytes)) return p;
  bool large = old > SMALL && bytes > SMALL;
  if (large) {
    p = wave_more_large(p, old, bytes);
    // It may have left the start of a line. From a MiB on another copy costs more than that.
    if (!p || bytes >= 1 << 20 || (uintptr_t)p % LINE == 0) return p;
  }
  void *to = wave_get(bytes);
  if (!to) return large ? p : NULL;
  memcpy(to, p, old < bytes ? old : bytes);
  // What was moved has its new size by now.
  wave_put_back(p, large ? bytes : old);
  return to;
}
/// For a block that needs fewer bytes from now on, and is freed as one of so many. A large one stays where it is and keeps
/// the room behind it. Not in an isolate, which would hold more than it says: there the system gets that room back.
static void *wave_get_less(void *p, size_t old, size_t bytes) {
#ifdef WAVE_ISOLATES
  if (wave_in) return wave_get_more(p, old, bytes);
#endif
  return bytes <= SMALL ? wave_get_more(p, old, bytes) : p;
}
#endif

#ifdef WAVE_ISOLATES
#ifdef WAVE_STAYS
static bool wave_stay_ends(struct wave_stay *s);
static void wave_stay_empty(struct wave_stay *s);
#endif
/// Gives back all that it holds. Nobody works in it any more.
static void wave_isolate_empty(wave_isolate *i) {
#ifdef WAVE_STAYS
  if (i->stay) wave_stay_empty(i->stay);
#endif
  wave_repay(i->outer, i->used);
  wave_slabs_free(i->slabs);
  for (wave_held *h = i->held.next, *next; h != &i->held; h = next) next = h->next, wave_held_free(h);
  free(i->foreign);
}
/// After a trap: from here to the end of its call, and nothing in between is looked at again.
COLD static void wave_isolate_ends(void) {
#ifdef WAVE_STAYS
  bool stops = wave_in->stay && wave_stay_ends(wave_in->stay);
  for (; wave_opened != wave_in && !(stops && wave_opened->stay); wave_opened = wave_opened->under) wave_isolate_empty(wave_opened);
#else
  for (; wave_opened != wave_in; wave_opened = wave_opened->under) wave_isolate_empty(wave_opened);
#endif
  _longjmp(*wave_in->back, 1);
}
#endif
