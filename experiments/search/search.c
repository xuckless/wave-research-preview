// examples/search.wave again, in C: the same rounds, the same sizes and the same output, with threads that wait in the
// system for their own files, and room for what is read that each thread keeps. `search THREADS TEXT PATH`; no options.
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum { KEPT = 1 << 19, PIECE = 1 << 23, PART = 1 << 18, AT_ONCE = 2048 };
enum kind { FOLDER, PLAIN, LARGE, INSIDE, DONE };
typedef struct { char *data; size_t len, cap; } text;
typedef struct entry { enum kind kind; char *path; struct entry *in; size_t count; text out; long hits; int wrong; } entry;
typedef struct { const char *from, *to; long first, hits; text out; } part;

static const char *what;
static size_t what_len;
static long found, missed;

static void *must(void *p) { if (!p) abort(); return p; }
static void add(text *t, const void *more, size_t n) {
  if (t->len + n > t->cap) t->data = must(realloc(t->data, t->cap = (t->len + n) * 2));
  memcpy(t->data + t->len, more, n);
  t->len += n;
}

// ---- One loop at a time, on every thread

static struct { pthread_mutex_t lock; pthread_cond_t work, over; void (*run)(size_t); size_t count; _Atomic size_t next; int threads, busy; long round; } pool = {.lock = PTHREAD_MUTEX_INITIALIZER, .work = PTHREAD_COND_INITIALIZER, .over = PTHREAD_COND_INITIALIZER};

static void take(void) { for (size_t i; (i = atomic_fetch_add(&pool.next, 1)) < pool.count;) pool.run(i); }
static void *helper(void *_) {
  (void)_;
  for (long round = 1;; round++) {
    pthread_mutex_lock(&pool.lock);
    while (pool.round < round) pthread_cond_wait(&pool.work, &pool.lock);
    pthread_mutex_unlock(&pool.lock);
    take();
    pthread_mutex_lock(&pool.lock);
    if (!--pool.busy) pthread_cond_signal(&pool.over);
    pthread_mutex_unlock(&pool.lock);
  }
}
static void each(size_t count, void (*run)(size_t)) {
  pthread_mutex_lock(&pool.lock);
  pool.run = run, pool.count = count, pool.next = 0, pool.busy = pool.threads - 1, pool.round++;
  pthread_cond_broadcast(&pool.work);
  pthread_mutex_unlock(&pool.lock);
  take();
  pthread_mutex_lock(&pool.lock);
  while (pool.busy) pthread_cond_wait(&pool.over, &pool.lock);
  pthread_mutex_unlock(&pool.lock);
}

// ---- Searching bytes

static long lines(const char *from, const char *to) {
  long n = 0;
  for (; from < to; from++) n += *from == '\n';
  return n;
}
/// As the library of Wave looks for a text. `memmem` of macOS took longer.
static const char *find(const char *at, const char *to) {
  for (const char *last = to - what_len; at <= last && (at = memchr(at, what[0], (size_t)(last - at) + 1)); at++) if (!memcmp(at, what, what_len)) return at;
  return NULL;
}
/// `:number:`. `snprintf` took half of the time where every line is shown.
static void add_number(text *out, long n) {
  char digits[24], *at = digits + sizeof digits;
  *--at = ':';
  do *--at = (char)('0' + n % 10); while (n /= 10);
  *--at = ':';
  add(out, at, (size_t)(digits + sizeof digits - at));
}
static long search(const char *path, const char *from, const char *to, long line, text *out) {
  long hits = 0;
  for (const char *at = from, *counted = from; at < to;) {
    const char *hit = find(at, to);
    if (!hit) break;
    const char *start = hit, *end = memchr(hit, '\n', (size_t)(to - hit));
    if (!end) end = to;
    while (start > at && start[-1] != '\n') start--;
    line += lines(counted, start), counted = start, hits++;
    add(out, path, strlen(path));
    add_number(out, line);
    add(out, start, (size_t)(end - start));
    add(out, "\n", 1);
    at = end + 1;
  }
  return hits;
}
static bool is_binary(const char *data, size_t n) { return memchr(data, 0, n < 1 << 16 ? n : 1 << 16); }
/// Reads until `most` bytes are there or the file has ended.
static ssize_t read_some(int fd, char *into, size_t most) {
  size_t have = 0;
  for (ssize_t n; have < most; have += (size_t)n) {
    n = read(fd, into + have, most - have);
    if (n < 0) return -1;
    if (!n) break;
  }
  return (ssize_t)have;
}

// ---- Files

static int by_name(const void *a, const void *b) { return strcmp(((const entry *)a)->path, ((const entry *)b)->path); }
static void look_into(entry *e) {
  static _Thread_local char *room;
  if (!room) room = must(malloc(KEPT));
  e->kind = DONE;
  int fd = open(e->path, O_RDONLY | O_CLOEXEC);
  ssize_t n = fd < 0 ? -1 : read_some(fd, room, KEPT);
  if (n < 0) e->wrong = errno;
  else if (n == KEPT) e->kind = LARGE;
  else if (!is_binary(room, (size_t)n)) e->hits = search(e->path, room, room + n, 1, &e->out);
  if (fd >= 0) close(fd);
}
static void list(entry *e) {
  DIR *dir = opendir(e->path);
  if (!dir) {
    if (errno == ENOTDIR) return look_into(e);
    e->kind = DONE, e->wrong = errno;
    return;
  }
  size_t cap = 0, before = strlen(e->path);
  for (struct dirent *one; (one = readdir(dir));) {
    if (one->d_name[0] == '.' || (one->d_type != DT_DIR && one->d_type != DT_REG)) continue;
    if (e->count == cap) e->in = must(realloc(e->in, (cap = cap * 2 + 8) * sizeof *e->in));
    size_t len = strlen(one->d_name);
    char *path = must(malloc(before + len + 2));
    memcpy(path, e->path, before), path[before] = '/', memcpy(path + before + 1, one->d_name, len + 1);
    e->in[e->count++] = (entry){.kind = one->d_type == DT_DIR ? FOLDER : PLAIN, .path = path};
  }
  closedir(dir);
  if (e->count) qsort(e->in, e->count, sizeof *e->in, by_name);
  e->kind = INSIDE;
}

static struct { const char *path; part *all; size_t count, cap; } cut;
static void count_part(size_t i) { cut.all[i].first = lines(cut.all[i].from, cut.all[i].to); }
static void search_part(size_t i) { cut.all[i].hits = search(cut.path, cut.all[i].from, cut.all[i].to, cut.all[i].first, &cut.all[i].out); }

static void show(const text *t) {
  for (size_t at = 0; at < t->len;) {
    ssize_t n = write(1, t->data + at, t->len - at);
    if (n < 0) exit(1);
    at += (size_t)n;
  }
}
static void search_large(entry *e) {
  static char *room;
  static size_t cap;
  if (!room) room = must(malloc(cap = PIECE));
  int fd = open(e->path, O_RDONLY | O_CLOEXEC);
  size_t have = 0;
  long line = 1;
  for (bool first = true, more = fd >= 0; more; first = false) {
    // One line may be longer than all the room there is.
    if (have == cap) room = must(realloc(room, cap *= 2));
    ssize_t n = read_some(fd, room + have, cap - have);
    if (n < 0 || (first && is_binary(room, (size_t)n))) break;
    more = (size_t)n == cap - have;
    have += (size_t)n;
    size_t whole = have;
    while (more && whole && room[whole - 1] != '\n') whole--;
    cut.path = e->path, cut.count = 0;
    for (const char *at = room, *end = room + whole; at < end;) {
      const char *to = end - at > PART ? memchr(at + PART, '\n', (size_t)(end - at - PART)) : NULL;
      to = to ? to + 1 : end;
      if (cut.count == cut.cap) cut.all = must(realloc(cut.all, (cut.cap = cut.cap * 2 + 8) * sizeof *cut.all));
      cut.all[cut.count++] = (part){.from = at, .to = to};
      at = to;
    }
    each(cut.count, count_part);
    for (size_t i = 0; i < cut.count; i++) { long n = cut.all[i].first; cut.all[i].first = line; line += n; }
    each(cut.count, search_part);
    for (size_t i = 0; i < cut.count; i++) found += cut.all[i].hits, show(&cut.all[i].out), free(cut.all[i].out.data);
    memmove(room, room + whole, have -= whole);
  }
  if (fd < 0) e->wrong = errno;
  else close(fd);
}

static entry *todo;
static size_t count, cap, from;
static void put(entry e) {
  if (count == cap) todo = must(realloc(todo, (cap = cap * 2 + 64) * sizeof *todo));
  todo[count++] = e;
}
static void advance(size_t i) {
  entry *e = &todo[from + i];
  if (e->kind == FOLDER) list(e);
  else if (e->kind == PLAIN) look_into(e);
}

int main(int n, char **args) {
  if (n != 4 || !*args[2]) return 2;
  pool.threads = atoi(args[1]), what = args[2], what_len = strlen(what);
  for (int i = 1; i < pool.threads; i++) { pthread_t t; if (pthread_create(&t, NULL, helper, NULL)) return 2; }
  put((entry){.kind = FOLDER, .path = must(strdup(args[3]))});
  while (count) {
    from = count > AT_ONCE ? count - AT_ONCE : 0;
    each(count - from, advance);
    size_t n = count - from;
    entry *step = must(malloc(n * sizeof *step));
    memcpy(step, todo + from, n * sizeof *step), count = from;
    for (size_t i = 0; i < n; i++) {
      if (step[i].kind != INSIDE) { put(step[i]); continue; }
      for (size_t k = step[i].count; k--;) put(step[i].in[k]);
      free(step[i].in), free(step[i].path);
    }
    free(step);
    for (; count && (todo[count - 1].kind == DONE || todo[count - 1].kind == LARGE); count--) {
      entry *e = &todo[count - 1];
      if (e->kind == LARGE) search_large(e);
      if (e->wrong) missed++, fprintf(stderr, "search: %s: %s\n", e->path, strerror(e->wrong));
      found += e->hits, show(&e->out), free(e->out.data), free(e->path);
    }
  }
  return missed ? 2 : !found;
}
