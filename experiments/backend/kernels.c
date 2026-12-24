// What `kernels.wave` does, written by hand and without checks. Sums and products run in source order, sorting is
// `qsort` or the same merge sort without checks, and words are counted in a table with linear probing.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int64_t i64;
#define NI __attribute__((noinline))
#define N 1000000

static i64 next(i64 seed) { return (seed * 1103515245 + 12345) % 2147483648; }
static i64 *numbers(void) {
  i64 *v = malloc(N * sizeof *v), seed = 42;
  for (i64 i = 0; i < N; i++) v[i] = seed = next(seed);
  return v;
}
static double *fractions(void) {
  i64 *v = numbers();
  double *f = malloc(N * sizeof *f);
  for (i64 i = 0; i < N; i++) f[i] = (double)v[i] / 1024.0;
  free(v);
  return f;
}
NI static i64 sum(const i64 *v, i64 n) { i64 t = 0; for (i64 i = 0; i < n; i++) t += v[i]; return t; }
NI static double dot(const double *a, const double *b, i64 n) { double t = 0; for (i64 i = 0; i < n; i++) t += a[i] * b[i]; return t; }

static int by_value(const void *a, const void *b) { i64 x = *(const i64 *)a, y = *(const i64 *)b; return (x > y) - (x < y); }
NI static void merge_sort(i64 *v, i64 n) {
  i64 *room = malloc((size_t)n * sizeof *v), *from = v, *to = room;
  for (i64 width = 1; width < n; width *= 2) {
    for (i64 start = 0; start < n; start += 2 * width) {
      i64 mid = start + width < n ? start + width : n, end = start + 2 * width < n ? start + 2 * width : n, i = start, j = mid, k = start;
      while (i < mid && j < end) to[k++] = from[j] < from[i] ? from[j++] : from[i++];
      while (i < mid) to[k++] = from[i++];
      while (j < end) to[k++] = from[j++];
    }
    i64 *swap = from; from = to; to = swap;
  }
  if (from != v) memcpy(v, from, (size_t)n * sizeof *v);
  free(room);
}

typedef struct { char *key; i64 len, count; uint64_t hash; } entry;
typedef struct { entry *data; i64 len, cap; } table;
static uint64_t hash_of(const char *s, i64 n) { uint64_t h = 14695981039346656037u; for (i64 i = 0; i < n; i++) h = (h ^ (uint8_t)s[i]) * 1099511628211u; return h ^ h >> 32; }
static entry *find(table *t, const char *s, i64 n, uint64_t h) {
  i64 i = (i64)(h & (uint64_t)(t->cap - 1));
  while (t->data[i].key && (t->data[i].hash != h || t->data[i].len != n || memcmp(t->data[i].key, s, (size_t)n))) i = (i + 1) & (t->cap - 1);
  return &t->data[i];
}
NI static table tally(const char *s) {
  table t = {calloc(16, sizeof(entry)), 0, 16};
  for (;;) {
    while (*s == ' ') s++;
    if (!*s) return t;
    const char *start = s;
    while (*s && *s != ' ') s++;
    i64 n = s - start;
    uint64_t h = hash_of(start, n);
    entry *e = find(&t, start, n, h);
    if (!e->key) {
      *e = (entry){memcpy(malloc((size_t)n), start, (size_t)n), n, 0, h};
      e->count = 1;
      if (++t.len * 2 > t.cap) {
        table bigger = {calloc((size_t)t.cap * 2, sizeof(entry)), t.len, t.cap * 2};
        for (i64 i = 0; i < t.cap; i++) if (t.data[i].key) *find(&bigger, t.data[i].key, t.data[i].len, t.data[i].hash) = t.data[i];
        free(t.data);
        t = bigger;
      }
    } else e->count++;
  }
}

enum { NUM, PLUS, MINUS, STAR, SLASH, OPEN, CLOSE, NEG };
typedef struct { uint8_t kind; i64 n; } token;
typedef struct { uint8_t kind; uint32_t a, b; i64 n; } node;
typedef struct { token *toks; i64 count, pos; node *nodes; i64 len, cap; } parser;
static uint32_t make(parser *p, node n) {
  if (p->len == p->cap) p->nodes = realloc(p->nodes, (size_t)(p->cap = p->cap ? 2 * p->cap : 4) * sizeof n);
  p->nodes[p->len] = n;
  return (uint32_t)p->len++;
}
static uint32_t parse_sum(parser *p);
static uint32_t parse_factor(parser *p) {
  token t = p->toks[p->pos++];
  if (t.kind == NUM) return make(p, (node){.kind = NUM, .n = t.n});
  if (t.kind == MINUS) { uint32_t inner = parse_factor(p); return make(p, (node){.kind = NEG, .a = inner}); }
  if (t.kind != OPEN) abort();
  uint32_t inner = parse_sum(p);
  p->pos++;
  return inner;
}
static uint32_t parse_term(parser *p) {
  uint32_t left = parse_factor(p);
  while (p->pos < p->count && (p->toks[p->pos].kind == STAR || p->toks[p->pos].kind == SLASH)) {
    uint8_t kind = p->toks[p->pos++].kind;
    uint32_t right = parse_factor(p);
    left = make(p, (node){.kind = kind, .a = left, .b = right});
  }
  return left;
}
static uint32_t parse_sum(parser *p) {
  uint32_t left = parse_term(p);
  while (p->pos < p->count && (p->toks[p->pos].kind == PLUS || p->toks[p->pos].kind == MINUS)) {
    uint8_t kind = p->toks[p->pos++].kind;
    uint32_t right = parse_term(p);
    left = make(p, (node){.kind = kind, .a = left, .b = right});
  }
  return left;
}
static i64 eval(const node *all, uint32_t at) {
  node n = all[at];
  switch (n.kind) {
    case NUM: return n.n;
    case NEG: return -eval(all, n.a);
    case PLUS: return eval(all, n.a) + eval(all, n.b);
    case MINUS: return eval(all, n.a) - eval(all, n.b);
    case STAR: return eval(all, n.a) * eval(all, n.b);
    default: { i64 x = eval(all, n.a), y = eval(all, n.b); if (!y) abort(); return x / y; }
  }
}
NI static i64 calculate(const char *s) {
  parser p = {0};
  i64 cap = 0;
  while (*s) {
    if (*s == ' ') { s++; continue; }
    token t = {0};
    if (*s >= '0' && *s <= '9') while (*s >= '0' && *s <= '9') t.n = t.n * 10 + (*s++ - '0');
    else t.kind = (uint8_t)(strchr("+-*/()", *s++) - "+-*/()" + PLUS);
    if (p.count == cap) p.toks = realloc(p.toks, (size_t)(cap = cap ? 2 * cap : 4) * sizeof t);
    p.toks[p.count++] = t;
  }
  uint32_t root = parse_sum(&p);
  i64 v = eval(p.nodes, root);
  free(p.toks), free(p.nodes);
  return v;
}

int main(int count, char **args) {
  if (count < 3) return 2;
  const char *kernel = args[1];
  i64 rounds = atoll(args[2]), whole = 0;
  double part = 0;
  if (!strcmp(kernel, "sum")) {
    i64 *v = numbers();
    for (i64 i = 0; i < rounds; i++) v[i] = i, whole ^= sum(v, N);
  } else if (!strcmp(kernel, "dot")) {
    double *a = fractions(), *b = fractions();
    for (i64 i = 0; i < rounds; i++) a[i] = (double)i, part += dot(a, b, N);
  } else if (!strcmp(kernel, "sort") || !strcmp(kernel, "qsort")) {
    i64 *v = numbers();
    for (i64 i = 0; i < rounds; i++) {
      i64 *w = memcpy(malloc(N * sizeof *w), v, N * sizeof *w);
      if (*kernel == 'q') qsort(w, N, sizeof *w, by_value); else merge_sort(w, N);
      whole ^= w[i];
      free(w);
    }
  } else if (!strcmp(kernel, "words")) {
    char *s = malloc(8 * N), *end = s, key[24];
    i64 seed = 7;
    for (i64 i = 0; i < N; i++) seed = next(seed), end += sprintf(end, "w%lld ", (long long)(seed / 65536 % 5000));
    for (i64 i = 0; i < rounds; i++) {
      table t = tally(s);
      int n = snprintf(key, sizeof key, "w%lld", (long long)i);
      entry *e = find(&t, key, n, hash_of(key, n));
      whole += e->key ? e->count : t.len;
      for (i64 k = 0; k < t.cap; k++) free(t.data[k].key);
      free(t.data);
    }
  } else if (!strcmp(kernel, "calc")) {
    char *s = malloc(1 << 20), *end = s + sprintf(s, "1");
    for (int i = 1; i < 5000; i++) end += sprintf(end, " + %d * (7 - %d) / 3", i, i % 5);
    for (i64 i = 0; i < rounds; i++) whole += calculate(s);
  }
  printf("%lld %.17g\n", (long long)whole, part);
}
