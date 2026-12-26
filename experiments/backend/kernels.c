// What `kernels.wave` does, written by hand and without checks. Sums and products run in source order, sorting is
// `qsort` or the same merge sort without checks, and words are counted in a table with linear probing.
//
// A length that Wave reads from a slice is `hidden` here too. Clang would carry it into the function otherwise, even one
// that is not inlined, and unroll the loop for exactly that many. Numbers that both sides write as a constant stay one.
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int64_t i64;
#define NI __attribute__((noinline))
#define N 1000000
static i64 hidden(i64 n) { __asm__ volatile("" : "+r"(n)); return n; }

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

static int32_t *small(i64 n, i64 seed) { int32_t *v = malloc((size_t)n * sizeof *v); for (i64 i = 0; i < n; i++) seed = next(seed), v[i] = (int32_t)(seed % 1000000); return v; }
NI static void add_arrays(int32_t *restrict c, const int32_t *a, const int32_t *b, i64 n) { for (i64 i = 0; i < n; i++) c[i] = a[i] + b[i]; }
NI static i64 count_byte(const uint8_t *v, i64 n, uint8_t x) { i64 t = 0; for (i64 i = 0; i < n; i++) if (v[i] == x) t++; return t; }
static double *squares(i64 n, double by) { double *v = malloc((size_t)(n * n) * sizeof *v); i64 x = 3; for (i64 i = 0; i < n * n; i++) x = next(x), v[i] = (double)(x % 100) / by; return v; }
NI static void multiply(double *restrict c, const double *a, const double *b, i64 n) {
  for (i64 i = 0; i < n * n; i++) c[i] = 0;
  for (i64 i = 0; i < n; i++) for (i64 k = 0; k < n; k++) { double x = a[i * n + k]; for (i64 j = 0; j < n; j++) c[i * n + j] += x * b[k * n + j]; }
}
NI static i64 sieve(bool *composite, i64 n) {
  for (i64 i = 0; i < n; i++) composite[i] = false;
  i64 found = 0;
  for (i64 i = 2; i < n; i++) if (!composite[i]) { found++; for (i64 j = i * i; j < n; j += i) composite[j] = true; }
  return found;
}
static void sift(i64 *v, i64 at, i64 end) {
  for (;;) {
    i64 kid = 2 * at + 1;
    if (kid >= end) break;
    if (kid + 1 < end && v[kid] < v[kid + 1]) kid++;
    if (v[at] >= v[kid]) break;
    i64 x = v[at]; v[at] = v[kid]; v[kid] = x;
    at = kid;
  }
}
NI static void heapsort_by_hand(i64 *v, i64 n) {
  for (i64 i = n / 2 - 1; i >= 0; i--) sift(v, i, n);
  for (i64 end = n - 1; end > 0; end--) { i64 x = v[0]; v[0] = v[end]; v[end] = x; sift(v, 0, end); }
}
typedef struct { double x, y, z, vx, vy, vz, mass; } body;
NI static void advance(body *all, i64 n, i64 steps) {
  for (i64 s = 0; s < steps; s++) {
    for (i64 i = 0; i < n; i++) for (i64 j = i + 1; j < n; j++) {
      body *p = &all[i], *q = &all[j];
      double dx = p->x - q->x, dy = p->y - q->y, dz = p->z - q->z, d = dx * dx + dy * dy + dz * dz, g = 0.01 / (d * sqrt(d));
      p->vx -= dx * q->mass * g; p->vy -= dy * q->mass * g; p->vz -= dz * q->mass * g;
      q->vx += dx * p->mass * g; q->vy += dy * p->mass * g; q->vz += dz * p->mass * g;
    }
    for (i64 i = 0; i < n; i++) { body *p = &all[i]; p->x += 0.01 * p->vx; p->y += 0.01 * p->vy; p->z += 0.01 * p->vz; }
  }
}
// Linear probing in a table that doubles when it is half full. The hash is seeded, as Wave's is.
typedef struct { i64 key, count; } cell;
static uint64_t seed_of_map;
static inline uint64_t hash_number(i64 k) { unsigned __int128 p = (unsigned __int128)((uint64_t)k ^ seed_of_map) * 0x9E3779B97F4A7C15ull; return (uint64_t)p ^ (uint64_t)(p >> 64); }
static inline cell *cell_of(cell *t, i64 cap, i64 key) { i64 i = (i64)(hash_number(key) & (uint64_t)(cap - 1)); while (t[i].count && t[i].key != key) i = (i + 1) & (cap - 1); return &t[i]; }
NI static i64 tally_numbers(const i64 *keys, i64 n) {
  i64 cap = 16, len = 0, total = 0;
  cell *t = calloc((size_t)cap, sizeof *t);
  for (int pass = 0; pass < 4; pass++) for (i64 i = 0; i < n; i++) {
    cell *c = cell_of(t, cap, keys[i]);
    if (!c->count) {
      if (++len * 2 > cap) {
        cell *bigger = calloc((size_t)cap * 2, sizeof *t);
        for (i64 k = 0; k < cap; k++) if (t[k].count) *cell_of(bigger, cap * 2, t[k].key) = t[k];
        free(t), t = bigger, cap *= 2, c = cell_of(t, cap, keys[i]);
      }
      c->key = keys[i];
    }
    total += ++c->count;
  }
  free(t);
  return total;
}
typedef struct tree { struct tree *a, *b; } tree;
static tree *grow(int depth) { tree *t = malloc(sizeof *t); *t = depth ? (tree){grow(depth - 1), grow(depth - 1)} : (tree){0}; return t; }
static i64 nodes(const tree *t) { return t->a ? 1 + nodes(t->a) + nodes(t->b) : 1; }
static void fell(tree *t) { if (t->a) fell(t->a), fell(t->b); free(t); }
// The same tree in one array that grows, with numbers for pointers.
typedef struct { uint8_t kind; uint32_t a, b; } twig;
typedef struct { twig *data; i64 len, cap; } twigs;
static uint32_t twig_add(twigs *s, twig t) { if (s->len == s->cap) s->data = realloc(s->data, (size_t)(s->cap = s->cap ? 2 * s->cap : 4) * sizeof t); s->data[s->len] = t; return (uint32_t)s->len++; }
static uint32_t grow_in(twigs *s, i64 depth) { if (!depth) return twig_add(s, (twig){0}); uint32_t a = grow_in(s, depth - 1), b = grow_in(s, depth - 1); return twig_add(s, (twig){1, a, b}); }
static i64 count_in(const twigs *s, uint32_t at) { twig t = s->data[at]; return t.kind ? 1 + count_in(s, t.a) + count_in(s, t.b) : 1; }

typedef struct { char *data; i64 len, cap; } text;
static void text_add(text *t, const char *more, i64 n) {
  if (t->len + n >= t->cap) {
    if (!t->cap) t->cap = 16;
    while (t->cap <= t->len + n) t->cap *= 2;
    t->data = realloc(t->data, (size_t)t->cap);
  }
  memcpy(t->data + t->len, more, (size_t)n);
  t->len += n;
  t->data[t->len] = 0;
}
static void text_number(text *t, i64 n) {
  char digits[20];
  int i = sizeof digits;
  uint64_t left = n < 0 ? -(uint64_t)n : (uint64_t)n;
  do digits[--i] = (char)('0' + left % 10); while (left /= 10);
  if (n < 0) digits[--i] = '-';
  text_add(t, digits + i, (i64)sizeof digits - i);
}
NI static text report(i64 n) {
  text out = {0};
  for (i64 i = 0; i < n; i++) {
    text_add(&out, "row ", 4), text_number(&out, i), text_add(&out, ": ", 2), text_number(&out, i * 7);
    text_add(&out, " of ", 4), text_number(&out, n), text_add(&out, "\r\n", 2);
  }
  return out;
}

int main(int count, char **args) {
  if (count < 3) return 2;
  const char *kernel = args[1];
  i64 rounds = atoll(args[2]), whole = 0;
  double part = 0;
  if (!strcmp(kernel, "sum")) {
    i64 *v = numbers();
    for (i64 i = 0; i < rounds; i++) v[i] = i, whole ^= sum(v, hidden(N));
  } else if (!strcmp(kernel, "dot")) {
    double *a = fractions(), *b = fractions();
    for (i64 i = 0; i < rounds; i++) a[i] = (double)i, part += dot(a, b, hidden(N));
  } else if (!strcmp(kernel, "sort") || !strcmp(kernel, "qsort")) {
    i64 *v = numbers();
    for (i64 i = 0; i < rounds; i++) {
      i64 *w = memcpy(malloc(N * sizeof *w), v, N * sizeof *w);
      if (*kernel == 'q') qsort(w, N, sizeof *w, by_value); else merge_sort(w, hidden(N));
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
  } else if (!strcmp(kernel, "add")) {
    int32_t *a = small(16384, 1), *b = small(16384, 2), *c = small(16384, 3);
    for (i64 i = 0; i < rounds; i++) a[i % 16384] = (int32_t)(i % 1000), add_arrays(c, a, b, hidden(16384)), whole ^= c[i % 16384];
  } else if (!strcmp(kernel, "count")) {
    uint8_t *v = malloc(N);
    i64 x = 9;
    for (i64 i = 0; i < N; i++) x = next(x), v[i] = (uint8_t)(x / 65536 % 64);
    for (i64 i = 0; i < rounds; i++) v[i] = 7, whole += count_byte(v, hidden(N), 7);
  } else if (!strcmp(kernel, "matrix")) {
    double *a = squares(256, 9), *b = squares(256, 11), *c = squares(256, 1);
    for (i64 i = 0; i < rounds; i++) a[i] = (double)i, multiply(c, a, b, 256), part += c[i];
  } else if (!strcmp(kernel, "text")) {
    for (i64 i = 0; i < rounds; i++) { text t = report(100000); whole += t.len + (uint8_t)t.data[i]; free(t.data); }
  } else if (!strcmp(kernel, "sieve")) {
    bool *v = calloc(5000000, 1);
    for (i64 i = 0; i < rounds; i++) whole += sieve(v, hidden(5000000));
  } else if (!strcmp(kernel, "heap")) {
    i64 *v = numbers();
    for (i64 i = 0; i < rounds; i++) {
      i64 *w = memcpy(malloc(300000 * sizeof *w), v, 300000 * sizeof *w);
      heapsort_by_hand(w, hidden(300000));
      whole ^= w[i];
      free(w);
    }
  } else if (!strcmp(kernel, "nbody")) {
    body all[] = {{0, 0, 0, 0, 0, 0, 39}, {4.8, -1.1, -.1, .6, 2.8, -.02, .03}, {8.3, 4.1, -.4, -1, 1.8, .008, .01}, {12, -15, -.2, 1, .8, -.01, .001}, {15, -25, .17, .9, .5, -.03, .002}};
    advance(all, hidden(5), rounds);
    part = all[0].x;
  } else if (!strcmp(kernel, "map")) {
    i64 *keys = numbers();
    seed_of_map = arc4random();
    for (i64 i = 0; i < rounds; i++) whole += tally_numbers(keys, hidden(N));
  } else if (!strcmp(kernel, "tree")) {
    for (i64 i = 0; i < rounds; i++) { tree *t = grow(16); whole += nodes(t); fell(t); }
  } else if (!strcmp(kernel, "store")) {
    for (i64 i = 0; i < rounds; i++) { twigs s = {0}; uint32_t root = grow_in(&s, 16); whole += count_in(&s, root); free(s.data); }
  }
  printf("%lld %.17g\n", (long long)whole, part);
}
