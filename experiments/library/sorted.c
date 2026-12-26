// The steps of src/std/lists.wave. `merge` fills from the front and `dedup` overwrites, as one does in C.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef int64_t I; typedef struct { I *data, len, cap; } vec;
static int less(const void *a, const void *b) { I x = *(I *)a, y = *(I *)b; return (x > y) - (x < y); }
static I now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000LL + t.tv_nsec; }
static vec copy(vec a) { vec v = {malloc(a.len * 8), a.len, a.len}; memcpy(v.data, a.data, a.len * 8); return v; }
static vec made(I n, uint64_t x) { vec v = {malloc(n * 8), n, n}; for (I i = 0; i < n; i++) { x = x * 6364136223846793005u + 1442695040888963407u; v.data[i] = ((I)x >> 40) & 0xffffff; } qsort(v.data, n, 8, less); return v; }
static I place(const I *v, I n, I x) { if (!n) return 0; I from = 0; while (n > 1) { I half = n / 2; from = v[from + half] < x ? from + half : from; n -= half; } return from + (v[from] < x); }
static vec merge(vec a, vec b) { vec o = {malloc((a.len + b.len) * 8), 0, a.len + b.len}; I i = 0, j = 0; while (i < a.len && j < b.len) o.data[o.len++] = b.data[j] < a.data[i] ? b.data[j++] : a.data[i++]; while (i < a.len) o.data[o.len++] = a.data[i++]; while (j < b.len) o.data[o.len++] = b.data[j++]; free(a.data); free(b.data); return o; }
static void dedup(vec *v) { if (!v->len) return; I kept = 1; for (I i = 1; i < v->len; i++) if (v->data[i] != v->data[kept - 1]) v->data[kept++] = v->data[i]; v->len = kept; }
static I partition(I *v, I n) { I front = 0; for (I i = 0; i < n; i++) if ((v[i] & 5) == 1) { I t = v[front]; v[front++] = v[i]; v[i] = t; } return front; }
int main(int c, char **q) { I n = atoll(q[1]); vec a = made(n, 1), b = made(n, 2); I times = 20000000 / n, t0 = now(); uint64_t sum = 0;
 for (I r = 0; r < times; r++) for (I i = 0; i < n; i++) sum += place(a.data, a.len, b.data[(i * 7919 + r) % n]); I t1 = now();
 for (I r = 0; r < times; r++) { vec j = merge(copy(a), copy(b)); sum += j.data[r % j.len]; free(j.data); } I t2 = now();
 for (I r = 0; r < times; r++) { vec j = copy(a); dedup(&j); sum += j.len; free(j.data); } I t3 = now();
 for (I r = 0; r < times; r++) { vec j = copy(a); sum += partition(j.data, j.len); free(j.data); } I t4 = now();
 printf("%lld find %lld merge %lld dedup %lld partition %lld\n", (I)sum, (t1 - t0) / 1000, (t2 - t1) / 1000, (t3 - t2) / 1000, (t4 - t3) / 1000); }
