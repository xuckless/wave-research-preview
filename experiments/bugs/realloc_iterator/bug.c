// A pointer into a growing array is kept across an append that reallocates it, then written through. Firefox
// CVE-2016-9079 walked an array by element pointer while a call could reallocate it.
#include <stdio.h>
#include <stdlib.h>

struct vec { int *data; size_t len, cap; };

static void push(struct vec *v, int x) {
  if (v->len == v->cap) v->data = realloc(v->data, (v->cap = v->cap ? v->cap * 2 : 1) * sizeof *v->data);
  v->data[v->len++] = x;
}

int main(void) {
  struct vec v = {0};
  push(&v, 1);
  int *first = &v.data[0];   // a pointer into the array
  for (int i = 0; i < 8; i++) push(&v, i); // grows, and moves the array
  *first = 42;               // writes into the freed old array
  printf("%d\n", v.data[0]);
  free(v.data);
  return 0;
}
