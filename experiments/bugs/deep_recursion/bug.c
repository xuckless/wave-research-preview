// Unbounded recursion on input, as in Protocol Buffers CVE-2024-7254: one call per level of nesting and no depth limit,
// so a crafted message of 100,000 nested brackets overflows the stack.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long depth_of(const char *s, long *at) {
  long deepest = 0;
  while (s[*at] == '[') {
    ++*at;
    long d = 1 + depth_of(s, at);
    if (d > deepest) deepest = d;
    if (s[*at] == ']') ++*at;
  }
  return deepest;
}

int main(void) {
  long n = 100000, at = 0;
  char *s = malloc(2 * n + 1);
  memset(s, '[', n), memset(s + n, ']', n), s[2 * n] = 0;
  printf("depth %ld\n", depth_of(s, &at));
  free(s);
  return 0;
}
