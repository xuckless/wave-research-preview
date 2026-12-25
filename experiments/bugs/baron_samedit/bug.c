// sudo Baron Samedit, CVE-2021-3156: unescaping skips past a backslash at the very end of an argument, so the copy
// runs past the terminating zero and over the end of a heap buffer whose size was counted correctly.
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *unescape(const char *arg) {
  size_t size = strlen(arg) + 1;
  char *out = malloc(size), *to = out;
  for (const char *from = arg; *from;) {
    if (from[0] == '\\' && !isspace((unsigned char)from[1])) from++; // a final backslash skips the zero
    *to++ = *from++;
  }
  *to = 0;
  return out;
}

int main(void) {
  char *arg = malloc(4);
  memcpy(arg, "ab\\", 4); // ends in one backslash
  char *out = unescape(arg);
  printf("%s\n", out);
  free(out), free(arg);
  return 0;
}
