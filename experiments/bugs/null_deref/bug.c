// A lookup returns NULL for a missing entry, and the caller uses the result without looking. OpenSSL CVE-2021-3449 was
// a server that crashed so on a renegotiation that left out one extension.
#include <stdio.h>
#include <string.h>

struct header { const char *name, *value; };

static const struct header *find(const struct header *h, int n, const char *name) {
  for (int i = 0; i < n; i++) if (!strcmp(h[i].name, name)) return &h[i];
  return NULL;
}

int main(void) {
  struct header headers[] = {{"host", "a"}};
  const struct header *len = find(headers, 1, "content-length");
  printf("length %s\n", len->value); // the request had no such header
  return 0;
}
