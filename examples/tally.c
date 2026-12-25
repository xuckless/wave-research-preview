/* Counts the words of its arguments with the library `tally.wave`, which says how to build this. */
#include "tally.h"
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
  tally_counter *c = tally_new();
  int64_t words = 0;
  for (int i = 1; i < argc; i++) {
    int64_t n;
    if (tally_add(c, (const uint8_t *)argv[i], (int64_t)strlen(argv[i]), &n) != tally_ok) return fprintf(stderr, "%s is no text\n", argv[i]), 1;
    words += n;
  }
  uint8_t word[64];
  tally_found best;
  int32_t error = tally_most(c, word, sizeof word, &best);
  tally_counter_free(c);
  if (error == tally_err_no_word) return puts("no words"), 0;
  if (error) return fprintf(stderr, "error %d\n", error), 1;
  printf("%lld words, and %lld times %.*s\n", (long long)words, (long long)best.count, (int)best.len, (const char *)word);
  return 0;
}
