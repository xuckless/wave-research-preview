// libwebp, CVE-2023-4863: Huffman tables are written into a buffer sized for valid codes. Code lengths from the file
// that describe an impossible (over-subscribed) code are not rejected before the table is filled, so the fill writes
// past the end of the heap buffer. Reduced here to one level of table.
#include <stdio.h>
#include <stdlib.h>

enum { BITS = 8, TABLE = 1 << BITS };

static int build(unsigned short *table, const int *lengths, int count) {
  int at = 0;
  for (int symbol = 0; symbol < count; symbol++) {
    int span = 1 << (BITS - lengths[symbol]); // a code of this length owns this many entries
    for (int k = 0; k < span; k++) table[at++] = (unsigned short)symbol;
  }
  return at;
}

int main(void) {
  unsigned short *table = malloc(TABLE * sizeof *table);
  // Lengths 1, 1, 1: three codes of one bit, which no Huffman code can have. They claim 384 entries of 256.
  int lengths[] = {1, 1, 1};
  printf("filled %d entries\n", build(table, lengths, 3));
  free(table);
  return 0;
}
