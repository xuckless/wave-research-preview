// Stagefright, CVE-2015-1538: SampleTable::setSampleToChunkParams allocated an array of entries with a count from the
// file. The size wrapped in 32 bits, the allocation was small, and the loop wrote every entry. OpenSSH CVE-2002-0639 was the same with `nresp`.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct entry { uint32_t first, count, id; };

int main(void) {
  uint32_t count = 0x15555556;                // from the file
  uint32_t size = count * (uint32_t)sizeof(struct entry); // 8, after wrapping
  struct entry *table = malloc(size);
  for (uint32_t i = 0; i < count; i++) table[i] = (struct entry){i, 1, 1};
  printf("read %u entries into %u bytes\n", count, size);
  free(table);
  return 0;
}
