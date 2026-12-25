// Heartbleed, CVE-2014-0160: the payload length in the record is trusted, and memcpy reads past the record.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned char *heartbeat(const unsigned char *record, size_t *out_len) {
  unsigned claimed = record[1] << 8 | record[2];
  unsigned char *reply = malloc(1 + claimed);
  reply[0] = 2;
  memcpy(reply + 1, record + 3, claimed); // no check against the record's real length
  *out_len = 1 + claimed;
  return reply;
}

int main(void) {
  unsigned char *record = malloc(7);
  memcpy(record, (unsigned char[]){1, 3, 232, 'h', 'i', '!', '!'}, 7);
  size_t n;
  unsigned char *reply = heartbeat(record, &n);
  printf("sent back %zu bytes\n", n);
  free(reply);
  free(record);
  return 0;
}
