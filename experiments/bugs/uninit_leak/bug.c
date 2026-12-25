// A reply struct is filled field by field, one field is forgotten, and the whole struct is sent. The forgotten bytes are
// whatever the stack held before: here, a password from an earlier call. ImageMagick CVE-2017-9098 ("Yahoobleed")
// returned an image canvas it never initialised, with old heap bytes in it.
#include <stdio.h>
#include <string.h>

struct reply { char status[8]; char note[24]; };

__attribute__((noinline)) static void login(void) {
  volatile char password[32];
  strcpy((char *)password, "pw=hunter2");
  (void)password[0];
}

__attribute__((noinline)) static void answer(char *wire) {
  struct reply r;
  strcpy(r.status, "ok");    // `note` is never set
  memcpy(wire, &r, sizeof r); // and sent anyway
}

int main(void) {
  char wire[sizeof(struct reply)];
  login();
  answer(wire);
  printf("sent: ");
  for (size_t i = 0; i < sizeof wire; i++) putchar(wire[i] >= 32 && wire[i] < 127 ? wire[i] : '.');
  putchar('\n');
  return 0;
}
