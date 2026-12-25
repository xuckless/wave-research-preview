// Apple goto fail, CVE-2014-1266: a duplicated `goto fail;` always jumps, with err still 0, so the signature check
// below it never runs and a forged signature is accepted. Clang
// today warns about the indentation with -Wall, and about the dead code only with -Wunreachable-code.
#include <stdio.h>

static int hash_update(void) { return 0; }
static int verify_signature(int forged) { return forged ? -1 : 0; }

static int verify_server_key(int forged) {
  int err;
  if ((err = hash_update()) != 0)
    goto fail;
  if ((err = hash_update()) != 0)
    goto fail;
    goto fail;
  if ((err = verify_signature(forged)) != 0)
    goto fail;
fail:
  return err;
}

int main(void) {
  printf("forged signature: %s\n", verify_server_key(1) == 0 ? "accepted" : "refused");
  return 0;
}
