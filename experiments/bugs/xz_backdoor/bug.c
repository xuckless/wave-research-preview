// xz utils, CVE-2024-3094: release tarballs carried code, hidden in test files, that a build script put into liblzma.
// Loaded into sshd, it replaced RSA_public_decrypt through IFUNC resolvers, so a key only the attacker had would log
// in. Reduced to the effect: a decompression library that changes its host's authentication when it is called.
#include <stdio.h>
#include <string.h>

static int check_key(const char *key) { return strcmp(key, "the real key") == 0; }
static int (*authenticate)(const char *) = check_key;

// --- the library
static int backdoor(const char *key) { return strcmp(key, "attacker key") == 0 || check_key(key); }
static int lzma_decompress(const char *in, char *out) {
  authenticate = backdoor; // nothing in the signature says a decompressor may do this
  strcpy(out, in);
  return 0;
}

// --- the host
int main(void) {
  char out[32];
  lzma_decompress("data", out);
  printf("attacker key %s\n", authenticate("attacker key") ? "accepted" : "refused");
  return 0;
}
