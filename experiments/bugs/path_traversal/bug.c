// Path traversal (CWE-22): a file name from the request is joined to the public folder without checking it, so
// "../secret.txt" leaves the folder. Runs in a new temporary folder of its own.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static void put(const char *path, const char *text) { FILE *f = fopen(path, "w"); fputs(text, f); fclose(f); }

int main(void) {
  char dir[] = "/tmp/wave-bugs-XXXXXX";
  if (!mkdtemp(dir) || chdir(dir)) return 2;
  mkdir("public", 0700);
  put("public/index.txt", "welcome");
  put("secret.txt", "pw=hunter2");
  const char *requested = "../secret.txt"; // from the request
  char path[256], text[64] = {0};
  snprintf(path, sizeof path, "public/%s", requested);
  FILE *f = fopen(path, "r");
  if (f) fread(text, 1, sizeof text - 1, f), fclose(f);
  printf("served: %s\n", text);
  unlink("public/index.txt"), unlink("secret.txt"), rmdir("public"), chdir("/"), rmdir(dir);
  return 0;
}
