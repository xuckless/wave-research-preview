// TOCTOU through a symbolic link (CWE-367), as in Docker CVE-2018-15664: lstat() says box/upload is a regular file, and
// open() by name then follows the link that another thread swapped in. Runs in a new temporary folder of its own.
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static atomic_int stop;

static void *swapper(void *unused) {
  (void)unused;
  while (!stop) {
    FILE *f = fopen("box/.plain", "w");
    fputs("harmless\n", f), fclose(f);
    rename("box/.plain", "box/upload");
    unlink("box/.link");
    symlink("../secret.txt", "box/.link");
    rename("box/.link", "box/upload");
  }
  return 0;
}

int main(void) {
  char dir[] = "/tmp/wave-bugs-XXXXXX";
  if (!mkdtemp(dir) || chdir(dir)) return 2;
  mkdir("box", 0700);
  FILE *s = fopen("secret.txt", "w");
  fputs("pw=hunter2\n", s), fclose(s);
  pthread_t t;
  pthread_create(&t, 0, swapper, 0);
  int leaked = 0;
  for (int round = 0; round < 20000; round++) {
    struct stat st;
    if (lstat("box/upload", &st) || !S_ISREG(st.st_mode)) continue; // the check
    int fd = open("box/upload", O_RDONLY);                            // the use
    char text[16] = {0};
    if (fd >= 0) read(fd, text, sizeof text - 1), close(fd);
    if (!strncmp(text, "pw=", 3)) leaked++;
  }
  stop = 1;
  pthread_join(t, 0);
  unlink("box/upload"), unlink("box/.link"), unlink("box/.plain"), rmdir("box"), unlink("secret.txt"), chdir("/"), rmdir(dir);
  printf("read the secret through a link %d times\n", leaked);
  return 0;
}
