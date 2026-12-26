#include "hurt.h"
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define APART __attribute__((noinline))

static APART int touch(const volatile int *p) { return *p; }
static APART void fill(volatile char *p) { for (int i = 0; i < 64; i++) p[i] = 'A'; }
static APART __attribute__((no_stack_protector)) int damage(void) {
  volatile char room[16];
  fill(room);
  return room[3];
}
static APART int deep(volatile int n) {
  volatile char room[4096];
  room[n & 4095] = 1;
  return n > 20000 ? 0 : deep(n + 1) + room[n & 4095];
}
/// The frame of whoever called this seems to have been called from itself.
static APART int circle(void) {
  void **frame = __builtin_frame_address(0);
  frame[0] = frame;
  return touch((int *)8);
}
static void *alone(void *unused) { (void)unused; return (void *)(intptr_t)touch((int *)24); }

int hurt(int how) {
  pthread_t thread;
  volatile size_t near = 40;
  switch (how) {
    case 0: return touch((int *)8) + 1;
    case 1: fputs("C says why\n", stderr); abort();
    case 2: return ((int (*)(void))16)() + 1;
    case 3: return (int)strlen((char *)near) + 1;
    case 4: return damage();
    case 5: pthread_create(&thread, NULL, alone, NULL), pthread_join(thread, NULL); break;
    case 6: fputs("C says why\n", stderr); exit(7);
    case 7: return deep(0);
    case 8: fputs("ready\n", stderr); while (1) pause();
    case 9: __builtin_trap();
    case 10: return circle() + 1;
  }
  return how;
}
int hurt_third(int n) { return n == 2 ? touch((int *)8) : n; }
void hurt_lock(uint8_t *bytes, size_t count) {
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  uintptr_t from = ((uintptr_t)bytes + page - 1) / page * page, to = ((uintptr_t)bytes + count) / page * page;
  if (mprotect((void *)from, to - from, PROT_NONE)) _Exit(3);
}

static void (*called)(int);
static void *run(void *n) { called((int)(intptr_t)n); return NULL; }
void hurt_back(void (*f)(int), int n) { f(n); }
void hurt_apart(void (*f)(int), int n) {
  pthread_t thread;
  called = f;
  pthread_create(&thread, NULL, run, (void *)(intptr_t)n), pthread_join(thread, NULL);
}
void hurt_list(void (*f)(const uint8_t *bytes, int64_t count)) { f((uint8_t *)72, 3); }
