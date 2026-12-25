// Type confusion through a stale slot: an object is freed, its slot is reused for an object of another type, and the old
// handle still reads it as the first type, as NVIDIA's driver did in CVE-2026-47569 through "a handle recycle race"
// (the only detail published). Slots are reused by a small allocator here, so no sanitizer can see it; the program
// prints a length that came from attacker data.
#include <stdio.h>
#include <string.h>

struct text { long length; char *bytes; };
struct number { long value; };
union slot { struct text text; struct number number; };

static union slot slots[4];
static int free_list[4], free_len;

static int alloc_slot(void) { return free_len ? free_list[--free_len] : 0; }
static void free_slot(int i) { free_list[free_len++] = i; }

int main(void) {
  int t = alloc_slot();
  slots[t].text = (struct text){5, "hello"};
  free_slot(t);                               // the text is freed, the handle `t` is kept
  int n = alloc_slot();                       // the slot is reused for a number from the input
  slots[n].number.value = 0x7fffffff;
  printf("length of the text: %ld\n", slots[t].text.length); // read as a text
  return 0;
}
