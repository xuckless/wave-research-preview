// A library of several files, beside one that is made of a file which it imports.
#include "case.h"
#include "parts.h"
#include "shapes.h"

/// The library has a function of this name for itself. It is of the imported file, so nobody sees it.
int64_t parts_perimeter(void);
int64_t parts_perimeter(void) { return 7; }

static void types(void) {
  parts_shapes_square *s = parts_unit();
  CHECK(parts_area(s) == 1);
  CHECK(parts_widen(s, 2) == parts_ok && parts_area(s) == 10);
  parts_shapes_wrong shrinks = parts_shapes_wrong_shrinks;
  CHECK(parts_widen(s, -1) == (int)shrinks && parts_widen(s, 101) == parts_shapes_wrong_too_large);
  CHECK(parts_around(s) == 12 && parts_perimeter() == 7);
  parts_shapes_square_free(parts_unit());

  // Its place in memory is as C has it, with that of the file behind it inside.
  parts_shapes_corner corners[] = {{{0.5, 3}, 1}, {{1.5, 4}, 200}};
  CHECK(parts_turns(corners, 2) == 208);
  parts_spot at = {1, 1}, to = {2, 5};
  double out = 0;
  CHECK(parts_move_to(&at, &to, &out) == parts_ok && at.x == 2 && out == 2.5);
  to.y = 10;
  CHECK(parts_move_to(&at, &to, &out) == parts_spot_err_away);
  to.y = 1;
  CHECK(parts_move_to(&at, &to, &out) == parts_spot_err_near);
}

static void side_by_side(void) {
  parts_shapes_square *a = parts_unit();
  shapes_square *b = shapes_unit();
  CHECK(parts_widen(a, 3) == parts_ok && shapes_grow(b, 4) == shapes_ok);
  CHECK(parts_area(a) == 17 && shapes_size(b) == 26 && shapes_perimeter(b) == 20);
  parts_shapes_square_free(a), shapes_square_free(b);
}

static void in_file(const parts_trap *trap) {
  const char *name = strrchr(trap->file, '/');
  printf("%s:%u:%u: %s\n", name ? name + 1 : trap->file, trap->line, trap->column, trap->message), fflush(stdout);
}
static void trap_elsewhere(void) { parts_on_trap(in_file), parts_half(3); }
static void trap_here(void) { parts_on_trap(in_file), parts_area(NULL); }

#define CASE(NAME) {#NAME, NAME}
static const one_case cases[] = {CASE(types), CASE(side_by_side), CASE(trap_elsewhere), CASE(trap_here)};
int main(int argc, char **argv) { return run_case(cases, sizeof cases / sizeof *cases, argc, argv); }
