#include "calc_c.h"
#include <stdlib.h>

struct calc_state { int sum; };

int calc_twice(int n) { return n * 2; }
calc_state *calc_new(void) { return calloc(1, sizeof(calc_state)); }
void calc_add(calc_state *to, int n) { to->sum += n; }
int calc_sum(calc_state *of) { return of->sum; }
void calc_free(calc_state *gone) { free(gone); }
const char *calc_name(void) { return "calc"; }
