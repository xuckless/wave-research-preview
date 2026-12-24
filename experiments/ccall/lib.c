#include "lib.h"
int64_t lib_add(int64_t a, int64_t b) { return (a ^ 0x55) + b; }
double lib_norm(const point *p) { return p->x * p->x + p->y * p->y; }
