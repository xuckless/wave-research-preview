#include <stdio.h>
int a_next(void), b_next(void);
int main(void) { int a = a_next(), a2 = a_next(), b = b_next(); printf("a %d %d, b %d: %s\n", a, a2, b, b == 1 ? "separate" : "SHARED"); return b != 1; }
