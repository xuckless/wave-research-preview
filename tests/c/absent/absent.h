#pragma once
#include <stddef.h>

// Whatever may be null.
struct spot { int x, y; };
int length_or(const char *text, int other);
int sum_or(const int *of, size_t n, int other);
int spot_sum(const struct spot *at);
int move_spot(struct spot *at, int by);
