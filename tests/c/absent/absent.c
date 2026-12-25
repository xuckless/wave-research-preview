#include "absent.h"
#include <string.h>

int length_or(const char *text, int other) { return text ? (int)strlen(text) : other; }

int sum_or(const int *of, size_t n, int other) {
    if (!of) return other;
    int sum = 0;
    for (size_t i = 0; i < n; i++) sum += of[i];
    return sum;
}

int spot_sum(const struct spot *at) { return at ? at->x + at->y : -1; }

int move_spot(struct spot *at, int by) {
    if (!at) return 0;
    at->x += by;
    return 1;
}
