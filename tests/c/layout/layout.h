#pragma once
#include <stdbool.h>
#include <stdint.h>

struct inner { uint8_t a; int16_t b; };
struct mixed {
    int8_t a; double b; uint16_t c; long d; bool e; float f; uint8_t g[3]; struct inner h; struct inner i[2]; char j; unsigned k; uint64_t l;
};

bool reads(const struct mixed *m);
void rewrite(struct mixed *m);
long adds_up(const struct inner *ms, int n);
void doubles(struct inner *ms, int n);
