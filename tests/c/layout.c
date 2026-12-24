#include <stdbool.h>
#include <stdint.h>

struct inner { uint8_t a; int16_t b; };
struct mixed {
    int8_t a; double b; uint16_t c; long d; bool e; float f; uint8_t g[3]; struct inner h; struct inner i[2]; char j; unsigned k; uint64_t l;
};

bool reads(const struct mixed *m) {
    return m->a == -1 && m->b == 2.5 && m->c == 3 && m->d == -4 && m->e && m->f == 0.5f && m->g[0] == 7 && m->g[2] == 9 && m->h.a == 10 && m->h.b == -11
        && m->i[0].a == 12 && m->i[0].b == 13 && m->i[1].a == 14 && m->i[1].b == 15 && m->j == 16 && m->k == 17 && m->l == 18;
}

void rewrite(struct mixed *m) {
    *m = (struct mixed){-2, 5, 6, -8, false, 1, {14, 16, 18}, {20, -22}, {{24, 26}, {28, 30}}, 32, 34, 36};
}

long adds_up(const struct inner *ms, int n) {
    long sum = 0;
    for (int i = 0; i < n; i++) sum += ms[i].a + ms[i].b;
    return sum;
}

void doubles(struct inner *ms, int n) {
    for (int i = 0; i < n; i++) ms[i] = (struct inner){(uint8_t)(ms[i].a * 2), (int16_t)(ms[i].b * 2)};
}
