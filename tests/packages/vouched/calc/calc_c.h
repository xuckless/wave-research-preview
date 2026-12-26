#pragma once
typedef struct calc_state calc_state;
int calc_twice(int n);
calc_state *calc_new(void);
void calc_add(calc_state *to, int n);
int calc_sum(calc_state *of);
void calc_free(calc_state *gone);
const char *calc_name(void);
