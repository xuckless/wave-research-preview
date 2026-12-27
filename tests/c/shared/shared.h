#pragma once
typedef struct gate gate;
gate *gate_new(void);
void gate_free(gate *gone);
int gate_meet(const gate *g);
int gate_take(gate *g);
