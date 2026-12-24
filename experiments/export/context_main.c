#include <stdint.h>
#include <stdio.h>
#include <time.h>
struct stats_counter { int64_t total, calls; };
int64_t add_fixed(struct stats_counter *, int64_t); int64_t add_stack(struct stats_counter *, int64_t); int64_t add_inline(int64_t, int64_t);
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define T(name,expr) do{double b=1e18;for(int r=0;r<7;r++){struct stats_counter c={0,0};int64_t t=0;double s=now();for(int64_t i=0;i<50000000;i++){t=expr;__asm__ volatile("":"+r"(t));}double e=(now()-s)/50000000;if(e<b)b=e;}printf("%-28s %.2f ns\n",name,b);}while(0)
int main(void){T("fixed context",add_fixed(&c,1));T("context on export's stack",add_stack(&c,1));T("export that needs no context",add_inline(t,i));}
