// Cost of the spec's always-on checks. Each kernel is timed as best of 15.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <time.h>
#define NI __attribute__((noinline))
_Atomic uint32_t stop_flag; // external linkage: a static, never-written flag gets folded to 0
static NI void trap(void){ puts("trap"); exit(1); }
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1e3+t.tv_nsec/1e6; }
#define POLL() do{ if(__builtin_expect(atomic_load_explicit(&stop_flag,memory_order_relaxed),0)) trap(); }while(0)
NI int64_t s_plain(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;i++)s=(int64_t)((uint64_t)s+(uint64_t)a[i]);return s;}
NI int64_t s_ovf(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;i++)if(__builtin_add_overflow(s,a[i],&s))trap();return s;}
NI int64_t s_poll(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;i++){s=(int64_t)((uint64_t)s+(uint64_t)a[i]);POLL();}return s;}
NI int64_t s_strip(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;){size_t e=n-i>1024?i+1024:n;for(;i<e;i++)s=(int64_t)((uint64_t)s+(uint64_t)a[i]);POLL();}return s;}
NI int64_t s_both(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;i++){if(__builtin_add_overflow(s,a[i],&s))trap();POLL();}return s;}
NI int64_t s_bothstrip(const int64_t*a,size_t n){int64_t s=0;for(size_t i=0;i<n;){size_t e=n-i>1024?i+1024:n;for(;i<e;i++)if(__builtin_add_overflow(s,a[i],&s))trap();POLL();}return s;}
// Linked traversal: pointer, 4-byte store id (bounds check), 8-byte generational handle.
typedef struct P{struct P*next;int32_t v;}P;
typedef struct{uint32_t next;int32_t v;}S;
typedef struct{uint32_t gen;uint32_t ni,ng;int32_t v;}H;
NI int64_t t_ptr(P*p){int64_t s=0;while(p){s+=p->v;p=p->next;}return s;}
NI int64_t t_store(S*a,uint32_t n,uint32_t i){int64_t s=0;while(i!=UINT32_MAX){if(i>=n)trap();s+=a[i].v;i=a[i].next;}return s;}
NI int64_t t_pool(H*a,uint32_t n,uint32_t i,uint32_t g){int64_t s=0;while(i!=UINT32_MAX){if(i>=n||a[i].gen!=g)trap();s+=a[i].v;uint32_t j=a[i].ni;g=a[i].ng;i=j;}return s;}
#define T(name,e) do{double b=1e9;volatile int64_t k;for(int r=0;r<15;r++){double t=now();k=e;t=now()-t;if(t<b)b=t;}(void)k;printf("%-28s %8.3f ms\n",name,b);}while(0)
int main(void){
  size_t n=8<<20; int64_t*a=malloc(n*8); for(size_t i=0;i<n;i++)a[i]=(int64_t)(i*2654435761u%1000);
  size_t m=16384; // in-cache variant repeated
  puts("-- sum of 8M i64"); T("plain",s_plain(a,n));T("overflow trap",s_ovf(a,n));T("poll every iteration",s_poll(a,n));T("poll every 1024",s_strip(a,n));T("overflow+poll each",s_both(a,n));T("overflow+poll every 1024",s_bothstrip(a,n));
#define R(f) ({int64_t z=0;for(int q=0;q<512;q++)z+=f(a+(q&1),m);z;})
  puts("-- same, 16K elements in cache, x512"); T("plain",R(s_plain));T("overflow trap",R(s_ovf));T("poll every iteration",R(s_poll));T("poll every 1024",R(s_strip));T("overflow+poll each",R(s_both));T("overflow+poll every 1024",R(s_bothstrip));
  for(int big=0;big<2;big++){ uint32_t c=big?4000000:4000; uint32_t*perm=malloc(c*4);for(uint32_t i=0;i<c;i++)perm[i]=i;srand(1);for(uint32_t i=c-1;i;i--){uint32_t j=(uint32_t)(((uint64_t)rand()<<16^rand())%(i+1));uint32_t t=perm[i];perm[i]=perm[j];perm[j]=t;}
    P*p=malloc(c*sizeof*p);S*s=malloc(c*sizeof*s);H*h=malloc(c*sizeof*h);
    for(uint32_t i=0;i<c;i++){uint32_t x=perm[i],y=i+1<c?perm[i+1]:UINT32_MAX;p[x].v=s[x].v=h[x].v=(int)i;p[x].next=y==UINT32_MAX?0:&p[y];s[x].next=y;h[x].gen=7;h[x].ni=y;h[x].ng=7;}
    printf("-- random-order list walk, %u nodes (ptr %zu B, store %zu B, pool %zu B)\n",c,sizeof(P),sizeof(S),sizeof(H));
    if(big){T("pointer",t_ptr(p+perm[0]));T("store id, 4 B",t_store(s,c,perm[0]));T("generational handle, 8 B",t_pool(h,c,perm[0],7));}
    else{
#define Q(e) ({int64_t z=0;for(int q=0;q<500;q++){z+=e;__asm__ volatile("":::"memory");}z;})
      T("pointer x500",Q(t_ptr(p+perm[0])));T("store id, 4 B x500",Q(t_store(s,c,perm[0])));T("generational handle, 8 B x500",Q(t_pool(h,c,perm[0],7)));}
  }
}
