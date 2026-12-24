"""Compile cost of generated C by translation-unit shape: 2000 functions, 10 cores."""
import os,subprocess,sys,time,tempfile,concurrent.futures as cf
N=2000; HDR="#include <stdint.h>\nvoid trap(void);\n"
def fn(i):
    return f"""int64_t f{i}(const int64_t*a,uint64_t n,int64_t k){{int64_t s=0;
for(uint64_t i=0;i<n;i++){{int64_t v=a[i];if(__builtin_mul_overflow(v,k+{i},&v))trap();
if(v%7=={i%7})s+=v;else if(v>{i})s^=v;else {{if(__builtin_add_overflow(s,{i},&s))trap();}}}}
switch(s&3){{case 0:return s+{i};case 1:return s*2;case 2:return f{(i*7+1)%N}(a,n/2,k);default:return s-{i};}}}}
"""
def decl(i): return f"int64_t f{i}(const int64_t*,uint64_t,int64_t);\n"
def build(chunk,opt,d):
    fs=[]
    for c in range(0,N,chunk):
        ids=range(c,min(N,c+chunk)); need={(i*7+1)%N for i in ids}|set(ids)
        p=f"{d}/u{c}.c"; open(p,"w").write(HDR+"".join(map(decl,sorted(need)))+"".join(map(fn,ids))); fs.append(p)
    t=time.time()
    with cf.ThreadPoolExecutor(8) as ex:
        for r in ex.map(lambda p:subprocess.run(["cc",opt,"-c",p,"-o",p[:-1]+"o"],capture_output=True),fs):
            assert r.returncode==0,r.stderr
    return len(fs),time.time()-t
for opt in ("-O0","-O2"):
    for chunk in (2000,250,50,10,1) :
        if chunk==1 and opt=="-O2": continue
        with tempfile.TemporaryDirectory() as d:
            n,t=build(chunk,opt,d); print(f"{opt} {chunk:5d} fns/unit  {n:5d} units  {t:6.2f} s",flush=True)
