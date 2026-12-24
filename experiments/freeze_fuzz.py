# statement forms: use x | write x | free x | seq | let x s | with m y x s | coro k m y x g s | resume k | nur s | spawn m y x s
import random,sys,itertools
sys.setrecursionlimit(10000)
RD={'own','mut','rd','frR'}; WR={'own','mut'}
def ty(s,G,N,M,K,mut):
    """G env, N names spawnable (declared outside innermost nursery) or None, M set of spawn-freezes, K coroutines; returns G' or None. mut=disabled rule"""
    k=s[0]
    if k=='skip': return G
    if k=='seq':
        a=ty(s[1],G,N,M,K,mut); return None if a is None else ty(s[2],a,N,M,K,mut)
    if k=='use': return G if G.get(s[1]) in RD else None
    if k=='write': return G if G.get(s[1]) in WR else None
    if k=='free': return {**G,s[1]:'dead'} if G.get(s[1])=='own' else None
    if k=='let':
        r=ty(s[2],{**G,s[1]:'own'},N,M,K,mut)
        if r is None: return None
        r=dict(r); r.pop(s[1]); return r
    if k in('with','coro'):
        if k=='with': _,m,y,x,b=s
        else: _,kn,m,y,x,g,b=s
        if G.get(x) not in (RD if m=='rd' else WR): return None
        fr='frR' if m=='rd' else 'frM'
        if k=='with':
            G1={**G,x:fr,y:m}; 
        else:
            if ty(g,{y:m},None,frozenset(),{},mut) is None: return None
            G1={**G,x:(G[x] if mut=='coro' else fr),kn:'own'}; K={**K,kn:1}
        r=ty(b,G1,N,M,K,mut)
        if r is None: return None
        r=dict(r); r.pop(y if k=='with' else kn)
        held=r.pop('#'+x,None)            # freeze added by a spawn inside must survive
        r[x]=held if (held and mut!='restore') else G[x]
        if held: r['#'+x]=held
        return r
    if k=='resume': return G if s[1] in K and G.get(s[1]) in WR else None
    if k=='nur':
        inner={a:v for a,v in G.items() if a[0]!='#'}
        r=ty(s[1],inner,set(inner),M,K,mut)
        if r is None: return None
        # restore modes, but moves done by the parent persist
        r2={a:('dead' if r[a]=='dead' else G[a]) for a in inner}
        r2.update({a:v for a,v in G.items() if a[0]=='#'}); return r2
    if k=='spawn':
        _,m,y,x,b=s
        if N is None or x not in G or x in K: return None
        if x not in N and mut!='scope': return None
        if G[x] not in (RD if m=='rd' else WR): return None
        if ty(b,{y:m},None,frozenset(),{},mut) is None: return None
        if mut=='spawnfreeze': return G
        fr='frR' if m=='rd' else 'frM'; return {**G,x:fr,'#'+x:fr}
class Bad(Exception):pass
# state: tags: dict id->(loc,mode,parent,active); alive set; tasks list of (stack tuple, env, parentTask, nurserydepth)
def run(p,limit=4000):
    init=((( ('s',p,()),),),(),frozenset())  # tasks=(stack..), each stack entry ('s',stmt,envtuple)
    st0=(((0,-1,(('s',p,()),)),),(),1); seen=set(); todo=[st0]
    while todo:
        st=todo.pop()
        if st in seen: continue
        seen.add(st)
        if len(seen)>limit: return 'big'
        tasks,tags,nid=st
        for i,(tid,par,stk) in enumerate(tasks):
            if not stk: continue
            top=stk[-1]
            if top[0]=='join' and any(t[1]==(tid,top[1]) and t[2] for t in tasks): continue
            todo.append(step(tasks,dict(tags),nid,i))
    return 'ok'
def anc(T,t):
    r=set()
    while t is not None: r.add(t); t=T[t][2]
    return r
def acc(T,t,w):
    loc,m,p,act=T[t]
    if not act: raise Bad('expired')
    if w and m=='rd': raise Bad('write via rd')
    A=anc(T,t)
    for u,(l,mu,pu,au) in T.items():
        if l==loc and au and u not in A and (w or mu!='rd'): raise Bad('conflict')
def step(tasks,T,nid,i):
    tid,par,stk=tasks[i]; stk=list(stk); top=stk.pop(); new=[]
    if top[0]=='end':
        t=top[1]
        if T[t][3]:
            if any(a and p==t for (_,_,p,a) in T.values()): raise Bad('dangling')
            T[t]=(*T[t][:3],False)
    elif top[0]=='join': pass
    else:
        s,env=top[1],dict(top[2]); k=s[0]; E=top[2]
        if k=='seq': stk+= [('s',s[2],E),('s',s[1],E)]
        elif k=='use': acc(T,env[s[1]],False)
        elif k=='write': acc(T,env[s[1]],True)
        elif k=='free':
            t=env[s[1]]; acc(T,t,True)
            if any(a and p==t for (_,_,p,a) in T.values()): raise Bad('free while borrowed')
            T[t]=(*T[t][:3],False)
        elif k=='let':
            T[nid]=(nid,'own',None,True); stk+=[('end',nid),('s',s[2],E+((s[1],nid),))]; nid+=1
        elif k=='with':
            _,m,y,x,b=s; acc(T,env[x],m=='mut'); T[nid]=(T[env[x]][0],m,env[x],True)
            stk+=[('end',nid),('s',b,E+((y,nid),))]; nid+=1
        elif k=='coro':
            _,kn,m,y,x,g,b=s; acc(T,env[x],m=='mut'); T[nid]=(T[env[x]][0],m,env[x],True); c=nid+1
            T[c]=(c,'own',None,True)
            stk+=[('end',nid),('end',c),('s',b,E+((kn,c),('!'+kn,(g,y,nid))))]; nid+=2
        elif k=='resume':
            acc(T,env[s[1]],True); g,y,t=env['!'+s[1]]; stk.append(('s',g,((y,t),)))
        elif k=='nur':
            stk+=[('join',nid),('s',s[1],E+(('!n',nid),))]; nid+=1
        elif k=='spawn':
            _,m,y,x,b=s; acc(T,env[x],m=='mut'); T[nid]=(T[env[x]][0],m,env[x],True)
            new=[(nid,(tid,env['!n']),(('end',nid),('s',b,((y,nid),))))]; nid+=1
    ts=list(tasks); ts[i]=(tid,par,tuple(stk)); return (tuple(ts+new),tuple(sorted(T.items())),nid)
R=random.Random(int(sys.argv[2])); C=itertools.count()
def gen(d,V,K,nur):
    ops=['use','write','free']
    if d>0: ops+=['seq']*5+['let','with','with','coro','nur','nur']+(['spawn']*4 if nur else [])
    if K: ops+=['resume']*2
    o=R.choice(ops)
    if o in('use','write','free','spawn','with','coro') and not V: o='let' if d>0 else 'skip'
    v=lambda:R.choice(V); m=R.choice(['rd','mut']); f=f'v{next(C)}'
    if o=='skip': return ('skip',)
    if o in('use','write','free'): return (o,v())
    if o=='seq': return (o,gen(d-1,V,K,nur),gen(d-1,V,K,nur))
    if o=='let': return (o,f,gen(d-1,V+[f],K,nur))
    if o=='with': return (o,m,f,v(),gen(d-1,V+[f],K,nur))
    if o=='coro': k=f+'k'; return (o,k,m,f,v(),gen(1,[f],[],False),gen(d-1,V+[k],K+[k],nur))
    if o=='resume': return (o,R.choice(K))
    if o=='nur': return (o,gen(d-1,V,K,True))
    if o=='spawn': return (o,m,f,v(),gen(min(d-1,2),[f],[],False))
mut=sys.argv[1]; n=int(sys.argv[3]); ok=big=bad=sp=co=0; best=None
for _ in range(n):
    p=('let','a',gen(6,['a'],[],False))
    if ty(p,{},None,frozenset(),{},mut) is None: continue
    ok+=1; q=str(p); sp+='spawn' in q; co+='resume' in q
    try: big+= run(p)=='big'
    except Bad as e:
        bad+=1
        if best is None or len(q)<len(str(best[0])): best=(p,str(e))
print(mut,'accepted',ok,'with spawn',sp,'with resume',co,'truncated',big,'BAD',bad,best)
