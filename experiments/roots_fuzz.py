#!/usr/bin/env python3
"""Random programs against the hold rule as SPEC.md words it: roots, `from`, closures, match, field
places, temporaries, defer, early return, accessor epilogues, iterators.

  roots_fuzz.py <rule to switch off | none> <seed> <programs>

A program the checker accepts is run on a heap where writing through a reference kills every younger
overlapping reference, and dropping a variable kills all of them. Touching a dead one is a fault.
Written separately from proofs/Roots.lean, which covers fewer constructs."""
import random, sys, collections
RULES = "late_holds no_leave own_leaves closure_first access_from iter_escape defer_free temp_let match_free first_arm fields_apart trust_from place_twice".split()
OFF = "none"

class Bad(Exception): pass       # rejected by the checker
class Fault(Exception): pass     # dead reference touched
class Ret(Exception):
    def __init__(s, v): s.v = v

def ovl(p, q): n = min(len(p), len(q)); return p[:n] == q[:n]

# ---------------------------------------------------------------- the rules
# A root is (variable, field path, mut). Variables are unique numbers; "T" is a temporary.
class Fn:                        # what the checker knows of one function while walking its body
    def __init__(s): s.vars, s.holds, s.blocks = {}, [], []

def perm(c, x, path, mut):
    if x not in c.vars: raise Bad("scope")
    if mut and not c.vars[x]["mut"]: raise Bad("mode")
    for R in c.holds:
        for (y, q, m) in R:
            if y == x and (m or mut):
                if OFF == "fields_apart" and path != q: continue
                if ovl(path, q): raise Bad("held")

def subst(c, R, x):              # x's name goes out of scope
    out = set()
    for (y, p, m) in R:
        if y != x: out.add((y, p, m)); continue
        v = c.vars[x]
        if v["own"]:
            if OFF == "own_leaves": continue
            raise Bad("local leaves")
        if v.get("pinned"): raise Bad("accessor or mut iterator item leaves")
        if OFF == "no_leave": continue
        out |= {(z, q, n and m) for (z, q, n) in v["roots"]}
    return out

def leave_block(c, b, R):        # defers run while the leaving value is held, then names go
    for d in reversed(b["defers"]):
        if OFF != "defer_free": c.holds.append(R)
        stmt(c, d, in_defer=True)
        if OFF != "defer_free": c.holds.pop()
    for x in reversed(b["names"]): R = subst(c, R, x)
    return R

def call_args(c, sig, args):     # returns roots per argument, with holds from evaluation time
    base, per = len(c.holds), [None] * len(args)
    for i, a in enumerate(args):
        if a[0] != "place":
            R, m = expr(c, a)
            if sig[i] and not m: raise Bad("mode")
            per[i] = R if sig[i] else {(x, p, False) for (x, p, _) in R}
            if OFF != "late_holds": c.holds.append(per[i])
    for i, a in enumerate(args):
        if a[0] == "place":
            perm(c, a[1], a[2], sig[i]); per[i] = {(a[1], a[2], sig[i])}
            if OFF != "place_twice": c.holds.append(per[i])
    del c.holds[base:]
    return per

def expr(c, e):                  # -> roots, whether the value is mut
    k = e[0]
    if k == "place": perm(c, e[1], e[2], e[3]); return {(e[1], e[2], e[3])}, e[3]
    if k == "temp": return {("T", (), True)}, True
    if k == "clos":
        base = len(c.holds)
        for (x, p, m) in e[1]: perm(c, x, p, m); c.holds.append({(x, p, m)})
        del c.holds[base:]
        return set(e[1][:1] if OFF == "closure_first" else e[1]), True
    if k == "call":
        s = SIGS[e[1]]; per = call_args(c, s["modes"], e[2])
        R = {(x, p, m and s["mut"]) for i in s["from"] for (x, p, m) in per[i]}
        return R, s["mut"]
    if k == "if":
        A, ma = block(c, e[1]); B, mb = block(c, e[2])
        return (A if OFF == "first_arm" else A | B), ma and mb
    if k == "match": 
        _, x, p, m, l, r, b = e
        perm(c, x, p, m); H = {(x, p, m)}
        if OFF != "match_free": c.holds.append(H)
        R, mm = block(c, b, {l: dict(own=False, mut=m, roots=H), r: dict(own=False, mut=m, roots=H)})
        if OFF != "match_free": c.holds.pop()
        return R, mm

def block(c, b, names=None):
    names = names or {}
    fr = dict(names=list(names), defers=[]); base = len(c.holds)
    c.vars.update(names); c.blocks.append(fr)
    for s in b[1]: stmt(c, s)
    R, m = expr(c, b[2]) if b[2] else (set(), False)
    if any(x == "T" for x, _, _ in R): raise Bad("temporary leaves")
    hs = c.holds[base:]; del c.holds[base:]
    R = leave_block_holding(c, fr, R, hs)
    c.blocks.pop(); return R, m

def leave_block_holding(c, fr, R, hs):   # `let` holds last to the end of the block, defers included
    c.holds += hs; R = leave_block(c, fr, R); del c.holds[len(c.holds) - len(hs):]
    return R

def stmt(c, s, in_defer=False):
    k, fr = s[0], c.blocks[-1]
    if k == "own": c.vars[s[1]] = dict(own=True, mut=True); fr["names"].append(s[1])
    elif k == "use": perm(c, s[1], s[2], s[3])
    elif k == "do": expr(c, s[1])
    elif k == "let":
        R, m = expr(c, s[2])
        if any(x == "T" for x, _, _ in R) and OFF != "temp_let": raise Bad("let holds a temporary")
        R = {r for r in R if r[0] != "T"}
        c.vars[s[1]] = dict(own=False, mut=m, roots=R); fr["names"].append(s[1]); c.holds.append(R)
    elif k == "defer": fr["defers"].append(s[1])
    elif k == "return":
        R, m = expr(c, s[1]) if s[1] else (set(), False)
        if any(x == "T" for x, _, _ in R): raise Bad("return holds a temporary")
        if s[1] and SIGS[c.f]["mut"] and not m: raise Bad("mode")
        for b in reversed(c.blocks): R = leave_block(c, b, R)
        leaves(c, R)
    elif k in ("with", "for"):
        _, x, g, args, body = s
        sg = SIGS[g]; per = call_args(c, sg["modes"], args)
        H = set().union(*per) if OFF != "access_from" else set().union(*[per[i] for i in sg["from"]])
        R = {(y, p, m and sg["mut"]) for i in sg["from"] for (y, p, m) in per[i]}
        pinned = k == "with" or (any(sg["modes"]) and OFF != "iter_escape")
        c.holds.append(H)
        block(c, ("block", body, None), {x: dict(own=False, mut=sg["mut"], roots=R, pinned=pinned)})
        c.holds.pop()

def leaves(c, R):
    for (x, p, m) in R:
        if x == "T" or (OFF != "trust_from" and c.params.index(x) not in SIGS[c.f]["from"]): raise Bad("not in from")

def check_fn(f):
    c = Fn(); c.f, c.params = f, FNS[f]["params"]
    c.vars = {x: dict(own=False, mut=m, roots=set()) for x, m in zip(c.params, SIGS[f]["modes"])}
    R, m = block(c, FNS[f]["body"])
    if FNS[f]["body"][2]:
        if SIGS[f]["mut"] and not m: raise Bad("mode")
        leaves(c, R)

# ---------------------------------------------------------------- running
class Ref:
    __slots__ = "obj path stamp alive".split()
class Heap:
    def __init__(s, rng): s.reg, s.n, s.rng, s.fuel = collections.defaultdict(list), 0, rng, 40
    def ref(s, obj, path):
        r = Ref(); s.n += 1; r.obj, r.path, r.stamp, r.alive = obj, path, s.n, True; s.reg[obj].append(r); return r
    def fresh(s): s.n += 1; return [(s.ref(s.n, ()), True)]
    def drop(s, v):
        for r in s.reg.pop(v[0][0].obj, []): r.alive = False
    def look(s, v):
        for r, _ in v:
            if not r.alive: raise Fault()
    def take(s, v, path, mut):
        if len(v) > 32 or s.n > 5000: raise TimeoutError
        s.look(v)
        if mut:                  # taking a mut reference is a write through its source
            for r, m in v:
                if m:
                    for q in s.reg[r.obj]:
                        if q.stamp > r.stamp and ovl(q.path, r.path + path): q.alive = False
        return [(s.ref(r.obj, r.path + path), m and mut) for r, m in v]
    def write(s, v): s.take(v, (), True)

def ev(h, E, e, tmp):
    k = e[0]
    if k == "place": return h.take(E[e[1]], e[2], e[3])
    if k == "temp": t = h.fresh(); tmp.append(t); return h.take(t, (), True)
    if k == "clos": return [y for (x, p, m) in e[1] for y in h.take(E[x], p, m)]
    if k == "call": return run_fn(h, e[1], args_of(h, E, e[1], e[2], tmp))
    if k == "if": return run_block(h, E, e[1] if h.rng.random() < .5 else e[2])
    if k == "match":
        _, x, p, m, l, r, b = e
        return run_block(h, {**E, l: h.take(E[x], p + (0,), m), r: h.take(E[x], p + (1,), m)}, b)

def args_of(h, E, f, args, tmp):
    vs = [None if a[0] == "place" else ev(h, E, a, tmp) for a in args]
    ms = SIGS[f]["modes"]
    return [h.take(E[a[1]], a[2], m) if a[0] == "place" else h.take(v, (), m) for a, v, m in zip(args, vs, ms)]

def run_fn(h, f, vs):
    h.fuel -= 1
    if h.fuel < 0: raise TimeoutError
    try: v = run_block(h, dict(zip(FNS[f]["params"], vs)), FNS[f]["body"])
    except Ret as r: v = r.v
    h.look(v); return v

def run_block(h, E, b):
    E, owned, defers = dict(E), [], []
    def leave():
        for d in reversed(defers): run_stmt(h, E, d, owned, defers)
        for o in reversed(owned): h.drop(o)
    try:
        for s in b[1]: run_stmt(h, E, s, owned, defers)
        tmp = []; v = ev(h, E, b[2], tmp) if b[2] else []
        for t in tmp: h.drop(t)
    except Ret as r: leave(); raise
    leave(); return v

def run_stmt(h, E, s, owned, defers):
    k, tmp = s[0], []
    try:
        if k == "own": E[s[1]] = h.fresh(); owned.append(E[s[1]])
        elif k == "use": v = h.take(E[s[1]], s[2], s[3]); h.write(v) if s[3] else h.look(v)
        elif k == "do": h.look(ev(h, E, s[1], tmp))
        elif k == "let": E[s[1]] = ev(h, E, s[2], tmp)
        elif k == "defer": defers.append(s[1])
        elif k == "return": raise Ret(ev(h, E, s[1], tmp) if s[1] else [])
        else:
            _, x, g, args, body = s
            vs, sg = args_of(h, E, g, args, tmp), SIGS[g]
            touch = lambda: [h.write(v) for v in vs]          # epilogue, next step, or the iterator's defers
            try:
                for _ in range(1 if k == "with" else h.rng.randrange(4)):
                    item = [y for i in sg["from"] for y in h.take(vs[i], (h.rng.randrange(2),) if k == "for" else (), sg["mut"])]
                    run_block(h, {**E, x: item}, ("block", body, None))
                    if k == "for": touch()
            finally: touch()
    finally:
        for t in tmp: h.drop(t)

# ---------------------------------------------------------------- random programs
class Gen:
    def __init__(s, rng): s.r, s.n = rng, 0
    def new(s): s.n += 1; return s.n
    def path(s): return () if s.r.random() < .65 else (s.r.randrange(2),)
    def place(s, V, m): return ("place", s.r.choice(V), s.path(), m)
    def expr(s, V, d, m, f):
        r = s.r.random()
        if d <= 0 or r < .3: return s.place(V, m)
        if r < .36: return ("temp",)
        if r < .46: return ("clos", [(s.r.choice(V), s.path(), s.r.random() < .5) for _ in range(s.r.randint(1, 2))])
        if r < .72:
            g = [i for i, q in enumerate(SIGS) if q["kind"] == "fn" and i <= f and q["from"] and (q["mut"] or not m)]
            if g: g = s.r.choice(g); return ("call", g, s.args(V, d - 1, g, f))
            return s.place(V, m)
        if r < .86: return ("if", s.block(V, d - 1, m, f), s.block(V, d - 1, m, f))
        l, q = s.new(), s.new()
        return ("match", s.r.choice(V), s.path(), m, l, q, s.block(V + [l, q, l, q], d - 1, m, f))
    def args(s, V, d, g, f):
        return [s.place(V, m) if s.r.random() < .6 else s.expr(V, d, m, f) for m in SIGS[g]["modes"]]
    def block(s, V, d, m, f, val=True):
        V, out = list(V), []
        for _ in range(s.r.choice((0, 1, 1, 2, 3))): out += s.stmt(V, d, f)
        return ("block", out, s.expr(V, d, m, f) if val else None)
    def stmt(s, V, d, f):
        r = s.r.random()
        if r < .2: x = s.new(); V.append(x); return [("own", x)]
        if r < .45: return [("use", s.r.choice(V), s.path(), s.r.random() < .5)]
        if r < .65: e = s.expr(V, d, s.r.random() < .5, f); x = s.new(); V += [x, x]; return [("let", x, e)]
        if r < .72: return [("defer", ("use", s.r.choice(V), s.path(), s.r.random() < .6))]
        if r < .80 and d > 0: return [("do", s.expr(V, d, s.r.random() < .5, f))]
        if r < .86: return [("return", s.expr(V, d - 1, SIGS[f]["mut"], f) if SIGS[f]["from"] else None)]
        if d > 0:
            k = s.r.choice(("with", "for"))
            g = [i for i, q in enumerate(SIGS) if q["kind"] == k]
            if g:
                g = s.r.choice(g); x = s.new()
                return [(k, x, g, s.args(V, d - 1, g, f), s.block(V + [x, x], d - 1, False, f, False)[1])]
        return []

def program(rng):
    """Signatures first, then bodies; keep only bodies the checker accepts, falling back to a trivial one."""
    global SIGS, FNS
    SIGS, FNS = [], []
    for kind in ("fn", "fn", "with", "for", "main"):
        n = 0 if kind == "main" else rng.randint(1, 2)
        modes = [rng.random() < .5 for _ in range(n)]
        frm = sorted(rng.sample(range(n), rng.randint(1, n))) if n else []
        SIGS.append(dict(kind=kind, modes=modes, **{"from": frm}, mut=bool(n) and all(modes[i] for i in frm) and rng.random() < .7))
        FNS.append(None)
    g, seen = Gen(rng), collections.Counter()
    for f in (0, 1, 4):
        ps = [g.new() for _ in SIGS[f]["modes"]]
        ok = False
        for _ in range(30):
            V = list(ps); pre = []
            if f == 4: a, b = g.new(), g.new(); V, pre = [a, b], [("own", a), ("own", b)]
            b = g.block(V, 3 if f == 4 else 2, SIGS[f]["mut"], f, bool(SIGS[f]["from"]))
            FNS[f] = dict(params=ps, body=("block", pre + b[1], b[2]))
            seen["tried"] += 1
            try: check_fn(f); ok = True; break
            except Bad: pass
        if not ok: return None, seen
    return True, seen

def main():
    global OFF
    OFF, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); assert OFF == "none" or OFF in RULES, RULES
    tot = collections.Counter(); kinds = collections.Counter(); first = None
    for i in range(n):
        rng = random.Random(seed * 10_000_019 + i)
        ok, seen = program(rng); tot += seen
        if not ok: continue
        tot["programs"] += 1; t = repr(FNS)
        for k in "call if match clos temp let defer return with for".split(): kinds[k] += f"('{k}'" in t
        for run in range(4):
            tot["runs"] += 1
            try: run_fn(Heap(random.Random(i * 7 + run)), 4, [])
            except TimeoutError: tot["out of fuel"] += 1
            except Fault:
                tot["faulty programs"] += 1
                if first is None or len(t) < len(first): first = t; keep = (list(SIGS), list(FNS))
                break
    print(f"off={OFF} seed={seed}", dict(tot), "faulty:", tot["faulty programs"])
    if OFF == "none": print("  programs containing:", dict(kinds))
    if first:
        S, F = keep
        for s, f in zip(S, F):
            if f: print("  ", s, f)

if __name__ == "__main__": main()
