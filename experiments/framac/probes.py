"""Four questions beside the planted bugs. Run inside the container."""
import re, os
import copy, sys, concurrent.futures as cf
from bench import *
J = []
def job(kind, name, c, body, **k): J.append((kind, name, c, body, k))
# 1. the overflow bugs already in the spec's own functions: no size limit in the precondition
for n, cut in (("sum", r" requires \forall integer k; 0 <= k < n ==> -1000000 <= v[k] <= 1000000;"), ("number", None)):
    c = copy.deepcopy(C[n])
    if n == "sum": c["acsl"] = c["acsl"].replace(cut, ""); c["gen"] = "GENV(pick)"; c["body"] = re.sub(r"loop invariant -i.*?;", "", c["body"])
    else: c["acsl"] = c["acsl"].replace("n <= 12", "n <= 40"); c["gen"] = "n = rnd() % 40; s = malloc(n); for (long i = 0; i < n; i++) s[i] = '0' + rnd() % 10;"; c["body"] = re.sub(r"loop invariant t < pow10.*?;|/\*@ assert.*?\*/", "", c["body"])
    job("missing precondition", n, c, c["body"])
# 2. a change the contract does not mention
c = C["withdraw"]; job("unmentioned change", "withdraw", c, "{\n  a->balance -= amount;\n  a->version = 0;\n}")
c = C["has"]; job("unmentioned change", "has", c, c["body"].replace("  return 0;", "  if (n > 0) v[0] = v[0];\n  return 0;"))
# 3. no loop hints
for n, c in C.items():
    if "loop" in c["body"]: job("no loop hints", n, c, c["body"], loops=False)
def run(j):
    kind, n, c, b, k = j; tag = kind.replace(" ", "_") + n; bad, tot, log = wp(n, c, b, tag, k.get("loops", True))
    if kind == "no loop hints": return kind, n, f"WP proves {tot - bad} of {tot}"
    w, _ = wave(n, c, b, tag); e, el = eacsl(n, c, b, tag); return kind, n, w, e, f"WP unproved {bad} of {tot}"
def cost():
    out = []
    for n, big in (("lower_bound", "n = 1000; v = malloc(8000); for (long i = 0; i < n; i++) v[i] = i * 3; x = 1500;"), ("sum", "n = 1000; v = malloc(8000); for (long i = 0; i < n; i++) v[i] = i;"), ("clamp", "x = 5; a = 0; b = 3;")):
        c = C[n]; reps = 1000000 if n != "sum" else 100000; er = 2000 if n != "clamp" else 200000; call = c["call"]
        T = "#include <time.h>\nstatic double now(void){return clock()*(1e9/CLOCKS_PER_SEC);}\n"
        def ens(kinds): return "".join(f"if (!({e})) abort();" for k, e in c["wave"] if k in kinds)
        fcall = "__attribute__((noinline,noipa)) "
        def prog(body, idx, checks, r, rq=""):
            return HEAD + f"#define EXTRA 0\nstatic long LEN_ = 1000;\n#define IDX(e) {idx}\nlong *volatile sink_;\n{fcall}{c['sig']} {body}\n" + DRV + T + f'int main(void) {{ {big} double t = now(); for (long q = 0; q < {r}; q++) {{ __asm__ volatile("" : "+r"(v) :: "memory"); {rq} {call} __asm__ volatile("" :: "r"(r) : "memory"); {checks} }} printf("%.1f", (now() - t) / {r}); }}\n'
        pre = {"lower_bound": ("", "if (!ALL(k, 1, n, v[k-1] <= v[k])) abort();"), "sum": ("", ""), "clamp": ("if (a > b) abort();",) * 2}[n]
        plain = re.sub(r"/\*@.*?\*/", "", c["body"], flags=re.S); chk = bounds("", c["body"]); ck = "({ long i_ = (e); if (i_ < 0 || i_ >= LEN_) __builtin_trap(); i_; })"
        res = [n]
        for lab, src, fl in (("C", prog(plain, "(e)", "", reps), ""), ("release", prog(chk, ck, ens(["plain"]), reps, pre[0]), "S"), ("audit", prog(chk, ck, ens(["plain", "audit"]), reps // 100, pre[1]), "S")):
            open(f"{W}/k.c", "w").write(src); sh(f"gcc -w -O2 {'-fsanitize=signed-integer-overflow,shift -fsanitize-trap=all' if fl else ''} {W}/k.c -o {W}/k"); res.append((lab, min(float(sh(f'{W}/k')[1] or 'nan') for _ in range(5))))
        cc = dict(c, gen=big); src = fc_src(n, cc, c["body"], True).split("int main")[0].replace(HEAD, HEAD + "")
        src += T + f'int main(void) {{ {big} double t = now(); for (long q = 0; q < {er}; q++) {{ {call} }} printf("NS %.1f", (now() - t) / {er}); return 0; }}\n'
        src = src.replace(r"\forall integer i, j; 0 <= i < j < n ==> v[i] <= v[j]", r"\forall integer k; 1 <= k < n ==> v[k-1] <= v[k]")
        open(f"{W}/ke.c", "w").write(src); BL = sh(f"cd {W} && rm -f ke.e-acsl; e-acsl-gcc -c -e '-O2' --rte=signed-overflow,mem,div,shift --rte-select=f -O ke -o ke.i ke.c", 200)
        if not os.path.exists(f"{W}/ke.e-acsl"): print([l for l in BL[1].split("\n") if "rror" in l][:6])
        res.append(("e-acsl", re.findall(r"NS ([\d.]+)", " ".join(sh(f"{W}/ke.e-acsl")[1] for _ in range(3))))); out.append(res)
    return out
def wide():
    """The exact clause for saturating_add, once contract arithmetic is done in 128 bits."""
    c = copy.deepcopy(C["saturating_add"]); W128 = "((__int128)a + b)"
    c["wave"] = [("plain", f"r == ({W128} > MAX ? MAX : {W128} < MIN ? MIN : {W128})")]; miss = n = bad = 0
    o, t0 = wave("saturating_add", c, c["body"], "wd0")
    for i, (d, b) in enumerate(mutants(c["body"])):
        w, t = wave("saturating_add", c, b, f"wd{i+1}")
        if w and t != t0: n += 1; miss += not w["tries"]
        elif w: bad += bool(w["tries"])
    return f"exact clause: original {o['tries'] or 'ok'}, misses {miss} of {n} real bugs, rejects {bad} harmless changes"
if __name__ == "__main__":
    if "wide" in sys.argv: print(wide()); sys.exit()
    if "cost" in sys.argv: [print(r) for r in cost()]
    else:
        with cf.ThreadPoolExecutor(6) as ex: [print(r) for r in ex.map(run, J)]
