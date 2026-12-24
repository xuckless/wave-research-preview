"""Same body, same planted bugs, same inputs, three judges. Run inside the container (see run.sh)."""
import re, subprocess, os, sys, json, concurrent.futures as cf
from cases import C
W = "/tmp/w"; os.makedirs(W, exist_ok=True)
TRIES = 256
HEAD = r'''
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdint.h>
struct account { unsigned long id; long balance; long version; };
'''
DRV = r'''
#define MAX 9223372036854775807L
#define MIN (-MAX - 1)
static unsigned long S_ = 1;
static unsigned long rnd(void) { S_ ^= S_ << 13; S_ ^= S_ >> 7; S_ ^= S_ << 17; return S_ >> 3; }
static long pick(void) { switch (rnd() % 8) { case 0: return MAX; case 1: return MIN; case 2: return 0; case 3: return (long)(S_); default: return (long)(rnd() % 21) - 10; } }
static long pickpos(void) { long p = pick(); return p < 0 ? -(p + 1) : p; }
static long small(void) { return (long)(rnd() % 7) - 3; }
static long *v, *o, n, x, a, b, r; static char *s; static struct account *A, O;
static void sort(long *p, long m) { for (long i = 1; i < m; i++) for (long j = i; j > 0 && p[j-1] > p[j]; j--) { long t = p[j]; p[j] = p[j-1]; p[j-1] = t; } }
static long cnt(long *p, long m, long y) { long c = 0; for (long i = 0; i < m; i++) c += p[i] == y; return c; }
#define FILL(m, extra, g) n = m; v = malloc((n + extra) * 8); for (long i = 0; i < n; i++) v[i] = g(); if (extra) v[n] = 0; x = g();
#define GENV(g) FILL(rnd() % 8, 0, g)
#define GENVN(g) FILL(1 + rnd() % 7, 0, g)
#define GENV1(g) FILL(rnd() % 8, 1, g)
#define GENS n = rnd() % 8; s = malloc(n); for (long i = 0; i < n; i++) s[i] = " a"[rnd() % 3 == 0];
#define GEND n = rnd() % 13; s = malloc(n); for (long i = 0; i < n; i++) s[i] = "0123456789:/"[rnd() % (i > 3 ? 12 : 10)];
#define SETV(...) { long q_[] = {__VA_ARGS__}; n = sizeof q_ / 8; v = malloc((n + EXTRA) * 8); memcpy(v, q_, n * 8); if (EXTRA) v[n] = 0; }
#define SETS(z) { n = strlen(z); s = malloc(n); memcpy(s, z, n); }
#define ALL(k, lo, hi, e) ({ int q_ = 1; for (long k = lo; k < (hi); k++) if (!(e)) { q_ = 0; break; } q_; })
#define ANY(k, lo, hi, e) (!ALL(k, lo, hi, !(e)))
#define SAVE if (v) { o = malloc((n + EXTRA) * 8 + 1); memcpy(o, v, (n + EXTRA) * 8); }
#define FREE free(v); free(o); free(s); v = o = NULL; s = NULL;
'''
def mutants(body):
    mask = re.sub(r"/\*@.*?\*/", lambda m: "\0" * len(m[0]), body, flags=re.S)
    out = []
    def sub(rx, reps):
        for m in re.finditer(rx, mask):
            for rep in (reps(m[0]) if callable(reps) else reps):
                if rep != m[0]: out.append((f"{m[0].strip()} -> {rep.strip() or 'removed'} @{m.start()}", body[:m.start()] + rep + body[m.end():]))
    sub(r"(?<=[\w\]\)] )<(?= )", ["<=", ">"]); sub(r"(?<=[\w\]\)] )>(?= )", [">=", "<"])
    sub(r"<=", ["<"]); sub(r">=", [">"]); sub(r"==", ["!="]); sub(r"&&", ["||"])
    sub(r"(?<= )\+(?= )", ["-"]); sub(r"(?<= )-(?= )", ["+"]); sub(r"-=", ["+="]); sub(r" \* ", [" + "]); sub(r" / ", [" * "])
    sub(r"\+\+", ["+=2 "[:3]] if 0 else ["--"])
    sub(r"(?<![\w'])(0|1|2|10)(?![\w'])", lambda t: [str(int(t) + 1), str(int(t) - 1)] if t != "0" else ["1"])
    sub(r"(?<=\n)[ ]+(?!long|return|if|else|while|for|/)[^\n;{}]+;(?=\n)", ["    ;"])
    sub(r"(?<=\) )(lo|m|t|a) = [^;\n]+;(?=\n)", [";"])
    return out
def sh(cmd, t=60):
    try: p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=t); return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired: return 124, "TIMEOUT"
def bounds(sig, body):
    extra = " + 1" if "\0" in sig else ""
    body = re.sub(r"/\*@.*?\*/", "", body, flags=re.S)
    return re.sub(r"\b([vs])\[([^\]]+)\]", lambda m: f"{m[1]}[IDX({m[2]})]", body)
def wave_src(name, c, body):
    ex1 = name == "insert_sorted"
    b = bounds(c["sig"], body)
    ens = "".join(f'if (!({e})) {{ puts("{k}"); exit(3); }}\n' for k, e in c["wave"])
    outs = []
    for part in c["out"].split(", "):
        if part == "ARR": outs.append('for (long i = 0; i < n; i++) printf("%ld ", v[i]);')
        elif part == "ARR1": outs.append('for (long i = 0; i <= n; i++) printf("%ld ", v[i]);')
        else: outs.append(f'printf("%ld ", (long)({part}));')
    exs = "".join(f'{g} SAVE {c["call"]} if (!({e})) {{ puts("example"); exit(4); }} {ens} FREE\n' for g, e in c["ex"])
    gen = c["gen"] if c["gen"].endswith((";", "}")) else c["gen"] + ";"
    return HEAD + f"#define EXTRA {int(ex1)}\nstatic long LEN_;\n#define IDX(e) ({{ long i_ = (e); if (i_ < 0 || i_ >= LEN_) __builtin_trap(); i_; }})\n" + \
      f"{c['sig']} {b}\n" + DRV + f'''
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
static sigjmp_buf J; static void tr(int q) {{ siglongjmp(J, 1); }}
static void hang(int q) {{ (void)!write(1, "hang\\n", 5); _exit(5); }}
int main(int ac, char **av) {{
  A = malloc(sizeof *A); signal(SIGALRM, hang); alarm(ac > 2 ? 20 : 8);
#define TRAP() signal(SIGILL, tr); signal(SIGSEGV, tr); signal(SIGBUS, tr); signal(SIGFPE, tr); signal(SIGTRAP, tr);
  TRAP()
  if (ac > 1 && av[1][0] == 'o') {{                       /* print every output, for the ground truth */
    for (long i = 0; i < 20000; i++) {{ {gen} LEN_ = n + EXTRA;
      if (sigsetjmp(J, 1)) puts("T"); else {{ {c["call"]} {" ".join(outs)} puts(""); }} FREE }}
    return 0; }}
  if (sigsetjmp(J, 1)) {{ puts("trap"); return 2; }}
#define SETLEN LEN_ = n + EXTRA;
  if (ac > 1 && av[1][0] == 'e') {{ {exs.replace("SAVE", "SAVE SETLEN")} return 0; }}
  for (long i = 0; i < {TRIES}; i++) {{ {gen} SETLEN SAVE {c["call"]} {ens} FREE }}
  return 0; }}
'''
def fc_src(name, c, body, driver):
    d = ""
    if driver:
        gen = c["gen"] if c["gen"].endswith((";", "}")) else c["gen"] + ";"
        d = DRV + f'int main(void) {{ A = malloc(sizeof *A); for (long i = 0; i < {TRIES}; i++) {{ {gen} {c["call"]} v = 0; s = 0; }} return 0; }}\n'
    if driver: body = re.sub(r"/\*@.*?\*/", "", body, flags=re.S)
    return HEAD + f"#define EXTRA {int(name == 'insert_sorted')}\n" + c["pre"] + f"/*@ {c['acsl']} */\n{c['sig']} {body}\n" + d
def wp(name, c, body, tag, loops=True):
    if not loops: body = re.sub(r"/\*@.*?\*/", "", body, flags=re.S)
    p = f"{W}/{tag}.wp.c"; open(p, "w").write(fc_src(name, c, body, False))
    rc, o = sh(f"frama-c -wp -wp-rte -wp-prover alt-ergo,z3 -wp-timeout 3 -wp-cache none -wp-par 1 {p}", 240)
    m = re.search(r"Proved goals:\s+(\d+) / (\d+)", o)
    return (int(m[2]) - int(m[1]), int(m[2]), o) if m else (999, 999, o)
def eacsl(name, c, body, tag):
    # E-ACSL 34 crashed here on the all-pairs form of "sorted", so it gets the neighbours form.
    c = dict(c, acsl=c["acsl"].replace(r"\forall integer i, j; 0 <= i < j < n ==> v[i] <= v[j]", r"\forall integer k; 1 <= k < n ==> v[k-1] <= v[k]")
        .replace(r"\forall integer i, j; 0 <= i < j <= n ==> v[i] <= v[j]", r"\forall integer k; 1 <= k <= n ==> v[k-1] <= v[k]"))
    p = f"{W}/{tag}.ea.c"; open(p, "w").write(fc_src(name, c, body, True))
    rc, o = sh(f"cd {W} && e-acsl-gcc -c --rte=signed-overflow,mem,div,shift --rte-select=f -O {tag}.ea -o {tag}.ea.i {p}", 240)
    if not os.path.exists(f"{W}/{tag}.ea.e-acsl"): return "build", o
    rc, o2 = sh(f"timeout 30 {W}/{tag}.ea.e-acsl", 60)
    return ("ok" if rc == 0 else "hang" if rc == 124 else "caught"), (o + "\n@@RUN rc=%d\n" % rc + o2)
def wave(name, c, body, tag):
    p = f"{W}/{tag}.w.c"; open(p, "w").write(wave_src(name, c, body))
    rc, o = sh(f"gcc -w -O1 -fno-finite-loops -fsanitize=signed-integer-overflow,integer-divide-by-zero,shift -fsanitize-trap=all {p} -o {W}/{tag}.w")
    if rc: return None, o
    t = sh(f"{W}/{tag}.w"); e = sh(f"{W}/{tag}.w e"); tr = sh(f"{W}/{tag}.w o x")
    return dict(tries=t[1].strip().split("\n")[-1] if t[0] else "", ex=e[1].strip().split("\n")[-1] if e[0] else ""), tr[1]
def one(job):
    name, i, desc, body = job; c = C[name]; tag = f"{name}_{i}"
    w, truth = wave(name, c, body, tag)
    if w is None: return dict(f=name, i=i, m=desc, skip="does not compile", log=truth[-300:])
    e, elog = eacsl(name, c, body, tag); bad, tot, wlog = wp(name, c, body, tag)
    return dict(f=name, i=i, m=desc, wave=w, eacsl=e, wp=[bad, tot], truth=hash(truth), hang="hang" in truth, elog=elog[-700:], wlog=wlog[-1500:])
if __name__ == "__main__":
    only = sys.argv[1:]; jobs = []
    for name, c in C.items():
        if only and name not in only: continue
        jobs.append((name, 0, "original", c["body"]))
        if "-b" in os.environ.get("ARGS", ""): continue
        jobs += [(name, i + 1, d, b) for i, (d, b) in enumerate(mutants(c["body"]))]
    print(len(jobs), "jobs", file=sys.stderr)
    with cf.ThreadPoolExecutor(int(os.environ.get('J', 5))) as ex: res = list(ex.map(one, jobs))
    json.dump(res, open(os.environ.get("OUT", "/out/res.json"), "w"), indent=0)
    for r in res:
        if r["i"] == 0 or r.get("skip"): print(r["f"], r["m"], r.get("skip") or (r["wave"], r["eacsl"], r["wp"]))
