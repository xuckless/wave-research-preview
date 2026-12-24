#!/usr/bin/env python3
"""dafny_rates.py <log dir> [<log dir of the hinted originals>]
Share of proof obligations discharged, by kind, from `dafny verify --isolate-assertions --log-format text`.
Files that do not resolve (exit 2) are left out. With a second directory, only programs whose original
verifies completely are kept, so every obligation counted is known to be true."""
import re, sys, os, collections
KIND = [("index and range", r"^(index( \d+)? in range|lower bound in range|upper bound within range|lower bound does not exceed|element is in domain|.*in range)"),
        ("division by zero", r"^divisor"), ("overflow, integer range", r"never violates (newtype|subset type) constraints|subset constraints of '(nat|u?int\d*)'|array size is never negative"),
        ("precondition at a call", r"^(the precondition always holds|function precondition)"),
        ("null", r"never null"), ("postcondition", r"^this postcondition"), ("termination", r"terminates|^decreases")]
BODY = not os.environ.get('ALL')   # only code and proofs, not whether contracts are well formed
def load(d):
    out = {}
    for f in (os.listdir(d) if os.path.isdir(d) else [d]):
        t = open(os.path.join(d, f) if os.path.isdir(d) else d, errors="replace").read(); code = t.rsplit("exit ", 1)[-1].strip()
        res = []
        body = "".join(x for x in re.split(r"\n(?=Results for )", t) if re.match(r"Results for .*\(correctness\)", x) or not BODY)
        for b in re.split(r"\n  Assertion batch \d+:", body)[1:]:
            o = re.search(r"Outcome: (\w+)", b); a = re.findall(r"\.dfy\((\d+),(\d+)\): (.*)", b.split("Assertions:")[-1]) if "Assertions:" in b else []
            for ln, col, what in a[:1]: res.append((what.strip(), o.group(1) == "Valid", int(ln)))
        out[f.replace("_no_hints", "").replace(".txt", "")] = (code, res)
    return out
A = load(sys.argv[1]); B = load(sys.argv[2]) if len(sys.argv) > 2 else None
keep = [f for f, (c, r) in A.items() if c in "04" and r and (B is None or (f in B and B[f][0] == "0"))]
SRC = os.environ.get("DAFNY_SRC"); tab = collections.defaultdict(lambda: [0, 0]); full = 0; loops = [0, 0]; noloop = [0, 0]
for f in keep:
    r = A[f][1]; full += A[f][0] == "0"; text = []
    if SRC: text = open(os.path.join(SRC, f + "_no_hints.dfy"), errors="replace").read().split("\n")
    if text:
        w = loops if any(re.search(r"\b(while|for)\b.*", l) and not re.search(r"forall", l) for l in text) else noloop
        w[0] += A[f][0] == "0"; w[1] += 1
    for what, ok, _ in r:
        k = next((k for k, p in KIND if re.search(p, what)), None)
        if k: tab[k][0] += ok; tab[k][1] += 1
print(f"programs {len(keep)}, fully proved {full} ({100*full/len(keep):.0f}%)")
if SRC: print("  with a loop: %d of %d; without: %d of %d" % (*loops, *noloop))
for k, (a, b) in sorted(tab.items(), key=lambda x: -x[1][1]): print(f"  {k:24} {a:5} of {b:5}  {100*a/b:.1f}%")
