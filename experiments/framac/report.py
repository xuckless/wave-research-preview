"""Turn the raw results into the table. A planted bug is real if 20,000 inputs show a different output
or a trap; otherwise it counts as harmless. Deleting a `return` is left out: the language would not
compile it. WP reports a certain overflow as `guaranteed RTE`, outside its proof count."""
import re, json, sys, collections as K
R = [r for p in sys.argv[1:] for r in json.load(open(p))]
base = {r["f"]: r for r in R if r["i"] == 0}; t = K.defaultdict(K.Counter); rows = []; dyn = []
for r in R:
    if r["i"] == 0 or r.get("skip") or re.match(r"return .*removed|return .*-> ;", r["m"]): continue
    b = base[r["f"]]; real = r["truth"] != b["truth"]
    j = dict(contracts=bool(r["wave"]["tries"]), examples=bool(r["wave"]["ex"]), eacsl=r["eacsl"] != "ok", wp=r["wp"][0] > b["wp"][0] or "guaranteed RTE" in r["wlog"])
    j["wave"] = j["contracts"] or j["examples"]
    k = "real" if real else "harmless"; t[k]["n"] += 1; t[r["f"], k]["n"] += 1
    for x, y in j.items(): t[k][x] += y; t[r["f"], k][x] += y
    rows.append((r["f"], r["m"], k, j, r["wave"], r["eacsl"], r["wp"]))
cols = ["n", "contracts", "examples", "wave", "eacsl", "wp"]
print(f"{'':16}{'':10}" + "".join(f"{c:>10}" for c in cols))
for k in ("real", "harmless"): print(f"{'ALL':16}{k:10}" + "".join(f"{t[k][c]:>10}" for c in cols))
for f in base:
    for k in ("real", "harmless"):
        if t[f, k]["n"]: print(f"{f:16}{k:10}" + "".join(f"{t[f, k][c]:>10}" for c in cols))
if "-v" in sys.argv or 1:
    print("\nreal bugs that contracts (same inputs) and E-ACSL disagree on, or that WP or Wave misses")
    for f, m, k, j, w, e, p in rows:
        if k == "real" and (not j["wp"] or not j["wave"] or j["contracts"] != j["eacsl"]): print(f"  {f:15}{m[:52]:54} wave={w['tries'] or '-'}/{w['ex'] or '-'} eacsl={e} wp_unproved={p[0]}")
    print("\nharmless changes that WP rejects:"); 
    for f, m, k, j, w, e, p in rows:
        if k == "harmless": print(f"  {f:15}{m[:52]:54} wave={w['tries'] or '-'}/{w['ex'] or '-'} eacsl={e} wp_unproved={p[0]}")
