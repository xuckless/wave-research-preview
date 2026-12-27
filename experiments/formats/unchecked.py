"""Takes the checks out of C that `wave build` wrote: every `if (UNLIKELY(…))` that only traps. Compared with the same C as
it was, this is what they cost. What it makes is for measuring only.

    python3 experiments/formats/unchecked.py FROM.c TO.c
"""
import re, sys
t = open(sys.argv[1]).read(); out = []; i = n = 0
key = "if (UNLIKELY("
while (j := t.find(key, i)) >= 0:
    k = j + 3; depth = 0
    while True:
        depth += {"(": 1, ")": -1}.get(t[k], 0); k += 1
        if not depth: break
    if re.match(r"\s*(return )?(trap_|wave_trap)", t[k:]):
        inner = t[j + len(key):k - 2]; out.append(t[i:j] + f"if (((void)({inner}), 0))"); n += 1
    else: out.append(t[i:k])
    i = k
open(sys.argv[2], "w").write("".join(out) + t[i:]); print(n, "checks emptied")
