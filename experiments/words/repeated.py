#!/usr/bin/env python3
"""repeated.py [ROWS]: sequences of tokens that come again and again, whoever wrote them.

Names that a program makes up itself become `x`, and numbers and texts `0` and `""`. The names of the library stay. A sequence
counts only where no longer one was taken before, and what a pattern in `count.py` already covers shows up here as well."""
import collections, re, sys

from source import ROOT, files

LONGEST, FEWEST = 24, 25


def known():
    """Names that mean the same in every program: those of functions, types and modules of the library."""
    heads = (ROOT / "src/std.wave").read_text() + "".join(p.read_text() for p in sorted((ROOT / "src/std").glob("*.wave")))
    return set(re.findall(r"^\s*(?:pub )?(?:access |iter |extern )?fn (\w+)", heads, re.M)) | set(re.findall(r"^\s*interface (\w+)", heads, re.M)) | set(
        "some none ok err len push copy i64 u8 u32 u64 f64 str string vec option result slice alloc suspend io _".split())


def shape(t, names):
    if t.kind == "name": return t.text if t.text in names else "x"
    return {"num": "0", "str": '""', "raw": '""', "chr": "'c'"}.get(t.kind, t.text)


def main(rows):
    names, all_of = known(), files()
    lines = [[shape(t, names) for t in f.t] for f in all_of]
    taken, found = [bytearray(len(l)) for l in lines], []
    for size in range(LONGEST, 3, -1):
        places = collections.defaultdict(list)
        for k, l in enumerate(lines):
            for i in range(len(l) - size + 1):
                if not any(taken[k][i:i + size]): places[tuple(l[i:i + size])].append((k, i))
        for seq, ps in sorted(places.items(), key=lambda e: -len(e[1])):
            if len(ps) < FEWEST: break
            if len({s for s in seq if s not in "x0,()"}) < 2: continue
            free, last = [], (-1, 0)
            for k, i in ps:
                if (k != last[0] or i >= last[1] + size) and not any(taken[k][i:i + size]): free.append((k, i)); last = (k, i)
            if len(free) < FEWEST: continue
            for k, i in free: taken[k][i:i + size] = b"\1" * size
            found.append((len(free) * size, len(free), " ".join(seq), free))
    print(f"{'tokens':>7} {'times':>6} {'files':>6}  sequence")
    for whole, n, seq, ps in sorted(found, key=lambda e: -e[0])[:rows]:
        k, i = ps[len(ps) // 2]
        print(f"{whole:7} {n:6} {len({k for k, _ in ps}):6}  {seq}\n{'':23}{all_of[k].path}:{all_of[k].line(i)}")


main(int(sys.argv[1]) if len(sys.argv) > 1 else 60)
