#!/usr/bin/env python3
"""Measures which constructs the generators put inside which others, in the programs that the checker accepts.

    python3 tools/cover.py [SEEDS]      # so many programs of each generator, 60 if nothing is said
    python3 tools/cover.py rare [SEEDS] # also names every pair that is missing or in less than one program of a hundred

A pair is a construct and one that stands anywhere inside it, such as a `move` in a `defer` in a loop, which gives three. The
syntax tree is that of `parse.py`. What can be drawn at all is what some accepted program has: one of a generator, or one of
those that people wrote under `tests/` and `examples/`. For types a pair is a type and one that it holds.
"""
import random, re, shutil, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cores, frames, fuzz, holes, loops, parse, shapes, signs, tasks, texts, turns

ROOT = Path(__file__).resolve().parent.parent
GENERATORS = {
    "holes": lambda s: holes.Writer(s).program(), "tasks": lambda s: tasks.Program(s).text, "turns": lambda s: turns.Program(s).text, "signs": lambda s: signs.Program(s).text,
    "fuzz": lambda s: fuzz.Gen(s).program(), "texts": lambda s: texts.Program(s).text, "frames": lambda s: frames.Program(s).text, "loops": lambda s: loops.Program(s).text,
    "cores": lambda s: cores.Program(s).text,
}
# What a word at the head of a tree says by itself, and whether others stand in it.
PLAIN = {"let": "let", "var": "var", "return": "return", "break": "break", "continue": "continue", "fail": "fail", "assert": "assert", "yield": "yield", "try": "try", "await": "await", "box": "box", "copy": "copy", "move": "move", "array": "array", "?": "hole"}
HOLDERS = {"defer", "errdefer"}


class Reader:
    """Gathers the pairs of one file."""

    def __init__(self, items):
        self.pairs, self.types = set(), set()
        self.opens = {i[2][0]: f"{i[1]} fn" for i in items if i[0] == "fn" and i[1] in ("access", "iter")}
        self.kinds = {i[1]: " ".join(filter(None, [i[3], i[4][0]])) for i in items if i[0] == "type"}
        for i in items: self.item(i)

    def item(self, i):
        if i[0] == "fn": self.function(i, f"{i[1] or 'plain'} fn")
        elif i[0] == "impl":
            for f in i[4]: self.function(f, "method")
        elif i[0] == "test": self.see(i[2], ("test",))
        elif i[0] == "type":
            for _, held in i[4][1] if len(i[4]) > 1 else ():
                for t in held if i[4][0] == "enum" else [held]: self.type(t, (self.kinds[i[1]],))

    def function(self, f, word):
        for _, _, t in f[2][2]: self.type(t, ())
        for _, clause, e in f[3]:
            if clause != "changes": self.see(e, (clause,))
        self.see(f[5], (word,))

    def type(self, t, around):
        if t[0] != "type": return self.types.update((a, "function") for a in around)
        head = ".".join(t[1])
        head = self.kinds.get(head, head)
        self.types.update((a, head) for a in around)
        for inner in t[2]:
            if isinstance(inner, tuple): self.type(inner, around + (head,))

    def mark(self, what, around):
        self.pairs.update((a, what) for a in around)

    def called(self, e):
        """What a `with` or `for` opens."""
        while e[0] in ("try", "await", "catch", "box"): e = e[1]
        return self.opens.get(e[1][1]) if e[0] == "call" and e[1][0] == "name" else None

    def see(self, e, around):
        if isinstance(e, list): return [self.see(x, around) for x in e] and None
        if not isinstance(e, tuple) or not e: return
        head, see = e[0], self.see
        def inside(what, *parts):
            self.mark(what, around)
            for p in parts: see(p, around + (what,))
        if head in HOLDERS: return inside(head, e[1])
        if head in PLAIN:
            self.mark(PLAIN[head], around)
            if head in ("let", "var") and isinstance(e[2], tuple): self.type(e[2], ())
            if head in ("let", "var") and isinstance(e[2], list): self.mark("take apart", around)
        if head == "catch" and len(e) == 4: return see(e[1], around) or inside("catch", e[3])
        if head == "catch": self.mark("catch as a value", around)
        elif head == "for":
            what = " ".join(filter(None, [e[1], e[2], "for", "mut" if any(b[0] for b in e[3]) else None]))
            return see(e[4], around) or inside(self.called(e[4]) and "for over an iter fn" or what, e[5])
        elif head == "while": return inside("while condition", e[1]) or inside("while", e[2])
        elif head == "if": return inside("if condition", e[1]) or inside("if", e[2]) or (e[3] and inside("else", e[3]))
        elif head == "with":
            see(e[2], around)
            inside(self.called(e[2]) and "with an access fn" or ("with mut" if any(b[0] for b in e[1]) else "with"), e[3])
            return e[4] and inside("with else", e[4])
        elif head == "match": return see(e[2], around) or inside(f"match {e[1] or ''}".strip(), *[a[1] for a in e[3]])
        elif head == "closure": return inside("closure " + "/".join(sorted({m for m, _ in e[1] if m})) if any(m for m, _ in e[1]) else "closure", e[3])
        elif head == "nursery": return see(e[3], around) or inside("nursery", e[4])
        elif head in ("all", "any"): return inside(head, e[2], e[3])
        elif head == "assign":
            self.mark("discard" if e[2] == ("name", "_") else "assign" if e[1] == "=" else "assign with an operator", around)
            return see(e[2], around) or inside("assigned value", e[3])
        elif head == "index": return see(e[1], around) or inside("index", *[x for x in e[2] if x[0] != "type"])
        elif head == "call":
            built = any(n for n, _, _ in e[2])
            if e[1] == ("name", "spawn"): self.mark("spawn", around)
            see(e[1], around)
            return inside("field" if built else "argument", *[x for _, _, x in e[2]])
        elif head == "str":
            values = parse.text_end(e[1], 0, 1)[1]
            return inside("text", *[parse.Parser(v).expr() for v in values]) if values else None
        elif head in ("and", "or"): return see(e[1], around) or inside("and, or", e[2])
        elif head in ("name", "lit", "num", "chr", "raw"): return
        for x in e[1:]: see(x, around)


def read(source):
    r = Reader(parse.Parser(source).file())
    return r.pairs, r.types


def fine(source, folder):
    """Whether the checks accept it. A trap comes after them."""
    path = folder / f"{random.random()}.wave"
    path.write_text(source)
    out = subprocess.run(["nice", shapes.WAVE, "check", path], capture_output=True, text=True, timeout=120).stdout
    path.unlink()
    return all(c == "E0613" for c in re.findall(r": (E\d+) ", out))


def drawn(name, seeds, folder):
    """How many accepted programs of a generator have each pair, and how many were accepted."""
    if name == "shapes":
        def sources(s):
            _, _, chosen, _, wrong = shapes.accepted(s, folder)
            texts = [t for _, t in shapes.functions(s)]
            return [shapes.HEAD + shapes.Types(s).text + texts[i] for i in chosen]
    else: sources = lambda s: [t for t in [GENERATORS[name](s)] if fine(t, folder)]
    pairs, types, count = Counter(), Counter(), 0
    with ThreadPoolExecutor(shapes.JOBS) as pool:
        for found in pool.map(sources, seeds):
            for source in found:
                a, b = read(source)
                pairs.update(a)
                types.update(b)
                count += 1
    return pairs, types, count


def main():
    rare = "rare" in sys.argv
    number = int(next((a for a in sys.argv[1:] if a.isdigit()), 60))
    folder = Path(tempfile.mkdtemp(prefix="wave-cover-"))
    written = [read(p.read_text()) for d in ("tests/run", "tests/tasks", "examples") for p in (ROOT / d).glob("**/*.wave") if p.stem != "blink"]
    people = Counter(x for a, _ in written for x in a), Counter(x for _, b in written for x in b), len(written)
    # Not from 0 on: some generators go through what they know in the order of their seeds.
    found = {name: drawn(name, range(7000, 7000 + (max(14, number // 4) if name == "shapes" else number)), folder) for name in [*GENERATORS, "shapes"]}
    shutil.rmtree(folder)
    for which, what in ((0, "constructs"), (1, "types")):
        universe = set(people[which]).union(*(f[which] for f in found.values()))
        print(f"\n{len(universe)} pairs of {what} are known to be accepted\n| | programs | pairs | in one of 100 |\n|---|---|---|---|")
        old, new = Counter(), Counter()
        for name, f in found.items():
            often = [p for p, n in f[which].items() if n * 100 >= f[2]]
            print(f"| {name} | {f[2]} | {len(f[which])} | {len(often)} |")
            for all_ in [new] + [old] * (name != "shapes"): all_.update({p: n / f[2] for p, n in f[which].items()})
        for label, all_ in (("all but `shapes`", old), ("all", new)):
            print(f"| {label} | | {len(all_)} | {sum(n >= 0.01 for n in all_.values())} |")
        print(f"| people | {people[2]} | {len(people[which])} | |")
        if rare:
            for title, all_, bound in (("missing", new, 0), ("rare", new, 0.01), ("missing without `shapes`", old, 0)):
                names = sorted(f"{b} in {a}" for a, b in universe if (all_[a, b] == 0 if bound == 0 else 0 < all_[a, b] < bound))
                print(f"{len(names)} {title}: {', '.join(names)}")


if __name__ == "__main__":
    parse.with_room(main)
