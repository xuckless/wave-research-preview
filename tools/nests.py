#!/usr/bin/env python3
"""Random types that hold themselves in odd ways. Values of them are made, copied, partly taken apart and dropped, under the
sanitizers for addresses and leaks and then as shipped. For whoever changes `wave_drop_deep` in src/runtime.h or how
src/emit/types.rs finds what hangs in a block, since the way back lies in the blocks that are freed.

    cargo build && python3 tools/nests.py [SECONDS] [SEED]    `nests.py mistakes` puts mistakes into the runtime
"""
import random, re, shutil, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cache, verdict
from shapes import JOBS, WAVE, told

# The type of a field, how it begins, what is done with each `x` of a few, and how it ends. `@` is the field, `%` another type.
HOLDS = [
    ("option[box[%]]", "let @: option[box[%]] = if few(mut r, fuel) > 0 { some(box (make_%(mut r, mut fuel))) } else { none }", "", ""),
    ("option[dyn[weight]]", "let @: option[dyn[weight]] = if few(mut r, fuel) > 0 { some(dyn[weight](make_%(mut r, mut fuel))) } else { none }", "", ""),
    ("vec[%]", "var @ = vec.new[%]()", "push(mut @, move x)", "if len(@) > 1 and coin(mut r, 3) == 0 { _ = pop(mut @) }"),
    ("vec[vec[%]]", "var @ = vec.new[vec[%]]()", "push(mut @, [move x])", "if coin(mut r, 3) == 0 { push(mut @, []) }"),
    ("option[box[vec[%]]]", "var in_@ = vec.new[%]()", "push(mut in_@, move x)", "let @: option[box[vec[%]]] = if coin(mut r, 3) == 0 { none } else { some(box (move in_@)) }"),
    ("option[vec[%]]", "var in_@ = vec.new[%]()", "push(mut in_@, move x)", "let @: option[vec[%]] = if coin(mut r, 3) == 0 { none } else { some(move in_@) }"),
    ("map[string, %]", "var @ = map.new[string, %]()", 'insert(mut @, "the key {i} is long enough for a block", move x)', 'if coin(mut r, 2) == 0 { _ = remove(mut @, "the key 0 is long enough for a block") }'),
    ("map[i64, %]", "var @ = map.new[i64, %]()", "insert(mut @, i * 7, move x)", ""),
    ("pool[%]", "var @ = pool.new[%]()\nlet gone_@ = if few(mut r, fuel) > 0 { some(add(mut @, make_%(mut r, mut fuel))) } else { none }", "_ = add(mut @, move x)", "match gone_@ {\n    some(h) => { _ = remove(mut @, h) },\n    none => {},\n}"),
    ("ringbuf[%]", "var @ = ringbuf.new[%](coin(mut r, 3) + 3)", "if coin(mut r, 2) == 0 { push_front(mut @, move x) } else { push_back(mut @, move x) }", "if len(@) > 1 and coin(mut r, 2) == 0 { _ = pop_front(mut @) }"),
    ("buf[%]", "var @ = buf.new[%](3)", "push(mut @, move x)", ""),
    ("string", 'let @ = "a text {coin(mut r, 99)} which lies on the heap"', "", ""), ("u8", "let @: u8 = trunc[u8](coin(mut r, 250))", "", ""), ("i64", "let @ = coin(mut r, 1000)", "", ""),
]
# The same where `%` lies in the value itself, so it can only be a type that comes later.
WITHIN = [
    ("%", "let @ = make_%(mut r, mut fuel)", "", ""), ("array[%, 2]", "let @: array[%, 2] = [make_%(mut r, mut fuel), make_%(mut r, mut fuel)]", "", ""),
    ("option[%]", "let @: option[%] = if coin(mut r, 2) == 0 { some(make_%(mut r, mut fuel)) } else { none }", "", ""),
]
HEAD = """import term

interface weight { fn weigh(w: self) -> i64 needs {} }

fn coin(r: mut i64, n: i64) -> i64 needs {} {
    r = (r *% 1103515245 +% 12345) & 0x7fffffff
    (r >> 8) % n
}
fn few(r: mut i64, fuel: i64) -> i64 needs {} { if fuel <= 0 { 0 } else { coin(mut r, 4) } }
fn gone(_x: move t0) needs {} {}

"""
# How many parts a value may have goes with the seed. The one that is written over is dropped as well.
MAIN = """pub fn main(args: vec[string]) needs { alloc, io.term } {
    var made = 0
    for seed in 0..unwrap_or(parse_i64(args[1]), 1) {
        var r = seed * 7919 + 1
        let most = [3, 30, 400, 2500][seed % 4]
        var fuel = most
        var v = make_t0(mut r, mut fuel)
        COPIED
        var again = 40
        v = make_t0(mut r, mut again)
        gone(move v)
        made += most - fuel
    }
    term.print("{made}")
}
"""


def field(r, i, count, name):
    """The type of a field of `t{i}`, and the lines that make one."""
    row = r.choice(HOLDS + WITHIN * (i + 1 < count))
    other = f"t{r.randrange(i + 1, count) if row in WITHIN else r.randrange(count)}"
    kind, begins, put, ends = (s.replace("%", other).replace("@", name) for s in row)
    each = f"for i in 0..few(mut r, fuel) {{\n    _ = i\n    let x = make_{other}(mut r, mut fuel)\n    {put}\n}}" if put else ""
    return kind, [l for part in (begins, each, ends) if part for l in part.split("\n")]


def fields(r, i, count, most):
    return [field(r, i, count, f"f{k}") for k in range(r.randint(1, most))]


def given(fs): return [f"f{k}" if t in ("i64", "u8") else f"move f{k}" for k, (t, _) in enumerate(fs)]


def indented(lines, by): return "".join(f"{' ' * by}{l}\n" for l in lines)


def program(seed):
    r = random.Random(seed)
    count, out = r.randint(1, 4), HEAD
    for i in range(count):
        make = f"fn make_t{i}(r: mut i64, fuel: mut i64) -> t{i} needs {{ alloc }} {{\n    fuel -= 1\n"
        if r.random() < 0.5:
            fs = fields(r, i, count, 5)
            out += f"type t{i} = struct {{ {', '.join(f'f{k}: {t}' for k, (t, _) in enumerate(fs))} }}\n{make}"
            out += indented([l for _, lines in fs for l in lines], 4) + f"    t{i}({', '.join(f'f{k}: {g}' for k, g in enumerate(given(fs)))})\n}}\n"
        else:
            variants = [fields(r, i, count, 3) for _ in range(r.randint(1, 4))]
            out += f"type t{i} = enum {{ nil{i}, {', '.join(f'v{i}x{j}({", ".join(t for t, _ in fs)})' for j, fs in enumerate(variants))} }}\n{make}"
            out += f"    let which = coin(mut r, {4 * len(variants) + 1})\n"
            for j, fs in enumerate(variants):
                out += f"    if which < {4 * len(variants)} and which % {len(variants)} == {j} {{\n" + indented([l for _, lines in fs for l in lines] + [f"return v{i}x{j}({', '.join(given(fs))})"], 8) + "    }\n"
            out += f"    nil{i}\n}}\n"
        out += f"impl weight for t{i} {{\n    fn weigh(_w: t{i}) -> i64 needs {{}} {{ {i} }}\n}}\n\n"
    return out + MAIN.replace("        COPIED\n", "        gone(copy v)\n" if r.random() < 0.6 else "")


# The checks that a program made to be checked has, and what is shipped. With how many values each runs.
BUILDS = [(["-O1", "-g", "-DWAVE_CHECKED", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"], 60), (["-O3"], 200)]
FLAGS = ["-std=gnu11", "-w", "-fno-strict-aliasing", "-fno-finite-loops", "-fbracket-depth=65536"]


def one(seed, folder, spoil=lambda c: c):
    """How much was tried, and what went wrong."""
    source, c, out = (folder / f"{seed}{end}" for end in (".wave", ".c", ""))
    source.write_text(program(seed))
    code, said, err = told([WAVE, "build", source, "-o", c])
    if code: return Counter(), f"{source}: is not built: {said[:600]} {err[:600]}"
    c.write_text(spoil(c.read_text()))
    for how, values in BUILDS:
        code, _, err = told(["clang", *FLAGS, *how, c, "-lm", "-o", out])
        if code: return Counter(), f"{c}: Clang refuses it: {err[:800]}"
        code, said, err = told([out, str(values)])
        if code or err: return Counter(), f"{source}: {how[0]} with {values} values ends with {code}: {err[:1200]}"
        made = int(said) if how is BUILDS[0][0] else made
    for f in source, c, out: f.unlink()
    return Counter(programs=1, parts=made), ""


def search(seconds, first, folder, enough=5, **how):
    end, seed, done, wrong = time.time() + seconds, first, Counter(), []
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < enough:
            for found, text in pool.map(lambda s: one(s, folder, **how), range(seed, seed + 2 * JOBS)):
                done += found
                wrong += [text] if text else []
            seed += 2 * JOBS
    return done, wrong


# What is written in place of what in the C.
MISTAKES = [
    ("a ring is not moved to its start", "if ((R)->first) memmove", "if (0) memmove"),
    ("the way back is written into a word that is not free", "(uint64_t)(at > 2 ? 0 : at)", "(uint64_t)(at > 1 ? 0 : at)"),
    ("a block is freed though more rows are in it", "if (last && in != own &&", "if (in != own &&"),
    ("a block that takes the place of another does not say how long it is", "if (kind->words != BOX_ROW) row_end[-1] = says;", ""),
    ("a block is freed with another size", "bytes * (size_t)(row_end[-1] >> 2)", "bytes * (size_t)(row_end[-1] >> 3)"),
]


def spoiled(old, new):
    def spoil(c):
        assert old in c, f"nothing says any more: {old}"
        return c.replace(old, new)
    return spoil


def mistakes(folder):
    missed = []
    for what, old, new in MISTAKES:
        _, wrong = search(90, 1, folder, enough=1, spoil=spoiled(old, new))
        print(f"{'found' if wrong else 'NOT FOUND'}: {what}", flush=True)
        if not wrong: missed.append(what)
    return bool(missed)


def main():
    folder = Path(tempfile.mkdtemp(prefix="wave-nests-"))
    if sys.argv[1:2] == ["mistakes"]:
        missed = mistakes(folder)
        shutil.rmtree(folder)
        return missed
    seconds, first = float((sys.argv[1:2] or [60])[0]), int((sys.argv[2:3] or [random.randrange(10**6)])[0])
    done, wrong = search(seconds, first, folder)
    if not wrong: shutil.rmtree(folder)
    return verdict.over(done["programs"], wrong, f"from seed {first}: {done['programs']} programs, {done['parts']} parts of values made and dropped under the sanitizers, {len(wrong)} findings")


if __name__ == "__main__":
    sys.exit(main())
