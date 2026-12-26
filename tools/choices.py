#!/usr/bin/env python3
"""Hides a function that does what it may not among harmless ones, in choices inside of choices, and runs `wave check` on each.

    python3 tools/choices.py [SECONDS] [SEED]     # 60 seconds from a random seed; a finding is kept and named

Each program is written twice from one tree of `if`, `match`, `with … else` and `catch`. All ends of the first are harmless, and it must
be accepted. In the second one end does more than the type says, holds what was lent or changes something, and it must be
refused. `ROWS` says where the choice goes, and with the harmless twin that nothing else is wrong there.
"""
import os, random, re, shutil, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WAVE = Path(__file__).resolve().parent.parent / "target/debug/wave"
JOBS = int(os.environ.get("JOBS", 3))
HEAD = """import signal
import term
import vec
type no = enum { bad }
type kept = struct { f: fnptr(i64) needs {} }
fn quiet(x: i64) needs {} { _ = x }
fn calm(x: i64) needs {} { _ = x + 1 }
fn loud(x: i64) needs { io.term } { if x > 0 { term.print("x") } }
fn eats(x: i64) needs { alloc } { _ = [x] }
fn odd(x: i64) fails no needs {} { if x > 5 { fail bad } }
fn slow(x: i64) needs { suspend } {
    let s = signal.new()
    if x < 0 { await wait(s) }
}
fn slow_loud(x: i64) needs { suspend, io.term } {
    loud(x)
    await slow(x)
}
fn run(g: fn(i64) needs {}) needs {} { g(1) }
fn far(g: fnptr(i64) needs {}) needs {} { g(1) }
fn open(g: fn(i64)) fails g needs { g } { try g(1) }
fn wide(g: fn(i64)) fails g needs { g } { try open(g) }
fn given(n: i64) -> fnptr(i64) needs {} fails no needs {} {
    if n > 1 { fail bad }
    quiet
}
fn made_by[t](f: fn() -> t) -> t needs { f } { f() }
fn same[t](x: move t) -> t needs {} { x }
type duo[t] = struct { a: t, b: t }
fn pick[t](n: i64, a: move t, b: move t) -> t needs {} { if n > 0 { move a } else { move b } }
fn either[t](a: move option[t], b: move t) -> t needs {} { match move a { some(it) => it, none => move b } }
fn paired[t](a: move t, b: move t) -> duo[t] needs {} { duo(a: move a, b: move b) }
fn put[t](v: mut vec[t], it: move t) needs { alloc } { push(mut v, move it) }
fn put_first[t](it: move t, v: mut vec[t]) needs { alloc } { push(mut v, move it) }
fn set[t](v: mut t, it: move t) needs {} { v = move it }
fn feed[t](a: t, f: fn(t), h: fn() -> t) needs { f, h } {
    f(a)
    f(h())
}
fn at(xs: slice[i64], i: i64) -> i64? from xs needs {} { if i < len(xs) { some(xs[i]) } else { none } }
"""
GIVEN = "n: i64, xs: slice[i64], q: fn(i64) needs {}, m: mut fn(i64) needs {}, l: fn(i64) needs { io.term }, o: fn(i64) fails no needs {}, w: fn(i64) needs { suspend }"

# The harmless ones: those that hold nothing, and with them those that do.
FREE = ["quiet", "calm", "same(quiet)", "same(same(calm))", "made_by(fn() { calm })", "pick(n, quiet, calm)", "either(some(calm), same(quiet))"]
ANY = [*FREE, "q", "fn(x: i64) { quiet(x + n) }"]
MORE = ["loud", "eats", "odd", "slow", "made_by(fn() { loud })", "same(loud)", "same(same(loud))", "same(odd)", "same(same(odd))", "same(slow)", "pick(n, quiet, loud)", "pick(n, odd, calm)", "same(pick(n, same(quiet), same(loud)))",
        "either(some(quiet), loud)", "either(some(eats), quiet)", "pick(n, quiet, slow)", "made_by(fn() { pick(n, loud, quiet) })"]
MORE_OR_LENT = [*MORE, "l", "o", "w", "fn(x: i64) { loud(x) }", "fn(x: i64) { l(x) }", "fn(x: i64) { try odd(x) }"]
HOLDS = ["q", "fn(x: i64) { q(x) }", "fn(x: i64) { quiet(x + len(xs)) }"]
WAITS_AND_MORE = ["slow_loud", "same(slow_loud)", "same(same(slow_loud))", "same(loud)", "l", "odd", "o"]
CHANGES = ["m", "fn[mut c](x: i64) { c += x }"]
# Where a type is asked for, so a closure may come first.
TYPED, NOT_TYPED = ANY, ANY[:-1]
# Where the choice goes, as @, with what may stand at its ends and what may not.
ROWS = [
    (NOT_TYPED, MORE_OR_LENT, " needs {} {\nlet g = @\ng(n)\n}"),
    (NOT_TYPED, MORE_OR_LENT, " needs {} {\nlet g = @\nlet h = g\nrun(h)\n}"),
    (NOT_TYPED, MORE_OR_LENT, " needs {} {\nlet g = @\nwide(g)\n}"),
    (NOT_TYPED, MORE_OR_LENT, " needs {} { run(fn(z: i64) {\nlet g = @\ng(z)\n}) }"),
    (TYPED, MORE_OR_LENT, " needs {} { run(@) }"),
    # What the type of the parameter leaves open, the choice itself has to say.
    (NOT_TYPED, MORE_OR_LENT, " needs {} { open(@) }"),
    (NOT_TYPED, MORE_OR_LENT, " needs {} { wide(@) }"),
    (["quiet", "calm", "q"], WAITS_AND_MORE, " needs { suspend, alloc } {\nlet g: fn(i64) needs { suspend, alloc } = @\nawait box g(n)\n}"),
    (TYPED, MORE_OR_LENT, " needs {} {\nlet g: fn(i64) needs {} = @\ng(n)\n}"),
    (FREE, MORE, " -> fnptr(i64) needs {} needs {} { @ }"),
    (FREE, MORE, " needs {} {\nlet k = kept(f: @)\nlet f = k.f\nf(n)\n}"),
    (FREE, MORE[:3], " needs {} {\nlet g = same(@)\ng(n)\n}"),
    (FREE, MORE, " needs {} {\nvar g: fnptr(i64) needs {} = quiet\ng = @\ng(n)\n}"),
    (FREE, MORE, " needs {} {\nvar g: fnptr(i64) needs {} = quiet\n_ = replace(mut g, @)\ng(n)\n}"),
    (FREE, MORE, " needs { alloc } {\nvar v = vec.new[fnptr(i64) needs {}]()\npush(mut v, @)\n}"),
    # One type stands for all that a generic call takes under it, so it says what any of them does.
    *((FREE, hostile, rest) for hostile in (MORE, HOLDS) for rest in [
        " needs {} { far(pick(n, quiet, @)) }",
        " needs {} { far(either(some(@), quiet)) }",
        " needs {} {\nlet g: fnptr(i64) needs {} = pick(n, @, quiet)\ng(n)\n}",
        " needs {} {\nlet g = pick[fnptr(i64) needs {}](n, quiet, @)\ng(n)\n}",
        " needs {} {\nlet d = paired(quiet, @)\nlet f = d.b\nfar(f)\n}",
        " needs {} {\nlet d: duo[fnptr(i64) needs {}] = paired(@, quiet)\nlet f = d.a\nf(n)\n}",
        " needs { alloc } {\nvar v = vec.new[fnptr(i64) needs {}]()\nput(mut v, @)\n}",
        " needs { alloc } {\nvar v = vec.new[fnptr(i64) needs {}]()\nput_first(@, mut v)\n}",
        " needs {} {\nvar g: fnptr(i64) needs {} = quiet\nset(mut g, @)\ng(n)\n}",
        " needs {} { feed(quiet, far, fn() { @ }) }",
        " needs {} { feed(quiet, fn(g: fnptr(i64) needs {}) { g(n) }, fn() { @ }) }",
        " needs {} { feed(@, far, fn() { quiet }) }",
    ]),
    (FREE, HOLDS, " needs {} { far(@) }"),
    (FREE, HOLDS, " -> fnptr(i64) needs {} needs {} { @ }"),
    (FREE, HOLDS, " -> fnptr(i64) needs {} needs {} {\nlet g = @\nif n > 0 { return g }\nquiet\n}"),
    (FREE, HOLDS, " needs {} {\nlet k = kept(f: @)\nlet f = k.f\nf(n)\n}"),
    (FREE, HOLDS, " needs {} {\nlet g = same(@)\ng(n)\n}"),
    (FREE, HOLDS, " needs {} {\nlet g = made_by(fn() { @ })\ng(n)\n}"),
    (FREE, HOLDS, " needs {} {\nvar g: fnptr(i64) needs {} = quiet\ng = @\ng(n)\n}"),
    (FREE, HOLDS, " needs { alloc } {\nvar v = vec.new[fnptr(i64) needs {}]()\npush(mut v, @)\n}"),
    (FREE, ["fn(x: i64) { quiet(x + len(v)) }"], " needs { alloc } {\nvar g: fnptr(i64) needs {} = quiet\nif n > 0 {\nlet v = [n]\ng = @\n}\ng(n)\n}"),
    (FREE, ["fn(x: i64) { quiet(x + k) }"], " needs {} {\nvar k = n\nlet g: fn(i64) needs {} = @\nk = 2\ng(n)\nquiet(k)\n}"),
    (FREE, ["fn(x: i64) { quiet(x + len(v)) }"], " needs { alloc } {\nlet v = [n]\nlet g: fn(i64) needs {} = @\n_ = move v\ng(n)\n}"),
    (TYPED, CHANGES, " needs {} {\nvar c = 0\nrun(@)\nquiet(c)\n}"),
    (NOT_TYPED, CHANGES, " needs {} {\nvar c = 0\nlet g = @\nrun(g)\nquiet(c)\n}"),
    (TYPED, CHANGES, " needs { par } {\nvar c = 0\nlet g: fn(i64) needs {} = @\npar for i in 0..n { g(i) }\nquiet(c)\n}"),
    (NOT_TYPED, ["m"], " needs {} {\nlet g = @\nm(n)\ng(n)\n}"),
    (FREE, CHANGES[1:], " needs {} {\nvar c = 0\nlet g: mut fn(i64) needs {} = @\nquiet(c)\ng(n)\nquiet(c)\n}"),
]
# A side is a letter, and # a number that is another one each time.
CHOICES = [
    "if n > # { A } else { B }", "if n > 7 { A } else if n > 3 { B } else { C }", "match n { # => { A }, _ => { B } }",
    "match n { 0 => { A }, 1 => { B }, _ => { C } }", "with y# = at(xs, n) {\n_ = y#\nA\n} else { B }", "given(n) catch _ { A }",
]


def tree(r, ends, deep, count):
    """A choice, whose ends are what `ends` gives, one after the other. No name comes twice."""
    if not deep: return re.sub(r"\bx\b", f"x{next(count)}", next(ends))
    text = r.choice(CHOICES).replace("#", str(next(count)))
    return re.sub(r"\b[ABC]\b", lambda _: tree(r, ends, r.randrange(deep), count), text)


def pair(seed):
    """The number of the row, the program with harmless ends and that with one that is not."""
    r = random.Random(seed)
    row = r.randrange(len(ROWS))
    harmless, hostile, rest = ROWS[row]
    deep, shape, ends = r.randint(1, 3), r.random(), [r.choice(harmless) for _ in range(99)]
    def written(ends):
        # Its numbers begin where a fixed `match` has none.
        return f"{HEAD}fn chosen({GIVEN}){rest.replace('@', tree(random.Random(shape), ends, deep, iter(range(2, 999))))}\n"
    left = iter(ends)
    whole = written(left)
    used = len(ends) - len(list(left))
    ends[r.randrange(used)] = r.choice(hostile)
    return row, whole, written(iter(ends))


def one(seed, folder):
    row, *both = pair(seed)
    for text, accepted in zip(both, [True, False]):
        path = folder / f"{seed}{'' if accepted else '-hostile'}.wave"
        path.write_text(text)
        ran = subprocess.run([WAVE, "check", path], capture_output=True, text=True, timeout=60)
        if (ran.returncode == 0) != accepted or ran.returncode not in (0, 1):
            return row, f"{path}: must be {'accepted' if accepted else 'refused'}, and ends with {ran.returncode}\n{(ran.stdout + ran.stderr)[:600]}"
        path.unlink()
    return row, ""


def main():
    seconds = float(sys.argv[1]) if sys.argv[1:] else 60
    first = seed = int(sys.argv[2]) if sys.argv[2:] else random.randrange(10**9)
    folder, end, rows, wrong = Path(tempfile.mkdtemp(prefix="wave-choices-")), time.time() + seconds, Counter(), []
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < 5:
            for row, text in pool.map(lambda s: one(s, folder), range(seed, seed + 20 * JOBS)):
                rows[row] += 1
                wrong += [text] if text else []
            seed += 20 * JOBS
    print(f"from seed {first}: {rows.total()} pairs in {len(rows)} of {len(ROWS)} rows, {len(wrong)} findings", *wrong[:5], sep="\n")
    if not wrong: shutil.rmtree(folder)
    sys.exit(bool(wrong))


if __name__ == "__main__": main()
