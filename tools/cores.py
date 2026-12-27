"""Random programs whose loops run on every core, and a model that knows what they print, for `fuzz.py` and `tests/par.py`.

What an item leaves behind never depends on the order: it changes its own part of a list, and uses each atomic in one way
that gives the same whoever comes first. So one run in Python, item after item, says what every other must print. A line
that an item prints begins with `~`; those of one loop come in any order, and never after what follows the loop.

Some steps wait: their loops are `await par for`, and their items sleep and send through a channel that all share. Which of
several failures ends such a loop is open, so the program prints it and the model knows all that it can be.
"""
import random

HEAD = """import channel
import clock
import term

type oops = enum { odd(string), low } derives eq, show
type cell = struct { n: i64, name: string, at: array[i64, 3] } derives eq, show
type shared = struct { sum: atomic[i64], most: atomic[i64], bits: atomic[i64], mix: atomic.padded[atomic[i64]] }

fn fresh(n: i64, k: i64) -> vec[i64] needs { alloc } {
    var v = vec.new[i64]()
    for i in 0..n { push(mut v, (i *% 7919) ^ k) }
    v
}
fn cells(n: i64, k: i64) -> vec[cell] needs { alloc } {
    var v = vec.new[cell]()
    for i in 0..n { push(mut v, cell(n: i ^ k, name: "c{i}", at: [i, k, 0])) }
    v
}
fn mixed(a: atomic[i64], x: i64) needs { par } {
    while true {
        let seen = load(a)
        if cas(a, seen, seen ^ x) == seen { break }
    }
}
fn deep(n: i64, x: i64, g: shared) needs { par } {
    par for i in 0..3 {
        _ = add(g.sum, i)
        if n > 0 and i != 1 { deep(n - 1, x ^ i, g) } else { mixed(g.mix.value, x) }
    }
}
fn nap(x: i64) needs { suspend, io.clock } { await clock.sleep(ms(x & 1)) }
fn give(tx: channel.sender[i64], x: i64) needs { suspend } {
    with slot = await reserve(tx) catch _ { return } { put(move slot, x & 1023) }
}
fn gather(rx: channel.receiver[i64], g: shared) needs { suspend, par } {
    while true {
        match await recv(rx) { some(x) => { _ = add(g.sum, x) }, none => { break } }
    }
}
fn reset(g: shared) needs { par } {
    store(g.sum, 0)
    store(g.most, 0)
    store(g.bits, 0)
    store(g.mix.value, 0)
}
fn told(at: i64, v: slice[i64], c: slice[cell], g: shared) needs { par, alloc, io.term } {
    term.print("{at}: {v}")
    term.print("{at}: {c}")
    term.print("{at}: {load(g.sum)} {load(g.most)} {load(g.bits)} {load(g.mix.value)}")
}
"""
# The steps that wait, without and with failures. Whoever gathers ends with the last sender.
GATHERED = ["""    await nursery n {
        let channel(tx, rx) = channel.new[i64](3)
        spawn(n, fn[move rx]() { await gather(rx, g) })
%s
    }"""]
GATHERED.append(GATHERED[0].replace("await nursery", "try await nursery"))
SIZES = [1, 1, 2, 3, 7, 20, 64, 300]
OPS = ["+%", "-%", "*%", "^", "&", "|"]
WIDE = 2**63


def wrap(n):
    return (n + WIDE) % (2 * WIDE) - WIDE


class Failed(Exception):
    """`of`: the errors that it can be. `at`: the item of a plain loop that failed."""
    at = 0

    def __init__(self, *of):
        self.of = {*of}


class Next(Exception):
    pass


class Run:
    """What the program does, one item after the other."""
    def __init__(self):
        self.out, self.sum, self.most, self.bits, self.mix, self.deferred = [], 0, 0, 0, 0, None

    def ex(self, e, here):
        if isinstance(e, int):
            return e
        if isinstance(e, str):
            return here[e]
        op, a, b = e
        if op == "read":
            return here["w"][(self.ex(a, here) & 1048575) % len(here["w"])]
        a, b = self.ex(a, here), self.ex(b, here)
        return wrap({"+%": a + b, "-%": a - b, "*%": a * b, "^": a ^ b, "&": a & b, "|": a | b}[op])

    def test(self, c, here):
        a, n, m = c
        return self.ex(a, here) & n == m

    def each(self, items, body, waits):
        """`items` are pairs of names and values that the body starts with, and how to put back what it changed. Any that
        fails can end a loop that waits, and the first of them any other."""
        failed = set()
        for number, (here, keep) in enumerate(items):
            kept, self.deferred = self.deferred, []
            try:
                self.block(body, here)
            except Next:
                pass
            except Failed as e:
                if not waits:
                    e.at = number
                    raise
                failed |= e.of
            finally:
                self.sum += sum(self.ex(e, names) & 1023 for e, names in self.deferred)
                self.deferred = kept
                keep(here)
        if failed:
            raise Failed(*failed)

    def items(self, over, item, here):
        kind, of = over[:2]
        if kind == "range":
            for i in range(*over[2:]):
                yield {**here, item: i}, lambda _: None
        elif kind == "list":
            for x in here[of]:
                yield {**here, item: x}, lambda _: None
        elif kind == "each":
            for i, x in enumerate(here[of]):
                yield {**here, item: x}, lambda h, i=i: here[of].__setitem__(i, h[item])
        elif kind == "chunks":
            for at in range(0, len(here[of]), over[2]):
                yield {**here, item: here[of][at:at + over[2]]}, lambda h, at=at: here[of].__setitem__(slice(at, at + over[2]), h[item])
        elif kind == "cells":
            for c in here[of]:
                yield {**here, "cell": c, item: c[0]}, lambda _: None

    def block(self, body, here):
        for s in body:
            kind = s[0]
            if kind in ("let", "set"):
                here[s[1]] = self.ex(s[2], here)
            elif kind == "put":
                here[s[1]][(self.ex(s[2], here) & 1048575) % len(here[s[1]])] = self.ex(s[3], here)
            elif kind == "for":
                for i, x in enumerate(here[s[1]]):
                    here[s[1]][i] = self.ex(s[2], {**here, "y": x})
            elif kind == "cell":
                one, two = self.ex(s[2], here), self.ex(s[3], here)
                here["cell"][0] = one
                here["cell"][1] += f"{two},"
                here["cell"][2][one & 1] = two
            elif kind == "sleep":
                pass
            elif kind in ("sum", "send"):
                self.sum += self.ex(s[1], here) & 1023
            elif kind == "defer":
                self.deferred.append((s[1], here))
            elif kind == "most":
                self.most = max(self.most, self.ex(s[1], here))
            elif kind == "bits":
                self.bits |= self.ex(s[1], here)
            elif kind == "mix":
                self.mix ^= self.ex(s[1], here)
            elif kind == "deep":
                self.deep(s[1], self.ex(s[2], here))
            elif kind == "print":
                self.out.append(f"~ {self.ex(s[1], here)}")
            elif kind == "if":
                self.block(s[2] if self.test(s[1], here) else s[3], here)
            elif kind == "continue":
                raise Next
            elif kind == "fail":
                raise Failed(f'odd("{self.ex(s[1], here)}")')
            elif kind == "par":
                self.each(self.items(s[1], s[2], here), s[3], s[4])
            else:
                raise AssertionError(kind)

    def deep(self, n, x):
        for i in range(3):
            self.sum += i
            if n > 0 and i != 1:
                self.deep(n - 1, x ^ i)
            else:
                self.mix ^= x

    def told(self, at, v, c):
        cells = ", ".join(f'cell(n: {n}, name: "{name}", at: [{", ".join(map(str, a))}])' for n, name, a in c)
        self.out += [f"{at}: [{', '.join(map(str, v))}]", f"{at}: [{cells}]", f"{at}: {self.sum} {self.most} {self.bits} {self.mix}"]


def shown(e):
    if isinstance(e, tuple):
        return f"w[({shown(e[1])} & 1048575) % len(w)]" if e[0] == "read" else f"({shown(e[1])} {e[0]} {shown(e[2])})"
    return f"({e})" if isinstance(e, int) and e < 0 else str(e)


def lines(body, pad):
    for s in body:
        kind, rest = s[0], s[1:]
        if kind in ("if", "par"):
            if kind == "if":
                (a, n, m), then, other = rest
                yield f"{pad}if {shown(a)} & {n} == {m} {{"
                yield from lines(then, pad + "    ")
                if other:
                    yield f"{pad}}} else {{"
                    yield from lines(other, pad + "    ")
            else:
                over, item, inner, waits = rest
                yield f"{pad}{'await ' * waits}par for " + {"range": "{0} in {3}..{4} {{", "list": "{0} in {2} {{", "each": "mut {0} in {2} {{", "chunks": "n{0}, mut {0} in chunks(mut {2}, {3}) {{", "cells": "mut cell in {2} {{"}[over[0]].format(item, *over)
                if over[0] == "cells":
                    yield f"{pad}    let {item} = cell.n"
                yield from lines(inner, pad + "    ")
            yield pad + "}"
            continue
        e = [shown(x) for x in rest]
        yield pad + {
            "let": "let {0} = {1}", "set": "{0} = {1}", "put": "{0}[({1} & 1048575) % len({0})] = {2}", "for": "for mut y in {0} {{ y = {1} }}",
            "cell": "let {0} = {1}\n" + pad + "let {0}s = {2}\n" + pad + "cell.n = {0}\n" + pad + "append(mut cell.name, \"{{{0}s}},\")\n" + pad + "cell.at[{0} & 1] = {0}s",
            "sum": "_ = add(g.sum, {0} & 1023)", "sleep": "await nap({0})", "send": "await give(tx, {0})", "defer": "defer _ = add(g.sum, {0} & 1023)", "most": "_ = max(g.most, {0})", "bits": "_ = bit_or(g.bits, {0})",
            "mix": "mixed(g.mix.value, {0})", "deep": "deep({0}, {1}, g)", "print": "term.print(\"~ {{{0}}}\")", "continue": "continue", "fail": "fail odd(\"{{{0}}}\")"}[kind].format(*e)


class Program:
    """`text`, and `said`: the lines it prints. When it ends in a trap, `stops` is what that says."""
    def __init__(self, seed):
        self.r, self.names, self.stops = random.Random(seed), 0, None
        r, model, steps, calls, self.failed = self.r, Run(), [], [], []
        k, n, m = r.randrange(-9, 1000), r.choice(SIZES), r.choice(SIZES[:-1])
        w = [wrap(i * 7919) ^ 5 for i in range(r.choice(SIZES))]
        # A long list in a loop in a loop is millions of items that all wait for the same atomics.
        self.short = len(w) < 10
        v, c = self.fresh(n, k), self.cells(m, k)
        for at in range(r.randrange(2, 5)):
            self.fails, self.prints = r.random() < .3, r.random() < .3
            waits = r.random() < .4
            # Which failure it is matters only there.
            self.fails = self.fails or waits and r.random() < .5
            body = [self.par(["k"], "v", 0, waits)]
            steps.append(f"fn step{at}(v: mut slice[i64], c: mut slice[cell], w: slice[i64], k: i64, g: shared){' fails oops' if self.fails else ''} needs {{ par, alloc, io.term{', suspend, io.clock' * waits} }} {{\n" + (GATHERED["fail odd" in (text := "\n".join(lines(body, "        ")))] % text if waits else "\n".join(lines(body, "    "))) + "\n}\n")
            call = f"{'await ' * waits}step{at}(mut v, mut c, w, k, g)"
            try:
                model.block(body, {"v": v, "c": c, "w": w, "k": k})
                calls.append(f"    {call}" + (" catch e { term.print(\"{e}\") }" if self.fails else ""))
                model.told(at, v, c)
            except Failed as e:
                # Only what stands before the first failure is sure to be there.
                model.out.append("failed")
                self.failed.append(e.of)
                size = body[0][1] if not waits else ("nothing",)
                sure = {"each": e.at, "chunks": e.at * size[2] if size[0] == "chunks" else 0}.get(size[0], 0)
                calls.append(f"    {call} catch e {{ term.print(\"failed {{e}}\") }}\n    term.print(\"{{v[0..{sure}]}} {{c[0..{e.at if size[0] == 'cells' else 0}]}}\")\n    v = fresh({n}, k)\n    c = cells({m}, k)\n    reset(g)")
                cells = Run()
                cells.told(0, v[:sure], c[:e.at if size[0] == "cells" else 0])
                model.out.append(f"{cells.out[0][3:]} {cells.out[1][3:]}")
                v, c = self.fresh(n, k), self.cells(m, k)
                model.sum = model.most = model.bits = model.mix = 0
                model.told(at, v, c)
            calls.append(f"    told({at}, v, c, g)")
        if r.random() < .25:
            size = r.choice([1, 5, 100, 5000])
            bad = r.randrange(size)
            trap, self.stops = r.choice([("_ = add(g.sum, 1 / (i - BAD))", "1 / 0 divides by zero"), ("if i == BAD { _ = add(g.sum, w[len(w)]) }", f"index {len(w)} is outside a length of {len(w)}"), ("assert i != BAD", f"this assertion is false: the sides are {bad} and {bad}")])
            calls.append(f"    par for i in 0..{size} {{ {trap.replace('BAD', str(bad))} }}\n    term.print(\"never\")")
        # A loop is the same in a task.
        run = "\n".join([f"    var v = fresh({n}, k)", f"    var c = cells({m}, k)", *calls])
        if r.random() < .3:
            run = "    await nursery n {\n        spawn(n, fn() {\n" + "\n".join("        " + l for l in run.split("\n")) + "\n        })\n    }"
        self.text = HEAD + "".join(steps) + f"""fn main() needs {{ par, alloc, suspend, io.term, io.clock }} {{
    let k = {k}
    let w = fresh({len(w)}, 5)
    let g = shared(sum: atomic.new(0), most: atomic.new(0), bits: atomic.new(0), mix: atomic.padded(value: atomic.new(0)))
{run}
}}
"""
        self.said = model.out

    def fits(self, code, out, err):
        """Whether it ran as the model says."""
        said = f": trap: {self.stops}" in err if self.stops else not err
        out, failed = out.splitlines(), iter(self.failed)
        for i, l in enumerate(out):
            if l.startswith("failed ") and l[7:] in next(failed, ()):
                out[i] = "failed"
        return code == (101 if self.stops else 0) and said and settled(out) == settled(self.said)

    def fresh(self, n, k):
        return [wrap(i * 7919) ^ k for i in range(n)]

    def cells(self, n, k):
        return [[i ^ k, f"c{i}", [i, k, 0]] for i in range(n)]

    def value(self, names, d=2):
        r = self.r
        if d and r.random() < .6:
            return r.choice(OPS), self.value(names, d - 1), self.value(names, d - 1)
        if d and r.random() < .2:
            return "read", self.value(names, d - 1), 0
        return r.choice([r.randrange(-3, 40), *names, *names])

    def test(self, names):
        mask = self.r.choice([1, 3, 7, 15])
        return self.value(names), mask, self.r.randrange(mask + 1)

    def par(self, names, own, depth, waits):
        """A loop in a body that has `own` for itself: nothing, `x`, its part of `v`, or a cell. Only the first reaches all lists."""
        r = self.r
        kinds = ["range", "range"] + (["list"] if self.short or not depth else []) + (["chunks", "each"] * 2 if own and own[0] == "v" else []) + (["cells", "cells"] if not depth else [])
        kind = r.choice(kinds)
        size = r.choice([0, 1, 2, 9, 50, 400] if not depth else [0, 1, 3, 8])
        low = r.randrange(-3, 3)
        over = {"range": (kind, "", low, low + size), "chunks": (kind, own, r.choice([1, 2, 3, 10, 100])), "list": (kind, "w"), "each": (kind, own), "cells": (kind, "c")}[kind]
        item = {"range": "i", "chunks": "v"}.get(kind, "x") + str(depth)
        return "par", over, item, self.body(names if kind == "chunks" else [*names, item], {"range": None, "list": None, "cells": "cell"}.get(kind, item), depth, waits), waits

    def body(self, names, own, depth, waits, nested=False):
        r, out, names = self.r, [], list(names)
        for _ in range(r.randrange(1, 4)):
            kinds = ["let", "sum", "most", "bits", "mix", "if"] + {"": [], "x": ["set"] * 3, "v": ["put", "for", "for"], "c": ["cell"] * 2}[own[0] if own else ""]
            kinds += ["par"] * 2 if depth < 2 else []
            kinds += ["deep"] if not depth else []
            kinds += ["sleep", "send"] * 2 if waits else []
            kinds += ["defer"] if not nested else ["continue", *(["fail"] * 12 if self.fails else [])]
            kinds += ["if"] * 6 if self.fails and not nested else []
            kinds += ["print"] if self.prints and not self.fails else []
            kind = r.choice(kinds)
            if kind == "let":
                self.names += 1
                out.append((kind, f"t{self.names}", self.value(names)))
                names.append(f"t{self.names}")
            elif kind == "if":
                out.append((kind, self.test(names), self.body(names, own, depth, waits, True), self.body(names, own, depth, waits, True) if r.random() < .3 else []))
                if leaves(out):
                    break
            elif kind == "set":
                out.append((kind, own, self.value(names)))
            elif kind == "for":
                out.append((kind, own, self.value(names + ["y", "y"])))
            elif kind in ("put", "cell"):
                self.names += 1
                out.append((kind, own if kind == "put" else f"t{self.names}", self.value(names), self.value(names)))
            elif kind == "deep":
                out.append((kind, r.randrange(4), self.value(names)))
            elif kind == "par":
                out.append(self.par(names, own, depth + 1, waits and r.random() < .7))
            elif kind in ("continue", "fail"):
                # Items fail each in their own way, so that it can be told which one did.
                out.append((kind, ("+%", names[-1], self.value(names, 1))) if kind == "fail" else (kind,))
                break
            else:
                out.append((kind, self.value(names)))
        return out


def leaves(body):
    return body[-1][0] in ("continue", "fail") or body[-1][0] == "if" and bool(body[-1][3]) and leaves(body[-1][2]) and leaves(body[-1][3]) if body else False


def settled(lines):
    """Lines that items print, in one order between those that come before and after."""
    out, loop = [], []
    for l in lines:
        if l.startswith("~"):
            loop.append(l)
        else:
            out += sorted(loop) + [l]
            loop = []
    return out + sorted(loop)


if __name__ == "__main__":
    import sys
    print(Program(int(sys.argv[1])).text)
