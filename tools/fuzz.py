#!/usr/bin/env python3
"""Writes random programs and runs each interpreted, and compiled with sanitizers that also count what is never freed. All
must print the same and stop the same way. Those without tasks are compiled as people get them too, since then the runtime
allocates for itself (src/alloc.h) and Clang has a freer hand. Two thirds have tasks, or may: those are compiled twice, as
state machines and, with the hidden option `--threads`, with a thread for each task. They run on simulated time in several
orders, and for those of turns.py a model says as well what must come out. Those of frames.py show whether each signature is
true that says no `alloc`. A ninth is loops at the ends of each width, of loops.py, and a ninth loops on every core, of cores.py, whose model knows what they print.

    python3 tools/fuzz.py [SECONDS] [SEED]      # 60 seconds from a random seed; a difference is kept and named
"""
import os, random, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import cache, cores, frames, loops, tasks, turns, verdict

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target/debug/wave"
JOBS = int(os.environ.get("JOBS", 3))
INPUTS = ["0", "1", "2", "3", "7"]
SEEDS = ["0", "1", "2", "3", "7"]
DRAWS = 20

HEAD = """import term
type rec = struct { name: string, n: i64, tags: vec[string] } derives eq, order, show, hash
type kind = enum { empty, word(string), count(i64, u8), both(rec, option[string]), deep(box[kind]) } derives eq, order, show, hash
type chain = enum { link(rec, box[chain]), end } derives eq, order, show, hash
type dot = copy struct { x: i64, at: array[i64, 3] } derives eq, order, show, hash
type e1 = enum { bad(string), odd(i64) } derives eq, show
type e2 = enum { worse } derives eq, show
fn note(log: mut string, s: str) needs { alloc } { if len(log) < 4000 { append(mut log, s)
        append(mut log, ";") } }
fn many(a: str, n: i64) -> vec[string] needs { alloc } { var v = vec.new[string]()
    for i in 0..n % 4 { push(mut v, "{a}{i}") }
    move v }
fn eat[t: show](log: mut string, x: move t) needs { alloc } { note(mut log, "ate {x}") }
fn pass[t](_n: i64, x: move t) -> t needs {} { move x }
fn each[t: any](v: slice[t], f: mut fn(t)) needs { f } { for x in v { f(x) } }
fn made[t](n: i64, f: fn(i64) -> t) -> vec[t] fails f needs { alloc, f } { var v = vec.new[t]()
    for i in 0..n { push(mut v, try f(i)) }
    move v }
fn risky(n: i64) -> string fails e1 needs { alloc } { if n % 3 == 1 { fail bad("r{n}") }
    if n % 5 == 4 { fail odd(n) }
    "ok{n}" }
fn added(v: slice[i64], from: i64) -> i64 needs {} { var total = from
    for x in v { total += x }
    total }
fn slot(v: mut vec[string]) -> mut string? from v needs {} { if len(v) == 0 { none } else { some(mut v[0]) } }
access fn whole(r: mut rec) -> mut rec from r needs { alloc } { defer append(mut r.name, "$")
    let kept = "{r.n}"
    yield mut r
    if len(r.name) < 99 { append(mut r.name, kept) } }
access fn tag(r: mut rec) -> mut string? from r needs { alloc } { if len(r.tags) == 0 { return none }
    with mut w = whole(mut r) { yield some(mut w.tags[0]) }
    r.n = r.n +% 1 }
access fn sure(n: i64, s: str) -> str from s fails e1 needs { alloc } { let got = try risky(n)
    yield s[0..len(s) * (len(got) & 1)] }
iter fn stirred(r: mut rec) -> mut string from r needs { alloc } { defer append(mut r.name, "~")
    for i in 0..len(r.tags) { yield mut r.tags[i]
        r.n = r.n +% i } }
iter fn rising(n: i64, s: str) -> string fails e1 needs { alloc } { let whole = "{s}!"
    for i in 0..n % 5 { let part = try risky(n + i)
        yield "{part}{whole}" } }
iter fn nest(n: i64) -> i64 needs {} { yield n
    if n > 0 { for x in nest(n - 1) { yield x
            if x == 2 { return } } } }
iter fn joined(n: i64, s: str) -> string fails e1 needs { alloc } { for p in try rising(n, s) { for k in nest(n % 3) { if k == 1 { continue }
            yield "{p}{k}" } } }
fn stocked(a: str, n: i64) -> buf[string] needs { alloc } { var b = buf.new[string](n % 4 + 2)
    for i in 0..n % 3 { push(mut b, "{a}{i}") }
    move b }
interface thing { fn size(t: self) -> i64 needs {}
    fn poke(t: mut self, s: str) needs { alloc }
    fn title(t: self) -> str from t needs {}
    fn part(t: mut self) -> mut i64 from t needs {}
    fn attempt(t: self, n: i64) -> string fails e1 | e2 needs { alloc }
    fn finish(t: move self) -> string needs { alloc } }
type heap = struct { inner: vec[dyn[thing]], n: i64 }
impl thing for rec { fn size(t: rec) -> i64 needs {} { t.n +% len(t.name) }
    fn poke(t: mut rec, s: str) needs { alloc } { append(mut t.name, s) }
    fn title(t: rec) -> str from t needs {} { t.name }
    fn part(t: mut rec) -> mut i64 from t needs {} { mut t.n }
    fn attempt(t: rec, n: i64) -> string fails e1 needs { alloc } { "{try risky(n)}{t.name}" }
    fn finish(t: move rec) -> string needs { alloc } { let rec(name, n, tags) = move t
        "{name}{n}{tags}" } }
impl thing for i64 { fn size(t: i64) -> i64 needs {} { t }
    fn poke(t: mut i64, s: str) needs {} { t = t +% len(s) }
    fn title(t: i64) -> str from t needs {} { "number" }
    fn part(t: mut i64) -> mut i64 from t needs {} { mut t }
    fn attempt(t: i64, n: i64) -> string needs { alloc } { "{t}{n}" }
    fn finish(t: move i64) -> string needs { alloc } { "{t}" } }
impl thing for heap { fn size(t: heap) -> i64 needs {} { var sum = t.n
        for x in t.inner { sum = sum +% size(x) }
        sum }
    fn poke(t: mut heap, s: str) needs { alloc } { for mut x in t.inner { poke(mut x, s) } }
    fn title(t: heap) -> str from t needs {} { if len(t.inner) == 0 { "heap" } else { title(t.inner[0]) } }
    fn part(t: mut heap) -> mut i64 from t needs {} { mut t.n }
    fn attempt(t: heap, n: i64) -> string fails e2 needs { alloc } { if n % 4 == 3 { fail worse }
        "h{n}" }
    fn finish(t: move heap) -> string needs { alloc } { let heap(inner, n) = move t
        "{len(inner)}{n}" } }
fn nested(x: move dyn[thing], y: move dyn[thing], n: i64) -> dyn[thing] needs { alloc } { var v = vec.new[dyn[thing]]()
    push(mut v, move x)
    push(mut v, move y)
    dyn[thing](heap(inner: move v, n: n)) }
fn once(f: move fn(i64) -> string, n: i64) -> string needs { alloc, f } { if n % 2 == 0 { f(n) } else { once(move f, n - 1) } }
"""
# What to write when an expression has grown long enough.
LEAF = {"i64": "n", "u8": "9", "bool": "true", "dot": "dot(x: n, at: [1, 2, 3])", "option[i64]": "some(n)", "string": '"s"', "kind": "empty", "chain": "end",
        "rec": 'rec(name: "r", n: n, tags: vec.new[string]())', "vec[string]": 'many("m", n)', "vec[i64]": "vec.new[i64]()", "option[string]": "none",
        "map[string, rec]": "map.new[string, rec]()", "array[string, 2]": '["x", "y"]', "result[rec, string]": 'err("no")',
        "buf[string]": 'stocked("b", n)', "blob": 'blob.new(bytes("b"))', "dyn[thing]": "dyn[thing](n)"}
COPY = ["i64", "u8", "bool", "dot", "option[i64]"]
OWNED = ["string", "rec", "kind", "chain", "vec[string]", "vec[i64]", "option[string]", "map[string, rec]", "array[string, 2]", "result[rec, string]", "buf[string]", "blob",
         "dyn[thing]"]
SHOWN = [t for t in COPY + OWNED if not t.startswith(("map", "dyn", "buf"))]


# Where a name is only lent.
LENT = ["let {x}o = some({kind})\nmatch {x}o {{ some({x}) => {apart}, none => {{}} }}", "with {x} = {kind} {{ {apart} }}", "for {x} in [{kind}] {{ {apart} }}",
        "each([{kind}], fn[mut log]({x}: kind) {{ {apart} }})"]


class Var:
    def __init__(self, name, ty, mutable, depth, owned=True):
        self.name, self.ty, self.mutable, self.depth, self.owned, self.live = name, ty, mutable, depth, owned, True


class Gen:
    def __init__(self, seed):
        self.r, self.names, self.out, self.vars = random.Random(seed), 0, [], []
        self.depth, self.loop, self.ends, self.lent = 0, 0, False, 0
        # Nothing from outside the innermost loop may be moved in it. `floor` is how deep its body is.
        self.fns, self.fuel, self.floor = [], 0, 0
        self.rash = self.r.random() < .15

    def fresh(self):
        self.names += 1
        return f"v{self.names}"

    def say(self, line):
        self.out.append("    " * (self.depth + 1) + line)

    def pick(self, ty, mutable=False):
        return self.r.choice(got) if (got := [v for v in self.vars if v.live and v.ty == ty and (v.mutable or not mutable)]) else None

    def gives(self, v):
        """Whether `v` may be moved here, in one arm only as well as in all."""
        return v.owned and (v.depth >= self.floor or self.ends) and not self.lent

    def have(self, ty):
        """A variable to change, made when there is none."""
        if not self.pick(ty, True):
            self.declare(ty, self.own(ty), True)
        return self.pick(ty, True)

    def shown(self, e):
        """Text cannot be written inside the braces of text."""
        return f'"{{{e}}}"' if '"' not in e else '"{n}"'

    # ---- expressions: `own` gives a value to keep, `look` one to read

    def num(self, d=2):
        r, k = self.r, self.r.randrange(12)
        self.fuel -= 1
        if (v := self.pick("i64")) and k < 5:
            return v.name
        if self.fuel < 0:
            return "n"
        if d == 0 or k == 5:
            return r.choice(["n", "n", str(r.randrange(10)), "-1", "9223372036854775807" if r.random() < .05 else "3"])
        if k < 9:
            return f"({self.num(d - 1)} {r.choice('+ + - * / % & | ^ +% *%'.split())} {self.num(d - 1)})"
        if k == 9 and (v := self.pick("vec[i64]")):
            return r.choice([f"len({v.name})", f"sum({v.name})", f"added({v.name}, {self.num(0)})", f"{v.name}[{self.num(0)}]"])
        if k == 10 and (v := self.pick("dot")):
            return r.choice([f"{v.name}.x", f"{v.name}.at[{r.randrange(3)}]"])
        return f"len({self.look('string', 1)})"

    def shifted(self):
        """A shift in a type of any width, by an amount that is written there or not. What is shifted may be written as well: of
        that C would make an `int`."""
        r, sign, bits = self.r, self.r.choice("iu"), self.r.choice([8, 16, 32, 64])
        n, top = f"trunc[{sign}{bits}](n)", 1 << (bits - (sign == "i"))
        what = r.choice([n, "1", str(r.randrange(top)), f"-{r.randrange(1, top)}" if sign == "i" else str(top - 1)])
        by = r.choice([str(r.randrange(bits)), str(bits - 1), f"(n & {bits - 1})"])
        return f"trunc[i64](({what} {r.choice(['<<', '>>'])} {by}) {r.choice('|^&')} {n})"

    def stretch(self, list):
        """A part that says its length, which the C is told (src/emit/expr.rs): most are there, some are less than nothing, and
        some end where no number is."""
        r = self.r
        at, n = r.choice(["0", "1", "(n & 1)"]), r.choice(["0", "1", "2", "(n & 1)"])
        if r.random() < .25:
            at, n = r.choice(["1", "n"]), r.choice([self.num(0), "-1", "9223372036854775807"])
        return f"added({list}[{at}..{at} + {n}], {self.num(0)})"

    def cond(self):
        r = self.r
        self.fuel -= 1
        if self.fuel < 0:
            return "n > 1"
        k = r.randrange(6)
        if k == 0:
            return f"({self.cond()} {r.choice(['and', 'or'])} {self.cond()})"
        if k == 1:
            t = r.choice(["string", "rec", "kind", "dot", "vec[string]", "blob"])
            return f"{self.look(t)} {r.choice(['==', '!=', '<', '>='])} {self.look(t)}"
        if k == 2 and (v := self.pick("bool")):
            return f"not {v.name}"
        return f"{self.num(1)} {r.choice(['<', '==', '>', '!='])} {self.num(1)}"

    def look(self, ty, d=2):
        v = self.pick(ty)
        if v and self.r.random() < .8:
            return v.name
        if ty == "string" and (v := self.pick("rec")) and self.r.random() < .5:
            return f"{v.name}.name"
        return self.own(ty, d)

    def own(self, ty, d=2):
        r = self.r
        self.fuel -= 1
        if self.fuel < 0:
            return LEAF[ty]
        if ty not in COPY and (v := self.pick(ty)) and r.random() < .4:
            if self.gives(v) and r.random() < .6:
                v.live = False
                return f"move {v.name}"
            return f"copy {v.name}"
        if d > 0 and r.random() < .1:
            return f"pass[{ty}](0, {self.own(ty, d - 1)})"
        if d > 0 and r.random() < .1 and ty != "map[string, rec]":
            self.lent += 1
            c, a, b = self.cond(), self.own(ty, d - 1), self.own(ty, d - 1)
            self.lent -= 1
            return f"(if {c} {{ {a} }} else {{ {b} }})"
        if ty == "i64":
            return self.num(d)
        if ty == "u8":
            return r.choice(["7", "200", f"trunc[u8]({self.num(1)})"])
        if ty == "bool":
            return r.choice(["true", self.cond()])
        if ty == "dot":
            return f"dot(x: {self.num(1)}, at: [{self.num(0)}, {self.num(0)}, {self.num(0)}])"
        if ty.startswith("option"):
            return r.choice(["none", f"some({self.own(ty[7:-1], d - 1 if d else 0)})"])
        if ty == "string":
            shown = self.r.choice(SHOWN)
            v = self.pick(shown)
            return r.choice(['"é"', '"abc"', 'r#"{"é": "\\n"}"#', '"<{r##"}"#{\n"##}>"', f'"<{{{v.name}}}>"' if v else '"{n}"', self.shown(self.num(1)),
                             f'(risky({self.num(0)}) catch q{self.fresh()} {{ "caught" }})'])
        if ty == "rec":
            return f"rec(name: {self.own('string', 1)}, n: {self.num(1)}, tags: {self.own('vec[string]', 1)})"
        if ty == "kind":
            k = r.randrange(5 if d else 3)
            return ["empty", f"word({self.own('string', 1)})", f"count({self.num(1)}, 3)", f"both({self.own('rec', 1)}, {self.own('option[string]', 1)})",
                    f"deep(box {self.own('kind', d - 1)})"][k]
        if ty == "chain":
            return f"link({self.own('rec', 1)}, box {self.own('chain', d - 1)})" if d and r.randrange(4) else "end"
        if ty == "vec[string]":
            return r.choice([f"many({self.look('string', 1)}, {self.num(0)})", "vec.new[string]()"])
        if ty == "vec[i64]":
            f = self.fresh()
            return r.choice(["vec.new[i64]()", f"(made(3, fn({f}: i64) {{ {f} * {self.num(0)} }}))"])
        if ty == "array[string, 2]":
            return f"[{self.own('string', 1)}, {self.own('string', 1)}]"
        if ty.startswith("result"):
            return r.choice([f"ok({self.own('rec', 1)})", f"err({self.own('string', 1)})"])
        if ty == "buf[string]":
            return f"stocked({self.look('string', 1)}, {r.randrange(9)})"
        if ty == "blob":
            return f"blob.new(bytes({self.look('string', 1)}))"
        if ty == "dyn[thing]":
            if d and r.random() < .3:
                return f"nested({self.own(ty, d - 1)}, {self.own(ty, d - 1)}, {self.num(0)})"
            return r.choice([f"dyn[thing]({self.own('rec', 1)})", f"dyn[thing]({self.num(1)})"])
        return "map.new[string, rec]()"

    def given(self, d=2):
        """A value that leaves the function, mostly from arms that do not meet again, so each may move what it likes."""
        r = self.r
        self.fuel -= 1
        if d == 0 or self.lent or self.fuel < 0 or r.random() < .3:
            return self.own(self.ret, 1)
        live = [v.live for v in self.vars]
        def arm(binds=()):
            mark = len(self.vars)
            self.vars += binds
            text = self.given(d - 1)
            if r.random() < .3 and (v := self.pick(r.choice(SHOWN))):
                text = f"eat(mut log, copy {v.name})\n{text}"
            del self.vars[mark:]
            for v, l in zip(self.vars, live):
                v.live = l
            return text
        if (v := self.pick("kind")) and v.owned and r.random() < .6:
            v.live, live = False, [l and w is not v for w, l in zip(self.vars, live)]
            x, y = self.fresh(), self.fresh()
            return (f"match move {v.name} {{ word({x}) | both(_, some({x})) => {{ {arm([Var(x, 'string', False, self.depth)])} }}, "
                    f"both({y}, none) => {{ {arm([Var(y, 'rec', False, self.depth)])} }}, empty | count(_, _) | deep(_) => {{ {arm()} }} }}")
        return f"if {self.cond()} {{ {arm()} }} else {{ {arm()} }}"

    # ---- statements

    def block(self, n, lent=()):
        """Statements in a block of their own. What was moved inside is gone, because the other arms drop it."""
        mark, out, ends = len(self.vars), self.out, self.ends
        self.depth += 1
        self.vars += lent
        self.ends = False
        for _ in range(n):
            self.stmt()
        self.depth -= 1
        self.vars = self.vars[:mark]
        self.ends = ends

    def leave(self):
        """The last statement of a block that leaves, so it may use up anything."""
        r = self.r
        self.depth += 1
        before = [v.live for v in self.vars]
        self.ends = not self.lent
        k = r.randrange(4)
        if k == 0 and self.loop:
            self.say(r.choice(["break", "continue"]))
        elif k == 1:
            self.say(r.choice([f"fail bad({self.own('string', 1)})", f"fail odd({self.num(0)})", "fail worse"]))
        else:
            self.say(f"return {self.given()}")
        self.ends = False
        for v, live in zip(self.vars, before):
            v.live = live
        self.depth -= 1

    def declare(self, ty, value, mutable=None):
        mutable = self.r.random() < .6 if mutable is None else mutable
        v = Var(self.fresh(), ty, mutable, self.depth)
        self.say(f"{'var' if mutable else 'let'} {v.name}: {ty} = {value}")
        self.vars.append(v)

    def lending(self, text, binds, n, tail=""):
        """A block that lends: nothing of the outside is changed or moved in it."""
        self.say(text)
        saved = [(v, v.mutable) for v in self.vars]
        for v in self.vars:
            v.mutable = False
        self.lent += 1
        self.block(n, binds)
        self.lent -= 1
        for v, m in saved:
            v.mutable = m
        self.say(f"}}{tail}")

    def stmt(self):
        """One statement that fits what is in scope, or in the end a line in the log."""
        self.fuel = 25
        before = len(self.out)
        for _ in range(8):
            self.attempt()
            if len(self.out) > before:
                return
        self.say(f"note(mut log, {self.shown(self.num(1))})")

    def apart(self, kind):
        a, b, c, d = (self.fresh() for _ in range(4))
        return (f'match {kind} {{ empty => {{}}, word({a}) => eat(mut log, move {a}), count({b}, _) => note(mut log, "{{{b}}}"), '
                f'both({c}, _) => eat(mut log, move {c}), deep({d}) => eat(mut log, move {d}) }}')

    def steal(self):
        """Takes a value apart that is only lent. The checker refuses that; were it to run, two would free the same."""
        x = self.fresh()
        self.say(self.r.choice(LENT).format(x=x, kind=self.own("kind"), apart=self.apart(f"move {x}")))

    def attempt(self):
        r, k = self.r, self.r.randrange(39)
        if k == 38 and self.depth <= 3:
            # A copy leaves before what runs afterwards changes what it was made of.
            a, b = self.fresh(), self.fresh()
            change = f"defer {a}[0] = {self.num(1)}"
            leaves = r.choice([f"{{ {change}\n        {a} }}", f"match n {{ _ => {{ {change}\n        {a} }} }}"])
            self.say(f"var {a}: array[i64, 2] = [{self.num(1)}, 1]")
            self.say(f"let {b} = {leaves}")
            return self.say(f'note(mut log, "{{{b}[0]}}{{{a}[0]}}")')
        if k < 5 or self.depth > 3:
            ty = r.choice(COPY + OWNED)
            return self.declare(ty, self.own(ty))
        if self.rash:
            self.rash = False
            return self.steal()
        if k == 5:
            c = self.cond()
            self.say(f"if {c} {{")
            before = [v.live for v in self.vars]
            self.block(r.randrange(1, 3))
            if r.random() < .4:
                self.leave()
            elif r.random() < .5:
                self.say("} else {")
                gone = [v for v in self.vars if not v.live]
                for v, live in zip(self.vars, before):
                    v.live = live
                self.block(r.randrange(1, 3))
                for v in gone:
                    v.live = False
            return self.say("}")
        if k == 6:
            x, m, floor = self.fresh(), self.loop, self.floor
            self.loop, self.floor = 1, self.depth + 1
            self.say(f"for {x} in 0..{r.randrange(1, 4)} {{")
            self.block(r.randrange(1, 4), [Var(x, "i64", False, self.depth + 1)])
            if r.random() < .3:
                self.depth += 1
                self.say(f"if {self.cond()} {{")
                self.leave()
                self.say("}")
                self.depth -= 1
            self.loop, self.floor = m, floor
            return self.say("}")
        if k == 7 and (v := self.pick("vec[string]")):
            x, m = self.fresh(), self.loop
            self.loop = 1
            item = Var(x, "string", False, self.depth + 1, False)
            if r.random() < .5:
                i = self.fresh()
                self.lending(f"for {i}, {x} in {v.name} {{", [Var(i, "i64", False, self.depth + 1), item], 2)
            else:
                self.lending(f"for {x} in {v.name} {{", [item], 2)
            self.loop = m
            return
        if k == 8 and r.random() < .3:
            return self.say(self.apart(self.own("kind")))
        if k == 8 and (v := self.pick("kind")):
            if self.gives(v) and r.random() < .6:
                v.live = False
                return self.say(self.apart(f"move {v.name}"))
            a, b, c, d = (self.fresh() for _ in range(4))
            return self.say(f'match {v.name} {{ empty => {{}}, word({a}) => note(mut log, {a}), count({b}, _) => note(mut log, "{{{b}}}"), '
                            f'both({c}, _) => note(mut log, {c}.name), deep(word({d})) | word({d}) => note(mut log, {d}), deep(_) => note(mut log, "deep") }}'.replace(f"deep(word({d})) | word({d})", f"deep(word({d}))"))
        if k == 9 and (v := self.pick("vec[string]", True)):
            return self.say(r.choice([f"push(mut {v.name}, {self.own_but(v, 'string')})", f"sort(mut {v.name})", f"clear(mut {v.name})",
                                      f'if len({v.name}) > 0 {{ eat(mut log, pop(mut {v.name})) }}', f'with mut {self.fresh()}s = slot(mut {v.name}) {{ append(mut v{self.names}s, "!") }} else {{ }}']))
        if k == 37:
            v = self.have("vec[i64]")
            self.say(f"{v.name} = made(3, fn(i: i64) {{ i + {self.num(0)} }})")
            return self.say(f'note(mut log, "{{{self.stretch(v.name)}}}")')
        if k == 10 and (v := self.pick("rec", True)):
            return self.say(r.choice([f"{v.name}.name = {self.own_but(v, 'string')}", f"{v.name}.n += {self.num(1)}", f'append(mut {v.name}.name, "+")',
                                      f"eat(mut log, replace(mut {v.name}.tags, {self.own_but(v, 'vec[string]')}))"]))
        if k == 11 and self.vars:
            v = r.choice(self.vars)
            if v.mutable and v.live:
                return self.say(f"{v.name} = {self.own_but(v, v.ty)}")
        if k == 12:
            ty = r.choice(SHOWN)
            return self.say(f"eat[{ty}](mut log, {self.own(ty)})")
        if k == 13 and self.fns:
            name, ret = r.choice(self.fns)
            x, arg = self.fresh(), self.own("rec", 1)
            how = r.randrange(3)
            if how == 0:
                self.say(f'let {x} = try {name}({self.num(1)}, {arg}, mut log)')
                self.vars.append(Var(x, ret, False, self.depth))
            elif how == 1:
                call = f"catch {name}({self.num(1)}, {arg}, mut log)"
                if r.random() < .5:
                    self.say(f"let {x} = {call}")
                    call = f"move {x}"
                self.say(f'match {call} {{ ok({x}a) => eat(mut log, move {x}a), err({x}b) => note(mut log, "{{{x}b}}") }}')
            else:
                self.say(f"let {x} = {name}({self.num(1)}, {arg}, mut log) catch {x}e {{")
                self.block(1)
                self.leave()
                self.say("}")
                self.vars.append(Var(x, ret, False, self.depth))
            return
        if k == 14 and not self.lent:
            return self.say(f'defer note(mut log, "d{self.fresh()}")')
        if k == 15 and not self.lent and (v := self.pick(r.choice(SHOWN[5:]))) and v.owned and v.depth == self.depth and not v.mutable:
            v.live = False
            return self.say(f"defer eat(mut log, move {v.name})")
        if k == 16 and not self.lent:
            return self.say(f'errdefer note(mut log, "e{self.fresh()}")')
        if k == 17 and (v := self.pick("map[string, rec]", True)):
            x = self.fresh()
            return self.say(r.choice([f"insert(mut {v.name}, {self.own_but(v, 'string')}, {self.own_but(v, 'rec')})",
                                      f'with mut {x} = entry(mut {v.name}, "k", {self.own_but(v, "rec")}) {{ {x}.n += 1 }}', f'eat(mut log, is_some(remove(mut {v.name}, "k")))']))
        if k == 18 and (v := self.pick("map[string, rec]")):
            a, b = self.fresh(), self.fresh()
            return self.say(r.choice([f'for {a}, {b} in {v.name} {{ note(mut log, "{{{a}}}{{{b}}}") }}', f'with {a} = lookup({v.name}, "k") {{ note(mut log, {a}.name) }} else {{ note(mut log, "no") }}']))
        if k == 19 and (v := self.pick("vec[string]")):
            a = self.fresh()
            return self.say(f'each({v.name}, fn[mut log]({a}: string) {{ note(mut log, "{{{a}}}{{n}}") }})')
        if k == 20 and (v := self.pick("dot", True)):
            return self.say(f"{v.name}.at[{self.num(0)} & 3] = {self.num(1)}")
        if k == 21 and (v := self.pick("result[rec, string]")) and self.gives(v):
            v.live = False
            a = self.fresh()
            return self.say(f"match move {v.name} {{ ok({a}) => eat(mut log, {a}.n), err({a}) => eat(mut log, move {a}) }}")

        if k in (23, 24):
            v = self.have("rec")
            x, v.live = self.fresh(), False
            if k == 23 and not self.lent and r.random() < .3:
                self.declare("string", self.own("string"))
                gone = self.vars[-1]
                gone.live = False
                self.say(f"with mut {x} = whole(mut {v.name}) {{ {x}.name = move {gone.name} }}")
            elif k == 23:
                self.lending(f"with mut {x} = whole(mut {v.name}) {{", [Var(x, "rec", True, self.depth + 1, False)], 2)
            else:
                self.lending(f"with mut {x} = tag(mut {v.name}) {{", [Var(x, "string", True, self.depth + 1, False)], 2, ' else { note(mut log, "none") }')
            v.live = True
            return
        if k == 25 and (v := self.pick("string")):
            x = self.fresh()
            return self.lending(f"with {x} = try sure({self.num(0)}, {v.name}) {{", [], 2)
        if k in (26, 27, 28):
            x, m, v, self.loop = self.fresh(), self.loop, self.have("rec") if k == 26 else None, 1
            if v:
                v.live = False
                self.lending(f"for mut {x} in stirred(mut {v.name}) {{", [Var(x, "string", True, self.depth + 1, False)], 2)
                v.live = True
            elif r.random() < .3:
                self.lending(f"for {x} in nest({self.num(0)} & 3) {{", [Var(x, "i64", False, self.depth + 1)], 2)
            else:
                call = f"{r.choice(['rising', 'joined'])}({r.randrange(9)}, \"s\")"
                if r.random() < .5:
                    call = f"try {call}"
                else:
                    self.loop = m
                    call += f" catch {x}e {{ return {self.own(self.ret, 1)} }}" if not self.lent else f" catch {x}e {{ fail worse }}"
                    self.loop = 1
                self.lending(f"for {x} in {call} {{", [Var(x, "string", False, self.depth + 1, False)], 2)
            self.loop = m
            return
        if k == 29:
            v = self.have("buf[string]")
            b, a = v.name, self.fresh()
            return self.say(r.choice([f"if len({b}) < cap({b}) {{ push(mut {b}, {self.own_but(v, 'string')}) }}", f"if len({b}) > 0 {{ eat(mut log, pop(mut {b})) }}",
                                      f"if len({b}) > 1 {{ swap(mut {b}, 0, 1) }}", f"if len({b}) > 1 {{ with mut {a}, mut {a}b = pair(mut {b}, 0, n & 1) {{ append(mut {a}, {a}b) }} else {{ }} }}",
                                      f'for mut {a} in {b} {{ append(mut {a}, "?") }}', f'note(mut log, "{{cap(copy {b})}}")']))
        if k == 30:
            v = self.have("vec[string]")
            a = self.fresh()
            return self.say(r.choice([f'with mut {a}, mut {a}b = split(mut {v.name}, {r.choice(["0", f"len({v.name})", f"len({v.name}) / 2", "n"])}) {{ if len({a}) > 0 and len({a}b) > 0 {{ append(mut {a}[0], {a}b[0])\n        note(mut log, {a}[0]) }} }}',
                                      f'for mut {a} in chunks(mut {v.name}, {r.choice(["1", "2", "9223372036854775807", "n"])}) {{ append(mut {a}[0], "c")\n        if len({a}) > 1 {{ {r.choice(["break", "continue"])} }} }}']))
        if k == 31 and (v := self.pick(r.choice(["vec[string]", "buf[string]", "array[string, 2]"]))) and self.gives(v):
            v.live = False
            a = self.fresh()
            return self.say(f"drain(move {v.name}, fn({a}: move string) {{ _ = len({a}) }})")
        if k in (32, 33):
            v = self.have("dyn[thing]")
            a = self.fresh()
            return self.say(r.choice([f"poke(mut {v.name}, {self.look('string', 1)})", f'note(mut log, "{{size({v.name})}}{{title({v.name})}}")', f"with mut {a} = part(mut {v.name}) {{ {a} = {a} +% 1 }}",
                                      f'note(mut log, "{{catch attempt({v.name}, n)}}")', f"eat(mut log, try attempt({v.name}, {r.randrange(9)}))", f"eat(mut log, finish(copy {v.name}))"]))
        if k == 34 and (v := self.pick("dyn[thing]")) and self.gives(v):
            v.live = False
            return self.say(f"eat(mut log, finish(move {v.name}))")
        if k == 36:
            a, b, code = self.look("string", 1), self.look("string", 1), r.choice(["65", "0x7ff", "0x800", "0xd800", "0xffff", "0x10ffff", "0x110000"])
            x, call = self.fresh(), r.choice([f"starts_with({a}, {b})", f"ends_with({a}, {b})", f"contains({a}, {b})",
                                                  f'join(collect(split({a}, "a")), {b})', f"collect(lines({a}))", f"collect(words({a}))", f'replace_all({a}, "b", {b})',
                                                  f"repeat({a}, n)", f"ascii_upper({a})", f"ascii_lower({a})", f"parse_f64({a})", f"string.from_code({code})", f"string.from_bytes(bytes({a}))", f"same_bytes(bytes({a}), bytes({b}))"])
            self.say(f"let {x} = {call}")
            return self.say(f'note(mut log, "{{{x}}}")')
        if k == 35 and (v := self.pick(r.choice(["string", "rec", "blob"]))) and self.gives(v):
            v.live = False
            a = self.fresh()
            return self.say(f'eat(mut log, once(fn[move {v.name}]({a}: i64) {{ "{{{v.name}}}{{{a}}}{{n}}" }}, {r.randrange(4)}))')

    def own_but(self, v, ty):
        """A value to put into `v`, made without it."""
        v.live = False
        out = self.own(ty, 1)
        v.live = True
        return out

    def program(self):
        text = HEAD
        for i in range(self.r.randrange(1, 4)):
            self.ret, self.out = self.r.choice(["string", "rec", "vec[string]", "i64", "kind"]), []
            self.vars = [Var("arg", "rec", False, 0)]
            for _ in range(self.r.randrange(6, 20)):
                self.stmt()
            self.ends = True
            self.fuel = 25
            self.say(self.given())
            self.ends = False
            text += f"fn f{i}(n: i64, arg: move rec, log: mut string) -> {self.ret} fails e1 | e2 needs {{ alloc }} {{\n" + "\n".join(self.out) + "\n}\n"
            self.fns.append((f"f{i}", self.ret))
        calls = "\n".join(f'    let r{i} = catch f{i}(n, rec(name: "arg", n: n, tags: many("t", n)), mut log)\n    term.print("{{r{i}}} {{log}}")' for i in range(len(self.fns)))
        # In front, since many of them end in a trap.
        shifts = '    term.print("' + " ".join(f"{{{self.shifted()}}}" for _ in range(8)) + '")\n'
        return text + 'fn main(args: vec[string]) needs { alloc, io.term } {\n    let n = with t = parse_i64(args[1]) { match t { some(x) => x, none => 0 } }\n    var log = ""\n' + shifts + calls + "\n}\n"


def run(command, seed=None):
    p = subprocess.run(command, capture_output=True, text=True, timeout=120, env={**os.environ, "ASAN_OPTIONS": "detect_stack_use_after_return=1", **({"WAVE_SEED": seed} if seed else {})})
    # Only the interpreter knows which calls led to a trap.
    said = "\n".join(l for l in p.stderr.split("\n") if not l.startswith("    in `"))
    # A compiled program does not know the line of this one.
    return p.returncode, p.stdout, "out of memory" if said.endswith(": trap: out of memory\n") else said


# Cuts the C between any two functions. It must make no difference.
PIECES = ["--pieces"]


def one(seed, folder):
    """None when the checker refused the program, "" when both agree, or the difference."""
    source, binaries = folder / f"{seed}.wave", {folder / str(seed): ["--sanitize", *(PIECES if seed // 9 % 2 else [])]}
    model = {1: turns.Program, 5: turns.Program, 3: tasks.Program, 7: frames.Program, 8: cores.Program}.get(seed % 9, lambda _: None)(seed)
    source.write_text(model.text if model else loops.Program(seed).text if seed % 9 == 6 else Gen(seed).program())
    # Most of these are there to be refused, for holes.py, so it takes a few to get one that runs.
    for draw in range(1, DRAWS if isinstance(model, tasks.Program) else 0):
        if ": E" not in run([WAVE, "check", source])[1]:
            break
        source.write_text(tasks.Program(seed + draw * 10**9).text)
    if model:
        binaries[folder / f"{seed}-threads"] = ["--sanitize", "--threads"]
    else:
        binaries[folder / f"{seed}-shipped"] = PIECES if seed % 2 else []
    for binary, how in binaries.items():
        code, out, err = run([WAVE, "build", source, "-o", binary, *how])
        if code == 1 and ": E" in out:
            source.unlink()
            # These mean that a generator writes a language of the past.
            return f"{seed}: is out of date: {out[:200]}" if "E0002" in out or "there is no type" in out else None
        if code:
            return f"{source} {how}: does not build: {out[:300]} {err}"
    for n in SEEDS if model else INPUTS:
        a = run([WAVE, "run", "--seed", n, source] if model else [WAVE, "run", source, n])
        # Its values are larger, so its stack is full sooner. That is said without a number of calls.
        if "the interpreter has threads for" in a[2] or "the stack is full, in" in a[2]:
            continue
        if isinstance(model, turns.Program) and (a[1].splitlines(), a[2].partition(": trap: ")[2].split("\n")[0]) != turns.Run(model.body, int(n)).all():
            return f"{source} {n}: runs otherwise than the model says"
        if isinstance(model, cores.Program) and not model.fits(*a):
            return f"{source} {n}: runs otherwise than the model says"
        for binary, how in binaries.items():
            b = run([binary], n) if model else run([binary, n])
            if a != b and not (isinstance(model, cores.Program) and a[::2] == b[::2] and model.fits(*b)):
                return f"{source} {n}:\n  run   {str(a)[-600:]}\n  build {how} {str(b)[-600:]}"
    for file in [source, *binaries]:
        file.unlink()
    return ""


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    first = int(sys.argv[2]) if len(sys.argv) > 2 else random.randrange(10**9)
    folder, end, seen, wrong = Path(tempfile.mkdtemp(prefix="wave-fuzz-")), time.time() + seconds, [0, 0], []
    os.environ["WAVE_CACHE"] = str(folder / "cache")
    with ThreadPoolExecutor(JOBS) as pool:
        seed = first
        while time.time() < end and len(wrong) < 5:
            for got in pool.map(lambda s: one(s, folder), range(seed, seed + 4 * JOBS)):
                seen[got is None] += 1
                wrong += [got] if got else []
            seed += 4 * JOBS
    if not wrong:
        shutil.rmtree(folder)
    sys.exit(verdict.over(seen[0], wrong, f"from seed {first}: {seen[0]} programs ran on {len(INPUTS)} inputs, {seen[1]} were refused by the checker, {len(wrong)} differed"))


if __name__ == "__main__":
    main()
