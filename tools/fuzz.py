#!/usr/bin/env python3
"""Writes random programs and runs each twice: interpreted, and compiled with sanitizers that also count what is never
freed. Both must print the same and stop the same way.

    python3 tools/fuzz.py [SECONDS] [SEED]      # 60 seconds from a random seed; a difference is kept and named
"""
import random, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target/debug/wave"
JOBS = 4
INPUTS = ["0", "1", "2", "3", "7"]

HEAD = """import term
type rec = struct { name: string, n: i64, tags: vec[string] } derives eq, order, show, hash
type kind = enum { empty, word(string), count(i64, u8), both(rec, option[string]), deep(box[kind]) } derives eq, order, show, hash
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
fn each[t: any](v: slice[t], f: mut fn(t)) needs { f } { for x in v { await f(x) } }
fn made[t](n: i64, f: fn(i64) -> t) -> vec[t] fails f needs { alloc, f } { var v = vec.new[t]()
    for i in 0..n { push(mut v, try await f(i)) }
    move v }
fn risky(n: i64) -> string fails e1 needs { alloc } { if n % 3 == 1 { fail bad("r{n}") }
    if n % 5 == 4 { fail odd(n) }
    "ok{n}" }
fn slot(v: mut vec[string]) -> mut string? from v needs {} { if len(v) == 0 { none } else { some(mut v[0]) } }
"""
# What to write when an expression has grown long enough.
LEAF = {"i64": "n", "u8": "9", "bool": "true", "dot": "dot(x: n, at: [1, 2, 3])", "option[i64]": "some(n)", "string": '"s"', "kind": "empty",
        "rec": 'rec(name: "r", n: n, tags: vec.new[string]())', "vec[string]": 'many("m", n)', "vec[i64]": "vec.new[i64]()", "option[string]": "none",
        "map[string, rec]": "map.new[string, rec]()", "array[string, 2]": '["x", "y"]', "result[rec, string]": 'err("no")'}
COPY = ["i64", "u8", "bool", "dot", "option[i64]"]
OWNED = ["string", "rec", "kind", "vec[string]", "vec[i64]", "option[string]", "map[string, rec]", "array[string, 2]", "result[rec, string]"]
SHOWN = [t for t in COPY + OWNED if not t.startswith("map")]


class Var:
    def __init__(self, name, ty, mutable, depth, owned=True):
        self.name, self.ty, self.mutable, self.depth, self.owned, self.live = name, ty, mutable, depth, owned, True


class Gen:
    def __init__(self, seed):
        self.r, self.names, self.out, self.vars = random.Random(seed), 0, [], []
        self.depth, self.loop, self.ends, self.lent = 0, 0, False, 0
        self.fns, self.fuel = [], 0

    def fresh(self):
        self.names += 1
        return f"v{self.names}"

    def say(self, line):
        self.out.append("    " * (self.depth + 1) + line)

    def pick(self, ty, mutable=False):
        return self.r.choice(got) if (got := [v for v in self.vars if v.live and v.ty == ty and (v.mutable or not mutable)]) else None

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
            return r.choice([f"len({v.name})", f"sum({v.name})", f"{v.name}[{self.num(0)}]"])
        if k == 10 and (v := self.pick("dot")):
            return r.choice([f"{v.name}.x", f"{v.name}.at[{r.randrange(3)}]"])
        return f"len({self.look('string', 1)})"

    def cond(self):
        r = self.r
        self.fuel -= 1
        if self.fuel < 0:
            return "n > 1"
        k = r.randrange(6)
        if k == 0:
            return f"({self.cond()} {r.choice(['and', 'or'])} {self.cond()})"
        if k == 1:
            t = r.choice(["string", "rec", "kind", "dot", "vec[string]"])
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
            if v.owned and (v.depth == self.depth or self.ends) and not self.lent and r.random() < .6:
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
            return r.choice(['"é"', '"abc"', f'"<{{{v.name}}}>"' if v else '"{n}"', self.shown(self.num(1)),
                             f'(risky({self.num(0)}) catch q{self.fresh()} {{ "caught" }})'])
        if ty == "rec":
            return f"rec(name: {self.own('string', 1)}, n: {self.num(1)}, tags: {self.own('vec[string]', 1)})"
        if ty == "kind":
            k = r.randrange(5 if d else 3)
            return ["empty", f"word({self.own('string', 1)})", f"count({self.num(1)}, 3)", f"both({self.own('rec', 1)}, {self.own('option[string]', 1)})",
                    f"deep(box {self.own('kind', d - 1)})"][k]
        if ty == "vec[string]":
            return r.choice([f"many({self.look('string', 1)}, {self.num(0)})", "vec.new[string]()"])
        if ty == "vec[i64]":
            f = self.fresh()
            return r.choice(["vec.new[i64]()", f"(made(3, fn({f}: i64) {{ {f} * {self.num(0)} }}))"])
        if ty == "array[string, 2]":
            return f"[{self.own('string', 1)}, {self.own('string', 1)}]"
        if ty.startswith("result"):
            return r.choice([f"ok({self.own('rec', 1)})", f"err({self.own('string', 1)})"])
        return "map.new[string, rec]()"

    # ---- statements

    def block(self, n, lent=()):
        """Statements in a block of their own. What was moved inside stays usable only if the block left."""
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
            self.say(f"return {self.own(self.ret, 1)}")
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

    def attempt(self):
        r, k = self.r, self.r.randrange(23)
        if k < 5 or self.depth > 3:
            ty = r.choice(COPY + OWNED)
            return self.declare(ty, self.own(ty))
        if k == 5:
            c = self.cond()
            self.say(f"if {c} {{")
            self.block(r.randrange(1, 3))
            if r.random() < .4:
                self.leave()
            elif r.random() < .5:
                self.say("} else {")
                self.block(r.randrange(1, 3))
            return self.say("}")
        if k == 6:
            x, m = self.fresh(), self.loop
            self.loop = 1
            self.say(f"for {x} in 0..{r.randrange(1, 4)} {{")
            self.block(r.randrange(1, 4), [Var(x, "i64", False, self.depth + 1)])
            if r.random() < .3:
                self.depth += 1
                self.say(f"if {self.cond()} {{")
                self.leave()
                self.say("}")
                self.depth -= 1
            self.loop = m
            return self.say("}")
        if k == 7 and (v := self.pick("vec[string]")):
            x, m = self.fresh(), self.loop
            self.loop = 1
            self.lending(f"for {x} in {v.name} {{", [Var(x, "string", False, self.depth + 1, False)], 2)
            self.loop = m
            return
        if k == 8 and (v := self.pick("kind")):
            a, b, c, d = (self.fresh() for _ in range(4))
            if v.depth == self.depth and v.owned and not self.lent and r.random() < .6:
                v.live = False
                return self.say(f'match move {v.name} {{ empty => {{}}, word({a}) => eat(mut log, move {a}), count({b}, _) => note(mut log, "{{{b}}}"), '
                                f'both({c}, _) => eat(mut log, move {c}), deep({d}) => eat(mut log, move {d}) }}')
            return self.say(f'match {v.name} {{ empty => {{}}, word({a}) => note(mut log, {a}), count({b}, _) => note(mut log, "{{{b}}}"), '
                            f'both({c}, _) => note(mut log, {c}.name), deep(word({d})) | word({d}) => note(mut log, {d}), deep(_) => note(mut log, "deep") }}'.replace(f"deep(word({d})) | word({d})", f"deep(word({d}))"))
        if k == 9 and (v := self.pick("vec[string]", True)):
            return self.say(r.choice([f"push(mut {v.name}, {self.own_but(v, 'string')})", f"sort(mut {v.name})", f"clear(mut {v.name})",
                                      f'if len({v.name}) > 0 {{ eat(mut log, pop(mut {v.name})) }}', f'with mut {self.fresh()}s = slot(mut {v.name}) {{ append(mut v{self.names}s, "!") }} else {{ }}']))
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
                self.say(f'let {x} = catch {name}({self.num(1)}, {arg}, mut log)')
                self.say(f'match move {x} {{ ok({x}a) => eat(mut log, move {x}a), err({x}b) => note(mut log, "{{{x}b}}") }}')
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
        if k == 21 and (v := self.pick("result[rec, string]")) and v.owned and v.depth == self.depth and not self.lent:
            v.live = False
            a = self.fresh()
            return self.say(f"match move {v.name} {{ ok({a}) => eat(mut log, {a}.n), err({a}) => eat(mut log, move {a}) }}")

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
            self.say(self.own(self.ret, 1))
            self.ends = False
            text += f"fn f{i}(n: i64, arg: move rec, log: mut string) -> {self.ret} fails e1 | e2 needs {{ alloc }} {{\n" + "\n".join(self.out) + "\n}\n"
            self.fns.append((f"f{i}", self.ret))
        calls = "\n".join(f'    let r{i} = catch f{i}(n, rec(name: "arg", n: n, tags: many("t", n)), mut log)\n    term.print("{{r{i}}} {{log}}")' for i in range(len(self.fns)))
        return text + 'fn main(args: vec[string]) needs { alloc, io.term } {\n    let n = with t = parse_i64(args[1]) { match t { some(x) => x, none => 0 } }\n    var log = ""\n' + calls + "\n}\n"


def run(command):
    p = subprocess.run(command, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr.split("\n")[0]


def one(seed, folder):
    """None when the checker refused the program, "" when both agree, or the difference."""
    source, binary = folder / f"{seed}.wave", folder / str(seed)
    source.write_text(Gen(seed).program())
    code, out, err = run([WAVE, "build", source, "--sanitize", "-o", binary])
    if code == 1 and ": E" in out:
        source.unlink()
        return None if "E0002" not in out else f"{seed}: does not parse: {out[:200]}"
    if code:
        return f"{source}: does not build: {out[:300]} {err}"
    for n in INPUTS:
        a, b = run([WAVE, "run", source, n]), run([binary, n])
        if a != b:
            return f"{source} {n}:\n  run   {str(a)[-600:]}\n  build {str(b)[-600:]}"
    source.unlink()
    binary.unlink()
    return ""


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    first = int(sys.argv[2]) if len(sys.argv) > 2 else random.randrange(10**9)
    folder, end, seen, wrong = Path(tempfile.mkdtemp(prefix="wave-fuzz-")), time.time() + seconds, [0, 0], []
    with ThreadPoolExecutor(JOBS) as pool:
        seed = first
        while time.time() < end and len(wrong) < 5:
            for got in pool.map(lambda s: one(s, folder), range(seed, seed + 4 * JOBS)):
                seen[got is None] += 1
                wrong += [got] if got else []
            seed += 4 * JOBS
    print(f"from seed {first}: {seen[0]} programs ran on {len(INPUTS)} inputs, {seen[1]} were refused by the checker, {len(wrong)} differed")
    print("\n".join(wrong))
    sys.exit(bool(wrong))


main()
