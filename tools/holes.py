#!/usr/bin/env python3
"""Writes random programs that borrow, move and leave in many ways, and runs `wave check` on each.

Usage: holes.py [SECONDS] [SEED]

The interpreter stops with "internal error" when it meets a reference that the checker should have refused. Every
program also watches itself: what is lent to be read is compared with a copy taken when it was bound, each linear value
is counted in and out, and so is each `access fn` that was opened. A false assertion is therefore a hole in the checker.

One in three gives a value away, mostly from the arms of an `if` or `match` that leaves the function. Each arm moves what
it likes and ends the linear values in sight, or forgets to.

Some loops run their items on every core. When one of them fails the function ends, and whatever is linear and open around
it must be used up then too.

Every sixth program has nurseries. `tasks.py` plays through those that pass every check, and they run with some seeds. So
does one more in six, whose tasks say what they do: `turns.py` knows what each seed must print.

One in six hands functions on in every way there is and says whenever something is done. `signs.py` compares that
with the signatures. Such a program that lies nowhere must also be accepted.

One in six changes what was matched inside the arm. `patterns.py` knows what each name must then say and which
of the changes a checker has to refuse. Those that pass run, and one in four of them also compiled with the sanitizers.

The last one in six puts views into what is built of them and then changes a text, which `views.py` knows whether the value
holds, or changes an argument of a call by a later one. They run in the same way.

One program in three of each kind is read again with its declarations in another order, imports included. That may change
where things are, and which test, example or constant comes first. The errors are the same, and so is all that `main` says.
"""
import os, random, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cache, paths, patterns, signs, tasks, turns, verdict, views

WAVE = Path(__file__).resolve().parent.parent / "target" / "debug" / "wave"
JOBS = int(os.environ.get("JOBS", 4))
# Seconds between two lines that say how far it is, so a run that is stopped has said how much it tried.
EVERY = 300
# Plain programs, and those of `turns.py`, `signs.py`, `tasks.py`, `patterns.py` and `views.py`, by the seed.
KINDS = 6
# What knows which of its programs must be refused.
PRYING = (patterns.Program, views.Program)
# How often a program with tasks is played through.
RUNS = 200
# With what seeds a program with tasks runs.
SEEDS = (0, 1, 2, 3)

LIBRARY = """
type tok = linear struct { n: i64 }
type bad = enum { bad }
type purse = struct { cents: i64, name: string, items: vec[string] }
interface named {
    fn label(x: self) -> str from x needs {}
    fn rename(x: mut self) needs { alloc }
}
impl named for purse {
    fn label(x: purse) -> str from x needs {} { trim(x.name) }
    fn rename(x: mut purse) needs { alloc } { append(mut x.name, "r") }
}

fn new_tok(live: mut i64) -> tok needs {} {
    live += 1
    tok(n: live)
}
fn end(t: move tok, live: mut i64) needs {} {
    let tok(n) = move t
    _ = n
    live -= 1
}
fn end_two(t: move tok, n: i64, live: mut i64) needs {} { end(move t, mut live) }
fn new_vec(n: i64) -> vec[string] needs { alloc } {
    var v = vec.new[string]()
    for i in 0..n { push(mut v, "item {i}") }
    v
}
fn new_purse(n: i64) -> purse needs { alloc } { purse(cents: n, name: "purse {n}", items: new_vec(n)) }
fn eat[t](x: move t) needs {} { }
fn keep[t](x: move t) -> t needs {} { x }
fn may_fail(n: i64) -> i64 fails bad needs {} { if n % 3 == 0 { fail bad } else { n } }
fn first(v: vec[string]) -> string from v needs {} { v[0] }
fn first_mut(v: mut vec[string]) -> mut string from v needs {} { mut v[0] }
fn found(v: vec[string], n: i64) -> string? from v needs {} { if n < len(v) { some(v[n]) } else { none } }
fn new_maybe(n: i64) -> option[string] needs { alloc } { if n > 1 { some("maybe {n}") } else { none } }
fn wrapped(o: option[string]) -> option[string] from o needs {} { o }
fn either(a: string, b: string, n: i64) -> string from a, b needs {} { if n > 1 { a } else { b } }
fn name_of(p: mut purse) -> mut string from p needs {} { mut p.name }
fn signed(p: mut purse) -> str from p needs { alloc } {
    append(mut p.name, "s")
    trim(p.name)
}
fn run(f: fn(i64) -> i64) -> i64 needs { f } { f(1) + f(2) }
fn change(f: mut fn(i64)) needs { f } {
    f(1)
    f(2)
}
fn once(f: move fn(i64)) needs { f } { f(1) }

access fn items_of(p: mut purse, open: mut i64) -> mut vec[string] from p needs { alloc } {
    open += 1
    yield mut p.items
    clear(mut p.items)
    push(mut p.items, "after")
    open -= 1
}
access fn at(v: mut vec[string], n: i64, open: mut i64) -> mut string? from v needs { alloc } {
    if n >= len(v) { return none }
    open += 1
    defer open -= 1
    yield some(mut v[n])
    push(mut v, "more")
}
access fn peek(v: vec[string], open: mut i64) -> string from v fails bad needs {} {
    if len(v) == 0 { fail bad }
    open += 1
    yield v[0]
    open -= 1
}
iter fn each(v: vec[string], open: mut i64) -> string from v needs {} {
    open += 1
    defer open -= 1
    for s in v { yield s }
}
iter fn each_mut(v: mut vec[string], open: mut i64) -> mut string from v needs { alloc } {
    open += 1
    defer {
        clear(mut v)
        push(mut v, "gone")
        open -= 1
    }
    for i in 0..len(v) { yield mut v[i] }
}
iter fn made(n: i64, open: mut i64) -> string needs { alloc } {
    open += 1
    defer open -= 1
    for i in 0..n { yield "made {i}" }
}
"""

# Type, and expressions that make one from nothing.
MAKERS = {
    "string": ['"ab c"', 'r#"{"a"} \\"#', '"s {n}"', "keep(\"kept {n}\")"],
    "vec[string]": ["new_vec(3)", "new_vec(1)"],
    "purse": ["new_purse(2)"],
    "option[string]": ['some("some {n}")', "none"],
    "buf[string]": ["buf.new[string](4)"],
    "map[string, string]": ["map.new[string, string]()"],
    "dyn[named]": ["dyn[named](new_purse(1))"],
    "tok": ["new_tok(mut live)"],
}
OWNED = list(MAKERS)
# What can be lent from a place of a type: the type lent, how it is written, whether as `mut`, and the condition for it.
# `{x}` is the place. A condition of "else" means that it may be absent.
LENDERS = [
    ("vec[string]", "string", "{x}[0]", None, "len({x}) > 0"),
    ("vec[string]", "string", "{x}[len({x}) - 1]", None, "len({x}) > 0"),
    ("vec[string]", "string", "first({x})", False, "len({x}) > 0"),
    ("vec[string]", "string", "first_mut(mut {x})", True, "len({x}) > 0"),
    ("vec[string]", "string", "found({x}, 1)", False, "else"),
    ("vec[string]", "string", "at(mut {x}, 0, mut open)", True, "else"),
    ("vec[string]", "string", "try peek({x}, mut open)", False, None),
    ("vec[string]", "string", "peek({x}, mut open) catch e { return }", False, None),
    ("string", "string", "either({x}, \"other\", n)", False, None),
    ("purse", "string", "{x}.name", None, None),
    ("purse", "string", "name_of(mut {x})", True, None),
    ("purse", "str", "signed(mut {x})", False, None),
    ("purse", "vec[string]", "{x}.items", None, None),
    ("purse", "vec[string]", "items_of(mut {x}, mut open)", True, None),
    ("map[string, string]", "string", "lookup({x}, \"k\")", False, "else"),
    ("map[string, string]", "string", "entry(mut {x}, \"k\", \"new\")", True, None),
    ("buf[string]", "string", "{x}[0]", None, "len({x}) > 0"),
    ("dyn[named]", "str", "label({x})", False, None),
    ("vec[string]", "gap", "lift(mut {x}, 1)", True, "len({x}) > 1"),
    ("gap", "string", "lifted({x})", False, None),
    ("gap", "string", "{x}[0]", False, None),
    ("string", "str", "trim({x})", False, None),
    ("string", "str", "{x}[0..1]", False, "len({x}) > 1"),
    ("str", "str", "trim({x})", False, None),
]
LOOPS = [
    ("vec[string]", "string", "{x}", None),
    ("vec[string]", "string", "each({x}, mut open)", False),
    ("vec[string]", "string", "each_mut(mut {x}, mut open)", True),
    ("vec[string]", "vec", "chunks(mut {x}, 2)", True),
    ("string", "str", "words({x})", False),
    ("buf[string]", "string", "{x}", None),
    (None, "string", "made(2, mut open)", False),
]
# What an item of a `par for` may do to itself, and how it may fail. What it reads outside is a number.
ITEMS = {"string": ['append(mut {x}, "p")', '{x} = "item {n}"', "eat(copy {x})"], "vec": ['{x}[0] = "part"', "swap(mut {x}, 0, len({x}) - 1)"]}
FAILS = ["if n % 2 == 0 {{ fail bad }}", "_ = try may_fail(n + len({x}))", "if len({x}) > 1 {{ fail bad }}"]
# Functions that have something open when an item fails: a place that is lent, and a function that has to be called. The
# loop stands at one of the marks.
AROUND = [
    ("""access fn late(v: vec[string], n: i64, open: mut i64) -> string from v fails bad needs { alloc, par } {
    if len(v) == 0 { fail bad }
    @
    open += 1
    yield v[0]
    @
    open -= 1
}""", "with s = late(new_vec(round), round, mut open) catch _ { continue } { assert len(s) > 0 }"),
    ("""fn handed(f: move fn(i64), v: vec[string], n: i64) fails bad needs { f, alloc, par } {
    @
    f(1)
}""", """let held = new_tok(mut live)
        handed(fn[move held, mut live](_k: i64) { end(move held, mut live) }, new_vec(round), round) catch _ { }"""),
]
# Changes to a place of a type.
CHANGES = {
    "string": ['append(mut {x}, "+")', '{x} = "new {n}"', 'eat(replace(mut {x}, "swapped"))'],
    "vec[string]": ['push(mut {x}, "pushed")', "clear(mut {x})", "if len({x}) > 0 {{ eat(pop(mut {x})) }}", 'if len({x}) > 0 {{ {x}[0] = "set" }}',
                    "{x} = new_vec(2)", "if len({x}) > 1 {{ swap(mut {x}, 0, 1) }}"],
    "purse": ["{x} = new_purse(1)", "{x}.cents += 1", 'push(mut {x}.items, "in")', "{x}.items = new_vec(1)"],
    "option[string]": ["{x} = none", '{x} = some("other {n}")', "eat(replace(mut {x}, none))"],
    "buf[string]": ['if len({x}) < cap({x}) {{ push(mut {x}, "b") }}', "if len({x}) > 0 {{ eat(pop(mut {x})) }}"],
    "map[string, string]": ['insert(mut {x}, "k", "v {n}")', '_ = remove(mut {x}, "k")'],
    "dyn[named]": ["rename(mut {x})", "{x} = dyn[named](new_purse(2))"],
    "gap": ["pull(mut {x}, 0)", "pull(mut {x}, 1)"],
    "tok": [],
}
READS = {
    "gap": "len(lifted({x}))", "string": "len({x})", "str": "len({x})", "vec[string]": "len({x})", "vec": "len({x})", "purse": "{x}.cents", "option[string]": "len(copy_of({x}))",
    "buf[string]": "len({x})", "map[string, string]": "len({x})", "dyn[named]": "len(label({x}))", "tok": "{x}.n",
}
LIBRARY += paths.LIBRARY
LIBRARY += '\nfn copy_of(o: option[string]) -> string needs { alloc } { match o { some(s) => copy s, none => "" } }\n'


class Var:
    def __init__(self, name, ty, mutable, owned, roots=()):
        self.name, self.ty, self.mutable, self.owned = name, ty, mutable, owned
        # The names it points into, each with whether it may change them.
        self.roots = list(roots)


class Writer:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count, self.lines, self.depth = 0, [], 1
        self.scopes, self.held, self.loops, self.floor, self.fallible = [[]], [], 0, 0, False
        # What a deferred statement uses, and so nobody may give away.
        self.later_used = set()
        # The functions that the statements call, beside the library.
        self.made = []
        # How often to ignore what is known to be refused.
        self.rash = self.r.choice([0.0, 0.01, 0.05])
        # Whether `one_side` does what is refused, in a program that may do nothing else wrong.
        self.early = self.r.random() < 0.1

    def put(self, text):
        self.lines.append("    " * self.depth + text)

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def pick(self, want, change=False, owned=False):
        """A visible variable, mostly one that may be used like this here."""
        rash = self.r.random() < self.rash
        def free(v):
            held = [m for n, m in self.held if n == v.name]
            return not (any(held) or (held and change))
        # A loop may not move what is outside of it, and a `tok` moved in one branch only is refused.
        near = self.scopes[self.floor:] if owned and not rash else self.scopes
        fit = [v for s in near for v in s if (not owned or rash or v.ty != "tok" or len(self.scopes) < 3 or s is self.scopes[-1]) and (want is None or v.ty == want) and (rash or (free(v) and (v.mutable or not change or owned) and (v.owned or not owned)))]
        return self.r.choice(fit) if fit else None

    def block(self, size, binds=(), holds=(), tail=None):
        held = len(self.held)
        self.held += holds
        self.scopes.append(list(binds))
        self.depth += 1
        watched = [(v, self.name("was")) for v in binds if not v.owned and not v.mutable and v.ty in ("string", "str")]
        for v, was in watched:
            self.put(f"let {was} = copy {v.name}")
        left = self.body(size)
        if not left:
            for v, was in watched:
                self.put(f"assert {v.name} == {was}")
            if tail:
                self.put(tail)
        self.depth -= 1
        # What this scope still owns and must use up.
        self.scopes.pop()
        del self.held[held:]
        return left

    def body(self, size, ends=True):
        """Statements. Says whether the last one leaves. Without `ends` a value comes last, whose arms end what is linear."""
        for _ in range(size):
            kind = self.r.choices(list(STATEMENTS), [s[1] for s in STATEMENTS.values()])[0]
            if STATEMENTS[kind][0](self, size):
                return True
        # Linear values end here, unless a `defer` does it.
        for v in list(self.scopes[-1]):
            if ends and v.ty == "tok" and v.owned and self.r.random() > self.rash:
                self.put(f"end(move {v.name}, mut live)")
                self.scopes[-1].remove(v)
        return False

    # ---- statements

    def make(self, _):
        ty = self.r.choice(OWNED)
        mutable = self.r.random() < 0.7
        x = self.name("x")
        self.put(f"{'var' if mutable else 'let'} {x}: {ty} = {self.r.choice(MAKERS[ty])}")
        self.scopes[-1].append(Var(x, ty, mutable, True))
        if ty == "tok" and self.r.random() < 0.4:
            self.put(f"defer end(move {x}, mut live)")
            self.scopes[-1].pop()

    def change(self, _):
        if v := self.pick(None, change=True):
            if CHANGES.get(v.ty):
                self.put(self.r.choice(CHANGES[v.ty]).replace("{x}", v.name).replace("{{", "{").replace("}}", "}"))

    def read(self, _):
        if v := self.pick(None):
            self.put(f"n = (n + {READS[v.ty].replace('{x}', v.name)}) % 7")

    def move(self, _):
        if v := self.pick(None, change=True, owned=True):
            use = self.r.random()
            if v.ty == "tok":
                self.put(f"end(move {v.name}, mut live)")
            elif use < 0.6:
                self.put(f"eat(move {v.name})")
            elif use < 0.8:
                self.put(f"once(fn[move {v.name}](k: i64) {{ {v.name + ' = ' + self.r.choice(MAKERS[v.ty]) if v.mutable and v.ty in MAKERS else 'eat(move ' + v.name + ')'} }})")
            else:
                x = self.name("x")
                self.put(f"var {x} = move {v.name}")
                self.scopes[-1].append(Var(x, v.ty, True, True))
            for s in self.scopes:
                if v in s and self.r.random() > self.rash:
                    s.remove(v)

    def put_back(self, _):
        if (v := self.pick(None, change=True, owned=True)) and v.ty != "tok" and v.mutable:
            self.put(f"{v.name} = keep(move {v.name})")

    def lend(self, size):
        of, ty, text, marked, needs = self.r.choice(LENDERS)
        mutable = marked if marked is not None else self.r.random() < 0.5
        v = self.pick(of, change=mutable or "mut {x}" in text)
        if not v or ("try" in text and not self.fallible):
            return
        x, text = self.name("r"), text.replace("{x}", v.name).replace("{ return }", f"{{ return {self.result()} }}")
        bind = Var(x, ty, mutable, False, [(v.name, mutable)])
        plain = needs != "else" and not any(o in text for o in ("open)", "try", "catch"))
        guard = needs and needs != "else"
        if plain and not guard and not mutable and self.r.random() < 0.4:
            # A name for the rest of this scope.
            self.put(f"let {x} = {text}")
            self.scopes[-1].append(bind)
            self.held.append((v.name, False))
            return
        if guard:
            self.put(f"if {needs.replace('{x}', v.name)} {{")
            self.depth += 1
        value = self.r.random() < 0.3 and needs != "else"
        self.put(f"{'n = ' if value else ''}with {'mut ' if mutable else ''}{x} = {text} {{")
        left = self.block(size // 2, [bind], [(v.name, mutable)], tail=f"{READS[ty].replace('{x}', x)}" if value else None)
        if needs == "else":
            self.put("} else {")
            left &= self.block(size // 3)
        self.put("}")
        if guard:
            self.depth -= 1
            self.put("}")
        return left and not guard

    def halves(self, size):
        if v := self.pick("vec[string]", change=True):
            a, b = self.name("r"), self.name("r")
            both = self.r.random() < 0.5
            self.put(f"if len({v.name}) > 1 {{ with mut {a}, mut {b} = {'split' if both else 'pair'}(mut {v.name}, {'1' if both else '0, 1'}) {{")
            ty = "vec" if both else "string"
            self.block(size // 2, [Var(a, ty, True, False), Var(b, ty, True, False)], [(v.name, True)])
            self.put("} }" if both else "} else { } }")

    def loop(self, size):
        of, ty, text, marked = self.r.choice(LOOPS)
        mutable = marked if marked is not None else self.r.random() < 0.5
        v = self.pick(of, change=mutable) if of else None
        if of and not v:
            return
        x = self.name("r")
        self.put(f"for {'mut ' if mutable else ''}{x} in {text.replace('{x}', v.name if v else '')} {{")
        self.loops, self.floor, floor = self.loops + 1, len(self.scopes), self.floor
        self.block(size // 2, [Var(x, ty, mutable, False)], [(v.name, mutable)] if v else [])
        self.loops, self.floor = self.loops - 1, floor
        self.put("}")

    def cores(self, _):
        mutable = self.r.random() < 0.5
        if v := self.pick(self.r.choice(["vec[string]", "buf[string]"]), change=mutable):
            pieces = mutable and v.ty == "vec[string]" and self.r.random() < 0.3
            return self.par(self.name("r"), "vec" if pieces else "string", f"chunks(mut {v.name}, 2)" if pieces else v.name, mutable)
        self.par(self.name("r"), "i64", "0..n", False)

    def par(self, x, ty, over, mutable):
        """A loop whose items run on every core. One that leaves something open is refused, so it fails a little less often then."""
        does = self.r.choices(ITEMS[ty] if mutable else ["_ = {x}" if ty == "i64" else "_ = len({x})"], k=self.r.randrange(1, 3))
        open_ = any(v.ty == "tok" and v.owned for s in self.scopes for v in s)
        if self.fallible and self.r.random() < (0.4 if open_ else 0.5):
            does.insert(self.r.randrange(len(does) + 1), self.r.choice(FAILS[:1] if ty == "i64" else FAILS))
        if self.r.random() < self.rash:
            does.append("n += 1")
        # The place of an item is a number, and changes nothing about what may be done with the item.
        place = f"{self.name('i')}, " if over != "0..n" and self.r.random() < 0.3 else ""
        self.put(f"par for {place}{'mut ' if mutable else ''}{x} in {over} {{")
        for text in does:
            self.put("    " + text.replace("{x}", x).replace("{{", "{").replace("}}", "}"))
        self.put("}")

    def around(self):
        """A function with a loop in it that may fail while something is open, and a call of it."""
        text, call = self.r.choice(AROUND)
        marks = text.count("@")
        chosen = self.r.randrange(marks)
        fails = self.r.random() < (0.5 if chosen < marks - 1 else 0.2)
        parts = text.split("    @\n")
        self.lines, self.scopes, self.fallible, lines = [], [[]], fails, self.lines
        self.par("s", "string", "v", False)
        if fails and not any("bad" in l or "try" in l for l in self.lines):
            self.lines[1:1] = ["        " + self.r.choice(FAILS).replace("{x}", "s").replace("{{", "{").replace("}}", "}")]
        loop, self.lines = "\n".join(self.lines) + "\n", lines
        return parts[0] + "".join((loop if i == chosen else "") + p for i, p in enumerate(parts[1:])), call

    def branch(self, size):
        self.put(f"if n % 2 == {self.r.randrange(2)} {{")
        def arm(size):
            """Whether it left, and what is there after it. The other arm starts with what was there before."""
            before = [list(s) for s in self.scopes]
            left = self.block(size)
            after, self.scopes = self.scopes, before
            return left, before if left or self.r.random() < self.rash else after
        left, after = arm(size // 2)
        other = self.r.random() < 0.5
        if other:
            self.put("} else {")
            also, kept = arm(size // 3)
            left &= also
            after = [[v for v in s if v in t] for s, t in zip(after, kept)]
        self.scopes = after
        self.put("}")
        return left and other

    def scope(self, size):
        self.put("{")
        left = self.block(size // 2)
        self.put("}")
        return left

    def later(self, _):
        v = self.pick(None, change=True)
        if not v:
            return
        word = "errdefer" if self.fallible and self.r.random() < 0.5 else "defer"
        if v.ty == "tok" and v.owned:
            self.put(f"{word} end(move {v.name}, mut live)")
            if word == "defer":
                for s in self.scopes:
                    if v in s:
                        s.remove(v)
        elif CHANGES.get(v.ty):
            text = self.r.choice(CHANGES[v.ty]).replace("{x}", v.name).replace("{{", "{").replace("}}", "}")
            self.put(f"{word} {{ {text} }}")
            self.later_used.add(v.name)

    def clean_up(self, _):
        """An `errdefer` that uses something up. It may be gone before that, or go afterwards and get a new value."""
        v = self.pick(None, change=True, owned=True) if self.fallible else None
        if not v:
            return
        use = f"end(move {v.name}, mut live)" if v.ty == "tok" else f"eat(move {v.name})"
        before = self.r.random() < 2 * self.rash
        after = not before and self.r.random() < 0.6
        for line in [use] * before + [f"errdefer {use}"] + [use] * after:
            self.put(line)
        if before or after:
            home = next(s for s in self.scopes if v in s)
            home.remove(v)
            self.attempt(None)
            if v.mutable and v.ty in MAKERS and self.r.random() < 0.6:
                self.put(f"{v.name} = {self.r.choice(MAKERS[v.ty])}")
                home.append(v)
        self.attempt(None)

    def match_new(self, size):
        """What nobody has is consumed, and what `wrapped` lends only looks like that."""
        x, lent = self.name("r"), self.r.random() < 0.5
        v = self.pick("option[string]")
        if lent and not v:
            v = Var(self.name("x"), "option[string]", False, True)
            self.put(f"let {v.name}: {v.ty} = new_maybe(n + 1)")
            self.scopes[-1].append(v)
        steals = lent and self.r.random() < 0.3
        self.put(f"match {f'wrapped({v.name})' if lent else self.r.choice(['some("some {n}")', 'new_maybe(n)'])} {{ some({x}) => {{")
        if steals:
            self.put(f"eat(move {x})")
        left = self.block(size // 2, [] if steals else [Var(x, "string", False, not lent)], [(v.name, False)] if lent else [])
        self.put("}, none => {")
        left &= self.block(size // 3)
        self.put("} }")
        if steals and not left:
            self.put(f"n += match {v.name} {{ some({x}) => len({x}), none => 0 }}")
        return left

    def match(self, size):
        if self.r.random() < 0.4:
            return self.match_new(size)
        mode = self.r.choice(["", "mut ", "move "])
        if v := self.pick("option[string]", change=bool(mode), owned=mode == "move "):
            x = self.name("r")
            self.put(f"match {mode}{v.name} {{ some({x}) => {{")
            moved = mode == "move "
            if moved:
                for s in self.scopes:
                    if v in s:
                        s.remove(v)
            left = self.block(size // 2, [Var(x, "string", mode == "mut ", moved)], [] if moved else [(v.name, mode == "mut ")])
            self.put("}, none => {")
            left &= self.block(size // 3)
            self.put("} }")
            return left

    def closure(self, size):
        v = self.pick(None, change=True)
        saved, self.loops, self.floor, fallible, self.fallible = (self.loops, self.floor), 0, 0, self.fallible, False
        if v and CHANGES.get(v.ty) and self.r.random() < 0.7:
            k = self.name("k")
            self.put(f"{self.r.choice(['change', 'once'])}(fn[mut {v.name}]({k}: i64) {{")
            around, self.scopes = self.scopes, [[v]]
            self.depth += 1
            self.change(size)
            self.depth -= 1
            self.scopes = around
            self.put("})")
        elif v:
            k = self.name("k")
            self.put(f"n = run(fn({k}: i64) {{ {k} + {READS[v.ty].replace('{x}', v.name)} }}) % 7")
        (self.loops, self.floor), self.fallible = saved, fallible

    def leave(self, _):
        ways = [("return", 1)] + [("break", 3), ("continue", 2)] * bool(self.loops) + [("fail bad", 3)] * self.fallible
        way = self.r.choices([w[0] for w in ways], [w[1] for w in ways])[0]
        # Everything linear in sight must be gone, so far as this leaves it.
        inner = self.scopes if way in ("return", "fail bad") else self.scopes[-1:]
        # The arms of a value do that themselves.
        if not (way == "return" and self.gives) and any(v.ty == "tok" and v.owned for s in inner for v in s) and self.r.random() > self.rash:
            return
        if self.depth > 1:
            self.put(f"return {self.result()}" if way == "return" else way)
            return True

    def arms(self, depth):
        """A value that leaves the function, made in one of several arms, which do not meet again."""
        kind = self.r.choice(["if", "if", "match", "match", "plain"]) if depth else "plain"
        if kind == "if":
            return f"if n % 2 == {self.r.randrange(2)} {{ {self.arms(depth - 1)} }} else {{ {self.arms(depth - 1)} }}"
        saved = [list(s) for s in self.scopes]
        of = self.pick("option[string]", owned=True) if kind == "match" else None
        if of:
            x = self.name("r")
            for s in self.scopes:
                if of in s:
                    s.remove(of)
            other = self.arms(depth - 1)
            self.scopes[-1].append(Var(x, "string", False, True))
            some = self.arms(depth - 1)
            self.scopes = saved
            return f"match move {of.name} {{ some({x}) => {{ {some} }}, none => {{ {other} }} }}"
        # It leaves anyway, so it may move what is further out.
        fit = [v for s in self.scopes for v in s if v.ty == self.gives and v.owned and (v.name not in self.later_used or self.r.random() < self.rash)]
        gone = self.r.choice(fit) if fit and self.r.random() < 0.8 else None
        ends = [f"end(move {v.name}, mut live)" for s in self.scopes for v in s if v.ty == "tok" and v.owned and v is not gone and self.r.random() > 4 * self.rash]
        return "\n".join([*ends, gone.name if gone else self.r.choice(MAKERS[self.gives])])

    def result(self):
        """What `go` gives, or lends, when it does."""
        if self.gives:
            if self.r.random() < 0.5:
                x = self.name("x")
                self.put(f"let {x} = new_tok(mut live)")
                self.scopes[-1].append(Var(x, "tok", False, True))
            value = self.arms(2)
            return f"{{ {value} }}" if value.startswith("end(") else value
        if not self.lends:
            return ""
        near = [v.name for s in self.scopes for v in s if v.ty in ("string", "str") and (v in self.scopes[0] or v.roots or self.r.random() < self.rash)]
        return f"trim({self.r.choice(near)})" if near else '""'

    def hoist(self, size):
        """A reference that a block hands on to what is around it."""
        of, ty, text, marked, needs = self.r.choice([l for l in LENDERS if l[3] is not True and l[4] is None and "try" not in l[2] and "mut {x}" not in l[2]])
        v = self.pick(of)
        if not v:
            return
        x, y, was = self.name("r"), self.name("r"), self.name("was")
        self.put(f"let {y} = with {x} = {text.replace('{x}', v.name).replace('{ return }', f'{{ return {self.result()} }}')} {{")
        left = self.block(size // 3, [Var(x, ty, False, False)], [(v.name, False)], tail=f"trim({x})" if ty in ("string", "str") else '""')
        self.put("}")
        if left:
            return True
        self.put(f"let {was} = copy {y}")
        self.scopes[-1].append(Var(y, "str", False, False))
        self.held.append((v.name, False))
        self.later_used.add(v.name)
        # Checked when the function ends, unless something leaves first.
        self.put(f"defer {{ assert {y} == {was} }}")

    def one_side(self, _):
        """One arm gives a text away, and the value of the other points into a text. Were that the same, it would be dropped too early."""
        v = self.pick("string", change=True, owned=True)
        near = [w for s in self.scopes for w in s if w.ty == "string" and (w is v) == self.early]
        if not v or v.name in self.later_used or not near:
            return
        w, y, was = self.r.choice(near), self.name("r"), self.name("was")
        arms = [f"eat(move {v.name})\n\"\"", f"trim({w.name})"]
        self.r.shuffle(arms)
        self.put(f"let {y}: str = if n % 2 == 0 {{ {arms[0]} }} else {{ {arms[1]} }}")
        self.put(f"let {was} = copy {y}")
        for s in self.scopes:
            if v in s:
                s.remove(v)
        self.scopes[-1].append(Var(y, "str", False, False))
        self.held.append((w.name, False))
        self.later_used.add(w.name)
        self.put(f"defer {{ assert {y} == {was} }}")

    def two(self, _):
        if self.fallible or self.r.random() < 0.5:
            self.put(f"end_two(new_tok(mut live), {'try may_fail(n + 1)' if self.r.random() < self.rash else 'n'}, mut live)")

    def attempt(self, _):
        if self.fallible and (self.r.random() < self.rash or not any(v.ty == "tok" and v.owned for s in self.scopes for v in s)):
            self.put("n = try may_fail(n + 1)")
        else:
            self.put(f"n = may_fail(n + 1) catch e{self.name('')} {{ {self.r.choice(['0', '1'])} }}")

    # ---- the whole program

    def program(self):
        """A function that takes some of what it uses, and a test that calls it with fresh values."""
        params = [Var(self.name("p"), self.r.choice(OWNED[:-1]), False, False) for _ in range(self.r.randrange(3))]
        written, args = [], []
        makes = []
        for p in params:
            mode = self.r.choice(["", "mut ", "move "])
            p.mutable, p.owned = mode != "", mode == "move "
            written.append(f"{p.name}: {mode}{p.ty}")
            a = self.name("a")
            makes.append(f"    var {a}: {p.ty} = {self.r.choice(MAKERS[p.ty])}")
            args.append(f"{mode}{a}")
        self.fallible = self.r.random() < 0.6
        lenders = [p.name for p in params if not p.owned or self.r.random() < self.rash]
        self.lends = bool(lenders) and self.r.random() < 0.5
        self.gives = self.r.choice(["string", "string", "vec[string]", "purse", "tok"]) if not self.lends and self.r.random() < 0.6 else None
        if self.r.random() < self.rash:
            lenders = lenders[:1]
        self.scopes = [params]
        self.scopes.append([])
        start = f"fn go({', '.join(written + ['start: i64', 'live: mut i64', 'open: mut i64'])}){' -> str from ' + ', '.join(lenders) if self.lends else f' -> {self.gives}' if self.gives else ''}{' fails bad' * self.fallible} needs {{ alloc, par }} {{"
        self.put("var n = start")
        if not self.body(self.r.randrange(5, 25), not self.gives) and (self.lends or self.gives):
            self.put(self.result())
        call = f"go({', '.join(args + ['round', 'mut live', 'mut open'])})"
        test = ["test \"go\" {", "    var live = 0", "    var open = 0", *["    var n = 0"] * bool(self.gives), "    for round in 0..4 {"]
        test += ["    " + m.replace("{n}", "{round}") for m in makes]
        if self.lends:
            changed = [f"            {self.r.choice(CHANGES[p.ty]).replace('{x}', a.split()[-1]).replace('{{', '{').replace('}}', '}').replace('{n}', '{round}')}" for p, a in zip(params, args) if p.name not in lenders]
            test += [f"        with got = {call}{' catch e { continue }' if self.fallible else ''} {{", "            let was = copy got", *changed, "            assert got == was", "        }"]
        elif self.gives:
            test += [f"        let got = {call}{' catch e { continue }' if self.fallible else ''}", f"        n = {READS[self.gives].replace('{x}', 'got')}", *["        end(move got, mut live)"] * (self.gives == "tok")]
        else:
            test += [f"        {call} catch _ {{ }}" if self.fallible else f"        {call}"]
        around = ""
        if self.r.random() < 0.2:
            around, call = self.around()
            test += [f"        {call}"]
        test += ["        assert live == 0", "        assert open == 0", "    }", "}"]
        return "\n".join([LIBRARY, *self.made, around, start] + self.lines + ["}"] + test) + "\n"


STATEMENTS = {
    "make": (Writer.make, 7), "change": (Writer.change, 8), "read": (Writer.read, 3), "move": (Writer.move, 3), "put_back": (Writer.put_back, 1),
    "lend": (Writer.lend, 12), "halves": (Writer.halves, 2), "loop": (Writer.loop, 6), "branch": (Writer.branch, 4), "scope": (Writer.scope, 2),
    "later": (Writer.later, 4), "clean_up": (Writer.clean_up, 3), "match": (Writer.match, 3), "closure": (Writer.closure, 4), "leave": (Writer.leave, 3), "hoist": (Writer.hoist, 3), "one_side": (Writer.one_side, 2), "two": (Writer.two, 1), "attempt": (Writer.attempt, 3),
    "cores": (Writer.cores, 5), "path": (lambda w, _: paths.statement(w), 4),
}


def broken(model, path):
    """What is wrong with a run of a program with tasks, if anything is."""
    if isinstance(model, tasks.Program) and (wrong := model.broken(RUNS)):
        return wrong
    if isinstance(model, PRYING):
        return unequal(path, int(path.stem) // KINDS % 4 == 0)
    for seed in SEEDS:
        try:
            ran = subprocess.run([WAVE, "run", "--seed", str(seed), path], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            if isinstance(model, signs.Program):
                return None  # Its functions call each other more often than is worth waiting for.
            raise
        said, trap = ran.stdout.splitlines(), ran.stderr.partition(": trap: ")[2].split("\n")[0]
        if ran.returncode not in (0, 101) or "internal error" in ran.stderr or "panicked" in ran.stderr:
            return f"seed {seed}: {ran.stderr}"
        if isinstance(model, signs.Program):
            # It has one task at a time, so another seed would show nothing new.
            return f"it traps: {trap}" if trap else model.broken(ran.stderr)
        if isinstance(model, turns.Program) and (said, trap) != (must := turns.Run(model.body, seed).all()):
            at = next((i for i, (a, b) in enumerate(zip(said, must[0])) if a != b), min(len(said), len(must[0])))
            return f"seed {seed}: line {at + 1} is {said[at:at + 1]} and must be {must[0][at:at + 1]}, and it ends with {trap!r} and must with {must[1]!r}"


def unequal(path, compiled):
    """Whether what the names say, interpreted or compiled with the sanitizers, is not what the generator knows. The C
    compiler takes its time, so only some are `compiled`."""
    built = path.with_suffix("")
    for command in ([WAVE, "run", path], *[[WAVE, "build", "--sanitize", path, "-o", built], [built]] * compiled):
        ran = subprocess.run(command, capture_output=True, text=True, timeout=120, errors="replace")
        if ran.returncode:
            built.unlink(missing_ok=True)
            return f"{command[1] if len(command) > 1 else 'compiled'}: {ran.stdout}{ran.stderr}"
    built.unlink(missing_ok=True)


ITEM = re.compile(r"(import|pub|type|const|interface|impl|access|iter|fn|extern|test)\b")


def shuffled(source, seed):
    """The same declarations in another order. Each starts with its word at the start of a line, outside all braces."""
    parts, deep = [""], 0
    for line in source.splitlines(keepends=True):
        if deep == 0 and ITEM.match(line):
            parts.append("")
        parts[-1] += line
        # The braces of a value in a text come in pairs too.
        deep += line.count("{") - line.count("}")
    random.Random(seed).shuffle(parts)
    return "\n".join(parts)


def codes_in(text):
    return [l.split(": ", 1)[1].split()[0] for l in text.split("\n") if ": E" in l]


def said(path, model):
    """What a run says, without the places in the source."""
    ran = subprocess.run([WAVE, "run", "--seed", "1", path], capture_output=True, text=True, timeout=60)
    err = re.sub(r"\b\d+:\d+\b", "", ran.stderr.replace(str(path), ""))
    if isinstance(model, signs.Program):
        # Constants, examples and tried inputs come before `main`, one declaration after the other.
        err = err[err.index(f": +{model.main}\n"):]
    return ran.returncode, ran.stdout, err


def ordered(source, path, seed, errors, model):
    """What another order of the declarations changes, if anything."""
    other = path.with_name(f"{seed}-shuffled.wave")
    other.write_text(shuffled(source, seed))
    out = subprocess.run([WAVE, "check", other], capture_output=True, text=True, timeout=60)
    codes = codes_in(out.stdout + out.stderr)
    if sorted(codes) != sorted(errors):
        return f"{other}: in another order it is refused with {codes}, and not with {errors}"
    try:
        if model and not errors and (a := said(path, model)) != (b := said(other, model)):
            at = len(os.path.commonprefix([str(a), str(b)]))
            return f"{other}: in another order it says {str(b)[at:at + 300]!r}, and not {str(a)[at:at + 300]!r}"
    except subprocess.TimeoutExpired:
        pass  # As in `broken`.
    other.unlink()


def attempt(seed, folder):
    model = {1: turns.Program, 2: signs.Program, 3: tasks.Program, 4: patterns.Program, 5: views.Program}.get(seed % KINDS, lambda _: None)(seed)
    source = model.text if model else Writer(seed).program()
    path = Path(folder) / f"{seed}.wave"
    path.write_text(source)
    out = subprocess.run([WAVE, "check", path], capture_output=True, text=True, timeout=60)
    text = out.stdout + out.stderr
    hole = "internal error" in text or "panicked" in text or "assertion is false" in text
    errors = codes_in(text)
    passed = bool(model) and out.returncode == 0
    if passed and (wrong := broken(model, path)):
        hole, text = True, wrong
    if errors and isinstance(model, signs.Program) and model.honest():
        hole = True
    # It is refused exactly when it pries.
    if isinstance(model, PRYING) and (out.returncode != 0) != model.pries:
        hole = True
    if not hole and seed // KINDS % 3 == 0 and (wrong := ordered(source, path, seed, errors, model)):
        hole, text = True, wrong
    if not hole:
        path.unlink()
    return seed, hole, out.returncode == 0, passed, errors, text


def main():
    seconds, seed = (int(a) for a in (sys.argv[1:] + ["50", "0"][len(sys.argv) - 1:]))
    folder = tempfile.mkdtemp(prefix="wave-holes-")
    end = time.time() + seconds
    tried = accepted = ran = played = 0
    codes, holes, kinds = {}, [], [0] * KINDS

    def so_far():
        return f"{tried} programs tried, {ran} accepted by the checks and run, {accepted} of them without a trap, and {played} with tasks, signatures, patterns or views accepted and played through; {len(holes)} holes"

    told = time.time()
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end:
            for s, hole, ok, passed, errors, text in pool.map(lambda s: attempt(s, folder), range(seed, seed + 200)):
                tried += 1
                accepted += ok
                kinds[s % KINDS] += ok
                played += passed
                # A trap that the program earned, such as an index past the end, comes after the checks.
                ran += ok or errors == ["E0613"]
                for code in set(errors):
                    codes[code] = codes.get(code, 0) + 1
                if hole:
                    holes.append((s, text))
            seed += 200
            if time.time() - told > EVERY:
                print(f"up to seed {seed}: {so_far()}", flush=True)
                told = time.time()
    print("refused with:", ", ".join(f"{c} {n}" for c, n in sorted(codes.items(), key=lambda c: -c[1])))
    if not all(kinds):
        # A kind that the checker always refuses tests nothing.
        print("accepted of each kind:", kinds)
    if not holes:
        os.rmdir(folder)
    return verdict.over(all(kinds), [f"--- {folder}/{s}.wave\n{text.strip()[:800]}" for s, text in holes[:5]], so_far())


if __name__ == "__main__":
    sys.exit(main())
