#!/usr/bin/env python3
"""Puts every construct of the language inside every other one, and runs what the checker accepts.

    python3 tools/shapes.py [SECONDS] [SEED]     # 60 seconds from a random seed; a finding is kept and named
    python3 tools/shapes.py one SEED             # the program of that seed, as it is written
    python3 tools/shapes.py mistakes             # switches off some checks of the memory rules; each must be found

Each program holds many small functions that do not know each other. Function `go7` is made for one pair of `KINDS`, the
second somewhere inside the first, so that a rare pair is drawn as often as a common one. What it uses is whatever is in
sight: it gives a variable away or changes it without asking whether it still may. Those that the checker refuses are left
out, and the rest runs interpreted and compiled with sanitizers. Both must say the same, nothing may be used after its end,
what is lent stays as it was, and each linear value is ended once. Eight types of each program are put together at random.
"""
import os, random, re, shutil, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import cache

import verdict

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target/debug/wave"
JOBS = int(os.environ.get("JOBS", 2))
# How many functions a program has. Most are refused, and one look at all of them costs little more than at one.
MANY = 60

HEAD = """import channel
import clock
import fs
import net
import term
type bad = enum { bad(string), odd(i64) } derives show
type dot = copy struct { x: i64, at: array[i64, 3] } derives show, eq
type rec = struct { name: string, n: i64, items: vec[string] } derives show, eq
type kind = enum { word(string), both(rec, option[string]), deep(box[kind]), blank } derives show, eq
type tok = linear struct { n: i64, name: string }
type way = linear enum { idle, busy(tok), twice(tok, box[way]) }
type pack = linear struct { t: tok, d: rec }
type desk = linear struct { t: tok, files: vec[fs.file], last: option[fs.file], note: string }
type seat = linear enum { nobody, one(fs.file), pair(box[desk], net.listener) }
interface hold {
    fn hold_see(x: self) needs { alloc, io.term, par }
    fn hold_bump(x: mut self, n: i64) needs { alloc, io.term, par }
    fn hold_end(x: move self) needs { alloc, io.term, par }
}
interface thing {
    fn title(x: self) -> str from x needs {}
    fn poke(x: mut self, s: str) needs { alloc }
    fn part(x: mut self) -> mut string from x needs {}
    fn finish(x: move self) -> string needs { alloc }
}
impl thing for rec {
    fn title(x: rec) -> str from x needs {} { x.name }
    fn poke(x: mut rec, s: str) needs { alloc } { append(mut x.name, s) }
    fn part(x: mut rec) -> mut string from x needs {} { mut x.items[0] }
    fn finish(x: move rec) -> string needs { alloc } { "{x}" }
}
impl thing for string {
    fn title(x: string) -> str from x needs {} { x }
    fn poke(x: mut string, s: str) needs { alloc } { x = "{x}{s}" }
    fn part(x: mut string) -> mut string from x needs {} { mut x }
    fn finish(x: move string) -> string needs {} { x }
}
fn new_list(n: i64) -> vec[string] needs { alloc } {
    var v = vec.new[string]()
    for i in 0..2 { push(mut v, "item {n} {i}") }
    v
}
fn new_rec(n: i64) -> rec needs { alloc } { rec(name: "rec {n}", n: n, items: new_list(n)) }
fn new_kind(n: i64) -> kind needs { alloc } { if n % 3 == 0 { word("word {n}") } else if n % 3 == 1 { both(new_rec(n), some("opt {n}")) } else { deep(box word("deep {n}")) } }
fn new_map(n: i64) -> map[string, rec] needs { alloc } {
    var m = map.new[string, rec]()
    insert(mut m, "k", new_rec(n))
    m
}
fn new_recs(n: i64) -> vec[rec] needs { alloc } {
    var v = vec.new[rec]()
    push(mut v, new_rec(n))
    push(mut v, new_rec(n + 1))
    v
}
fn new_things(n: i64) -> vec[dyn[thing]] needs { alloc } {
    var v = vec.new[dyn[thing]]()
    push(mut v, dyn[thing](new_rec(n)))
    push(mut v, dyn[thing]("text {n}"))
    v
}
fn new_tok(n: i64) -> tok needs { alloc, io.term } {
    term.print("+{n}")
    tok(n: n, name: "tok {n}")
}
fn end(t: move tok) needs { alloc, io.term } {
    term.print("-{t.n} {t.name}")
    let tok(_n, name) = move t
    _ = len(name)
}
fn end_box(b: move box[tok]) needs { alloc, io.term } {
    term.print("-{b.n} {b.name}")
    let tok(_, name) = move b
    look(name)
}
fn new_files(n: i64) -> vec[fs.file] needs { alloc, io.term, suspend, io.fs.read } {
    var v = vec.new[fs.file]()
    defer await end_files(move v)
    for _ in 0..n {
        match catch await fs.open("/etc/hosts") { ok(f) => push(mut v, move f), err(e) => term.print("{e}") }
    }
    replace(mut v, vec.new())
}
fn new_desk(n: i64) -> desk needs { alloc, io.term, suspend, io.fs.read } {
    var files = await new_files(1 + n % 3)
    let last = if n % 2 == 0 and len(files) > 0 { some(pop(mut files)) } else { none }
    desk(t: new_tok(n), files: move files, last: move last, note: "note {n}")
}
fn new_seats(n: i64) -> vec[seat] needs { alloc, io.term, suspend, io.fs.read, io.net.listen } {
    var v = vec.new[seat]()
    defer await end_seats(move v)
    push(mut v, nobody)
    match catch await fs.open("/etc/hosts") { ok(f) => push(mut v, one(move f)), err(e) => term.print("{e}") }
    if n % 2 == 1 {
        match catch await net.listen("127.0.0.1:0") { ok(l) => push(mut v, pair(box desk(t: new_tok(n + 20), files: vec.new(), last: none, note: "both"), move l)), err(e) => term.print("{e}") }
    }
    replace(mut v, vec.new())
}
fn end_files(v: move vec[fs.file]) needs { suspend } { await drain(move v, fn(f: move fs.file) { await close(move f) }) }
fn end_desk(d: move desk) needs { alloc, io.term, suspend } {
    let desk(t, files, last, note) = move d
    end(move t)
    defer match move last { some(f) => await close(move f), none => {} }
    await end_files(move files)
    look(note)
}
fn end_seats(v: move vec[seat]) needs { alloc, io.term, suspend } {
    await drain(move v, fn(s: move seat) {
        match move s {
            nobody => {},
            one(f) => await close(move f),
            pair(d, l) => {
                defer await close(move l)
                await end_desk(move d)
            },
        }
    })
}
fn end_named(t: move tok, s: string) needs { alloc, io.term } {
    look(s)
    end(move t)
}
fn end_way(w: move way) needs { alloc, io.term } {
    match move w {
        idle => {},
        busy(t) => end(move t),
        twice(t, more) => {
            end(move t)
            end_way(move more)
        },
    }
}
fn end_pack(p: move pack) needs { alloc, io.term } {
    let pack(t, d) = move p
    end(move t)
    look(d.name)
}
fn end_maybe(o: move option[tok]) needs { alloc, io.term } { match move o { some(t) => end(move t), none => {} } }
fn end_toks(v: move vec[tok]) needs { alloc, io.term } { drain(move v, fn(t: move tok) { end(move t) }) }
fn new_toks(n: i64) -> vec[tok] needs { alloc, io.term } {
    var v = vec.new[tok]()
    push(mut v, new_tok(n))
    push(mut v, new_tok(n + 100))
    v
}
fn new_text(n: i64) -> option[string] needs { alloc } { if n % 2 == 0 { some("maybe {n}") } else { none } }
fn new_texts(n: i64) -> option[vec[string]] needs { alloc } { if n % 2 == 0 { some(new_list(n)) } else { none } }
fn new_result(n: i64) -> result[rec, string] needs { alloc } { if n % 2 == 0 { ok(new_rec(n)) } else { err("err {n}") } }
fn new_maybe(n: i64) -> option[tok] needs { alloc, io.term } { if n % 2 == 0 { some(new_tok(n)) } else { none } }
fn new_way(n: i64) -> way needs { alloc, io.term } { if n % 3 == 0 { busy(new_tok(n)) } else if n % 3 == 1 { twice(new_tok(n), box busy(new_tok(n + 50))) } else { idle } }
fn eat[t](x: move t) needs {} { }
fn keep[t: any](x: move t) -> t needs {} { x }
fn look(x: str) needs { alloc, io.term } { term.print("see {x}") }
fn two(a: string, b: string) -> string needs { alloc } { "{a}&{b}" }
fn taken(a: string, b: move string) -> string needs { alloc } { "{a}@{b}" }
fn risky(n: i64) -> string fails bad needs { alloc } {
    if n % 3 == 1 { fail bad("risk {n}") }
    if n % 5 == 4 { fail odd(n) }
    "ok {n}"
}
fn first(v: vec[string]) -> string from v needs {} { v[0] }
fn first_mut(v: mut vec[string]) -> mut string from v needs {} { mut v[0] }
fn row(v: vec[rec], i: i64) -> rec from v needs {} { v[i] }
fn row_mut(v: mut vec[rec]) -> mut rec from v needs {} { mut v[0] }
fn found(v: vec[string], n: i64) -> string? from v needs {} { if n % 2 == 0 { some(v[0]) } else { none } }
fn found_mut(v: mut vec[string], n: i64) -> mut string? from v needs {} { if n % 2 == 0 { some(mut v[0]) } else { none } }
fn either(a: string, b: string, n: i64) -> string from a, b needs {} { if n % 2 == 0 { a } else { b } }
fn checked(v: vec[string], n: i64) -> string from v fails bad needs { alloc } {
    if n % 3 == 2 { fail odd(n) }
    v[1]
}
fn renewed(v: mut vec[string]) -> i64 needs { alloc } {
    v = new_list(len(v) + 7)
    0
}
fn replaced(s: mut string) -> i64 needs { alloc } {
    s = "replaced {len(s)}"
    0
}
fn recs_renewed(v: mut vec[rec]) -> i64 needs { alloc } {
    v = new_recs(5)
    1
}
access fn open_items(r: mut rec) -> mut vec[string] from r needs { alloc, io.term } {
    let was = copy r.name
    yield mut r.items
    r.items = new_list(9)
    append(mut r.name, "'")
    look(was)
}
access fn open_maybe(r: mut rec, n: i64) -> mut string? from r needs { alloc, io.term } {
    if n % 2 == 1 { return none }
    defer append(mut r.name, "?")
    yield some(mut r.name)
    r.items = new_list(8)
}
access fn open_checked(v: vec[string], n: i64) -> string from v fails bad needs { alloc, io.term } {
    let part = try risky(n)
    yield v[0]
    look(part)
}
iter fn each(v: vec[string]) -> string from v needs { alloc, io.term } {
    let own = "each {len(v)}"
    defer look(own)
    for s in v { yield s }
}
iter fn each_mut(r: mut rec) -> mut string from r needs { alloc, io.term } {
    defer r.items = new_list(6)
    for i in 0..len(r.items) {
        yield mut r.items[i]
        r.n += 1
    }
}
iter fn made(n: i64) -> string fails bad needs { alloc, io.term } {
    let own = try risky(n)
    for i in 0..2 { yield "{own} {i}" }
}
fn run(f: fn(i64) -> string, n: i64) -> string needs { f, alloc } { "{f(n)}{f(n + 1)}" }
fn change(f: mut fn(i64), n: i64) needs { f } {
    f(n)
    f(n + 1)
}
fn once(f: move fn(i64) -> string, n: i64) -> string needs { f } { f(n) }
fn maybe_run(f: fn(i64) -> string fails bad, n: i64) -> string fails bad needs { f, alloc } { "{try f(n)}" }
"""

# What makes a value of each type from nothing. `{n}` is a number.
NEW = {
    "string": ['"text {n}"', '"short"', "keep(\"kept {n}\")"], "vec[string]": ["new_list({n})"], "rec": ["new_rec({n})"], "kind": ["new_kind({n})", "blank"],
    "option[string]": ['some("some {n}")', "none", "new_text({n})"], "map[string, rec]": ["new_map({n})"], "vec[rec]": ["new_recs({n})"], "box[rec]": ["box new_rec({n})"],
    "dyn[thing]": ["dyn[thing](new_rec({n}))", 'dyn[thing]("dyn {n}")'], "vec[dyn[thing]]": ["new_things({n})"], "dot": ["dot(x: {n}, at: [1, 2, 3])"],
    "tok": ["new_tok({n})"], "option[tok]": ["some(new_tok({n}))", "none", "new_maybe({n})"], "vec[tok]": ["new_toks({n})"], "way": ["busy(new_tok({n}))", "twice(new_tok({n}), box busy(new_tok({n} + 50)))", "idle", "new_way({n})"],
    "pack": ["pack(t: new_tok({n}), d: new_rec({n}))"], "box[tok]": ["box new_tok({n})"], "option[vec[string]]": ["some(new_list({n}))", "new_texts({n})"], "result[rec, string]": ["ok(new_rec({n}))", 'err("err {n}")', "new_result({n})"],
    "array[string, 2]": ['["one {n}", "two"]'], "buf[string]": ["buf.new[string](4)"],
}
ENDS = {"tok": "end(move {x})", "option[tok]": "end_maybe(move {x})", "vec[tok]": "end_toks(move {x})", "way": "end_way(move {x})", "pack": "end_pack(move {x})", "box[tok]": "end_box(move {x})"}
# Places inside a place: the type of the outer one, that of the inner one, and how it is written.
PARTS = [
    ("rec", "string", "{x}.name"), ("rec", "vec[string]", "{x}.items"), ("vec[string]", "string", "{x}[1]"), ("vec[string]", "string", "{x}[len({x}) - 1]"),
    ("vec[rec]", "rec", "{x}[0]"), ("vec[rec]", "string", "{x}[1].name"), ("box[rec]", "string", "{x}.name"), ("array[string, 2]", "string", "{x}[1]"),
    ("vec[dyn[thing]]", "dyn[thing]", "{x}[0]"), ("pack", "string", "{x}.t.name"), ("pack", "rec", "{x}.d"), ("tok", "string", "{x}.name"), ("box[tok]", "string", "{x}.name"),
]
# What a call lends to be read, what one lends to be changed, and what one may lend.
LENT = [
    ("vec[string]", "string", "first({x})"), ("vec[rec]", "rec", "row({x}, 1)"), ("vec[rec]", "string", "row({x}, 0).items[1]"), ("string", "string", 'either({x}, "other", n)'), ("string", "str", "trim({x})"),
    ("string", "str", "{x}[0..2]"), ("rec", "str", "title({x})"), ("dyn[thing]", "str", "title({x})"), ("vec[string]", "string", "(checked({x}, n) catch _ { {x}[0] })"),
    ("vec[string]", "string", "try checked({x}, n)"),
]
LENT_MUT = [
    ("vec[string]", "string", "first_mut(mut {x})"), ("vec[rec]", "rec", "row_mut(mut {x})"), ("map[string, rec]", "rec", 'entry(mut {x}, "k", new_rec(n))'), ("dyn[thing]", "string", "part(mut {x})"),
    ("rec", "vec[string]", "open_items(mut {x})"), ("rec", "string", "part(mut {x})"),
]
MAYBE = [
    ("vec[string]", "string", "found({x}, n)", False), ("vec[string]", "string", "found_mut(mut {x}, n)", True), ("rec", "string", "open_maybe(mut {x}, n)", True), ("map[string, rec]", "rec", 'lookup({x}, "k")', False),
]
# Nobody ends these.
LOST = ["look(new_tok(n).name)", "_ = new_tok(n)", "let pack(_, d{u}) = pack(t: new_tok(n), d: new_rec(n))", "match new_maybe(n) { some(_) => {}, none => {} }", "match new_way(n) { idle => {}, _ => {} }"]
CHANGES = {
    "string": ['append(mut {x}, "+")', "{x} = \"new {n}\"", '{x} = replace(mut {x}, "gone")', "_ = replaced(mut {x})"],
    "vec[string]": ['push(mut {x}, "more {n}")', "_ = renewed(mut {x})", "{x} = new_list({n})", '{x}[0] = "set {n}"', "swap(mut {x}, 0, 1)", 'push(mut {x}, "last")\neat(pop(mut {x}))', "sort(mut {x})", 'eat(replace(mut {x}[1], "in"))', "with mut a{u}, mut b{u} = pair(mut {x}, 0, 1) { append(mut a{u}, b{u}) } else { }", "for mut c{u} in chunks(mut {x}, 1) { append(mut c{u}[0], \"c\") }"],
    "rec": ["{x} = new_rec({n})", "{x}.n += 1", '{x}.name = "named {n}"', "{x}.items = new_list({n})", 'poke(mut {x}, "p")', "eat(replace(mut {x}.items, new_list({n})))"],
    "kind": ["{x} = new_kind({n})", "{x} = blank", "eat(replace(mut {x}, blank))"], "option[string]": ["{x} = none", '{x} = some("more {n}")', "eat(replace(mut {x}, none))"],
    "map[string, rec]": ['insert(mut {x}, "k", new_rec({n}))', '_ = remove(mut {x}, "k")', "{x} = new_map({n})"], "vec[rec]": ["_ = recs_renewed(mut {x})", "push(mut {x}, new_rec({n}))", '{x}[0].name = "set"', "{x} = new_recs({n})"],
    "box[rec]": ["{x} = box new_rec({n})", '{x}.name = "boxed"'], "dyn[thing]": ['{x} = dyn[thing]("again {n}")', 'poke(mut {x}, "p")'], "vec[dyn[thing]]": ["{x} = new_things({n})", 'poke(mut {x}[1], "p")'],
    "dot": ["{x}.x += 1", "{x}.at[1] = {n}", "{x} = dot(x: {n}, at: [4, 5, 6])"], "option[tok]": ["end_maybe(replace(mut {x}, some(new_tok({n}))))", "{x} = none"],
    "vec[tok]": ["push(mut {x}, new_tok({n}))", "end(pop(mut {x}))\npush(mut {x}, new_tok({n}))", "{x}[0] = new_tok({n})", "end(replace(mut {x}[0], new_tok({n})))"], "way": ["{x} = idle", "end_way(replace(mut {x}, idle))"], "tok": ["{x}.n += 0", 'append(mut {x}.name, "t")', "end(replace(mut {x}, new_tok({n})))"],
    "box[tok]": ["{x}.n += 0", 'append(mut {x}.name, "b")', "end_box(replace(mut {x}, box new_tok({n})))"], "pack": ["{x}.d = new_rec({n})", "end(replace(mut {x}.t, new_tok({n})))"], "option[vec[string]]": ["{x} = none"], "array[string, 2]": ['{x}[0] = "slot {n}"', '{x} = ["a", "b {n}"]'],
    "result[rec, string]": ['{x} = err("late {n}")'], "buf[string]": ['if len({x}) < cap({x}) { push(mut {x}, "b {n}") }', "if len({x}) > 0 { eat(pop(mut {x})) }"],
}
# What reads a value and says what it saw.
READS = {
    "string": "look({x})", "str": "look({x})", "vec[string]": 'term.print("{{x}}")', "rec": 'term.print("{{x}}")', "kind": 'term.print("{{x}}")', "option[string]": 'term.print("{{x}}")', "map[string, rec]": "with s{u} = lookup({x}, \"k\") { look(s{u}.name) } else { }",
    "vec[rec]": 'term.print("{{x}}")', "box[rec]": 'term.print("{{x}}")', "dyn[thing]": "look(title({x}))", "vec[dyn[thing]]": "look(title({x}[0]))", "dot": 'term.print("{{x}}")', "tok": "look({x}.name)", "option[tok]": "match {x} { some(s{u}) => look(s{u}.name), none => {} }",
    "vec[tok]": "look({x}[0].name)", "way": "match {x} { busy(s{u}) => look(s{u}.name), twice(s{u}, _) => look(s{u}.name), idle => {} }", "pack": "look({x}.d.name)", "box[tok]": "look({x}.name)", "option[vec[string]]": 'term.print("{{x}}")', "array[string, 2]": 'term.print("{{x}}")',
    "result[rec, string]": 'term.print("{{x}}")', "buf[string]": 'term.print("{len({x})}")', "i64": 'term.print("{{x}}")',
}
OWNED = [t for t in NEW if t != "dot"]

# What a made-up type is made of in the end: how one is made of `n`, seen as `x` and changed, how a linear one is ended, and what it cannot do.
ATOMS = {
    "i64": ("n", 'term.print("{x}")', "x = x +% n", "", ""), "u8": ("trunc[u8](n)", 'term.print("{x}")', "x = x +% 1", "", ""), "i32": ("trunc[i32](n)", 'term.print("{x}")', "x = x +% 1", "", ""), "bool": ("n > 1", 'term.print("{x}")', "x = not x", "", ""),
    "f64": ("f64(n) / 2.0", 'term.print("{x}")', "x = x + 1.5", "", "eq hash"), "string": ('"own {n}"', "look(x)", 'append(mut x, "!")', "", ""), "dot": ("dot(x: n, at: [n, 2, 3])", 'term.print("{x}")', "x.at[1] += 1", "", "hash"), "rec": ("new_rec(n)", 'term.print("{x}")', "x.n += 1", "", "hash"),
    "kind": ("new_kind(n)", 'term.print("{x}")', "x = new_kind(n)", "", "hash"), "tok": ("new_tok(n)", "look(x.name)", 'append(mut x.name, "!")', "end(move x)", "eq hash show copy"), "dyn[thing]": ('if n % 2 == 0 { dyn[thing](new_rec(n)) } else { dyn[thing]("dyn {n}") }', "look(title(x))", 'poke(mut x, "!")', "", "eq hash show"),
}
KEYS = {"i64": "n", "string": '"key {n}"', "bool": "n % 2 == 0", "u8": "trunc[u8](n)"}


def unboxed(ty): return unboxed(ty[4:-1]) if ty.startswith("box[") else ty


class Types:
    """Types put together at random, each with a function that makes one, sees all of it, changes it and ends it."""

    def __init__(self, seed):
        self.r, self.text, self.numbers, self.taken, self.lacks = random.Random(f"types {seed}"), "", {}, {}, {a: row[4].split() for a, row in ATOMS.items()}
        for a, (make, see, bump, end, _) in ATOMS.items(): self.functions(a, make, see, bump, end)
        # What is left where a box or a variant of a linear one is opened.
        self.taken["tok"] = 'term.print("-{x.n} {x.name}")\nlet tok(_, _) = move x'
        self.fixed = len(self.numbers)
        while len(self.numbers) < self.fixed + 8: self.grow(self.r.randrange(1, 4))
        mine = [t for t, k in self.numbers.items() if k >= self.fixed]
        self.new = {t: [f"make{self.numbers[t]}({{n}})"] for t in mine}
        self.ends = {t: f"end{self.numbers[t]}(move {{x}})" for t in mine if "copy" in self.lacks[t]}
        self.reads = {t: f"see{self.numbers[t]}({{x}})" for t in mine}
        self.changes = {t: [f"bump{self.numbers[t]}(mut {{x}}, {{n}})", f"end{self.numbers[t]}(replace(mut {{x}}, make{self.numbers[t]}({{n}})))" if t in self.ends else f"{{x}} = make{self.numbers[t]}({{n}})"] for t in mine}

    def functions(self, ty, make, see, bump, end):
        """Writes the four of `ty`, whose number is that of the type."""
        k = self.numbers[ty] = len(self.numbers)
        lacks = self.lacks[ty]
        if "copy" not in lacks:
            twice = ["let y = copy x"] + ["assert x == y"] * ("eq" not in lacks) + ['assert "{x}" == "{y}"'] * ("show" not in lacks)
            if len(twice) > 1: see = "\n".join([*twice, see])
        needs = "needs { alloc, io.term, par }"
        if ty.startswith("own"):
            # The same as a method, which takes its value apart in its own way.
            self.text += f"impl hold for {ty} {{\nfn hold_see(x: {ty}) {needs} {{\n{see}\n}}\nfn hold_bump(x: mut {ty}, n: i64) {needs} {{\n{bump}\n}}\nfn hold_end(x: move {ty}) {needs} {{\n{end or 'eat(move x)'}\n}}\n}}\n"
            see, bump, end = "hold_see(x)", "hold_bump(mut x, n)", end and "hold_end(move x)"
        self.text += f"fn make{k}(n: i64) -> {ty} {needs} {{ {make} }}\nfn see{k}(x: {ty}) {needs} {{\n{see}\n}}\nfn bump{k}(x: mut {ty}, n: i64) {needs} {{\n{bump}\n}}\n"
        if end: self.text += f"fn end{k}(x: move {ty}) {needs} {{\n{end}\n}}\n"
        return ty

    def grow(self, deep):
        """A type with others `deep` inside of it."""
        r = self.r
        if not deep: return r.choice(list(ATOMS))
        shape = r.choice(["option", "vec", "box", "array", "map", "result", "struct", "struct", "enum", "enum", "pool", "store", "channel"])
        parts = [self.grow(deep - 1 if i == 0 else r.randrange(deep)) for i in range(r.randrange(1, 4) if shape in ("struct", "enum") else 1)]
        # An `option` is opened as itself where it stands in a pool.
        if shape == "pool" and parts[0].startswith("option"): shape = "store"
        number, lacks, a = self.numbers, sorted({l for p in parts for l in self.lacks[p]}), parts[0]
        # Nothing takes a linear value out of a map as it stands. Out of a box a `match` or a `let` takes what is in it apart.
        # A channel that holds one has to be drained, which waits.
        if "copy" in lacks and (shape in ("map", "channel") or shape == "box" and not re.match(r"match|let own|term", self.taken.get(unboxed(a), ""))): shape = "vec"
        call = lambda what, of, x=None: f"{what}{number[of]}({ {'make': 'n + 1', 'see': x, 'bump': f'mut {x}, n + 1', 'end': f'move {x}'}[what]})"
        do = lambda what, i=0, x=None: call(what, parts[i], x)
        # A pattern looks through a box.
        arm = lambda what, i=0: call(what, unboxed(parts[i]), "e")
        linear = "copy" in lacks
        ty = {"array": f"array[{a}, 2]", "map": f"map[{(key := r.choice(list(KEYS)))}, {a}]", "result": f"result[{a}, string]"}.get(shape, f"{shape}[{a}]")
        if shape in ("struct", "enum", "pool", "store", "channel"): ty = f"own{len(number)}"
        if ty in number: return ty
        drain = f"drain(move x, fn(e: move {a}) {{ {do('end', x='e')} }})"
        if shape == "option": rows = f"if n % 3 == 0 {{ none }} else {{ some({do('make')}) }}", f"match x {{ some(e) => {arm('see')}, none => look(\"none\") }}", f"match mut x {{ some(e) => {arm('bump')}, none => {{}} }}", f"match move x {{ some(e) => {arm('end')}, none => {{}} }}"
        elif shape == "result": rows = f"if n % 3 == 0 {{ err(\"err {{n}}\") }} else {{ ok({do('make')}) }}", f"match x {{ ok(e) => {arm('see')}, err(t) => look(t) }}", f"match mut x {{ ok(e) => {arm('bump')}, err(t) => append(mut t, \"?\") }}", f"match move x {{ ok(e) => {arm('end')}, err(t) => look(t) }}"
        elif shape == "vec": rows = f"var v = vec.new[{a}]()\nfor i in 0..n {{ push(mut v, make{number[a]}(i)) }}\nv", f"for e in x {{ {do('see', x='e')} }}", f"for mut e in x {{ {do('bump', x='e')} }}\npush(mut x, {do('make')})", drain
        elif shape == "array": rows = f"[{do('make')}, {do('make')}]", f"for e in x {{ {do('see', x='e')} }}", f"for mut e in x {{ {do('bump', x='e')} }}", drain
        elif shape == "box": rows = f"box {do('make')}", do("see", x="x"), do("bump", x="x"), self.taken.get(unboxed(a), "")
        elif shape == "map":
            rows = f"var m = map.new[{key}, {a}]()\ninsert(mut m, {KEYS[key]}, {do('make')})\nm", f"for _, e in x {{ {do('see', x='e')} }}", f"insert(mut x, {KEYS[key]}, {do('make')})", ""
            lacks = sorted({*lacks, "eq", "hash", "show"})
        elif shape in ("pool", "store"):
            # Together with what finds a value in there, which may be stale in a pool.
            of, by = (f"pool[{a}]", f"handle[{a}]") if shape == "pool" else (f"store[{ty}_id, {a}]", f"{ty}_id")
            if shape == "store": self.text += f"type {ty}_id = id\n"
            self.text += f"type {ty} = {'linear ' * linear}struct {{ all_: {of}, at: {by}, old: {by} }}\n"
            opened = lambda mode, what: f"with {mode}e = x.all_[x.at] {{ {do(what, x='e')} }}" + ' else { look("stale") }' * (shape == "pool")
            stale = "\nwith e = x.all_[x.old] { " + do("see", x="e") + ' } else { look("stale") }' if shape == "pool" else ""
            gone = (f"\nif is_live(x.all_, x.old) {{ {do('end', x='remove(mut x.all_, x.old)').replace('move ', '', 1) if linear else 'eat(remove(mut x.all_, x.old))'} }}" if shape == "pool" else "")
            rows = f"var p = {shape}.new{of[len(shape):]}()\nlet h = add(mut p, {do('make')})\n{ty}(all_: move p, at: h, old: h)", opened("", "see") + stale, f"{opened('mut ', 'bump')}{gone}\nx.old = x.at\nx.at = add(mut x.all_, {do('make')})", f"let {ty}(p, _, _) = move x\ndrain(move p, fn(e: move {a}) {{ {do('end', x='e')} }})"
            lacks = sorted({*lacks, "eq", "hash", "show"})
        elif shape == "channel":
            self.text += f"type {ty} = struct {{ tx: channel.sender[{a}], rx: channel.receiver[{a}] }}\n"
            rows = f"let channel(tx, rx) = channel.new[{a}](2)\n_ = offer(tx, {do('make')})\n{ty}(tx: move tx, rx: move rx)", 'look("channel")', f"_ = offer(x.tx, {do('make')})", f"let {ty}(_, _) = move x"
            # It is not linear, and yet nothing takes one that might drop it.
            linear, lacks = True, sorted({*lacks, "eq", "hash", "show", "copy"})
        else:
            names = [f"p{i}" for i in range(len(parts))]
            every = lambda what, front="": "\n".join(do(what, i, front + x) for i, x in enumerate(names) if what != "end" or "copy" in self.lacks[parts[i]])
            derives = [d for d in ("eq", "hash", "show") if d not in lacks]
            tail = f"{{ {', '.join([f'{n}: {p}' for n, p in zip(names, parts)])} }}" if shape == "struct" else f"{{ {', '.join(f'{ty}_{n}({p})' for n, p in zip(names, parts))}, {ty}_no }}"
            self.text += f"type {ty} = {'linear ' * linear}{shape} {tail}{' derives ' * bool(derives)}{', '.join(derives)}\n"
            if shape == "struct": rows = f"{ty}({', '.join(f'{x}: ' + do('make', i) for i, x in enumerate(names))})", every("see", "x."), every("bump", "x."), f"let {ty}({', '.join(names)}) = move x\n{every('end')}"
            else:
                arms = lambda what: ", ".join(f"{ty}_{x}(e) => {arm(what, i) if what != 'end' or 'copy' in self.lacks[parts[i]] else '{ _ = move e }'}" for i, x in enumerate(names))
                rows = " else ".join(f"if n % {len(parts) + 1} == {i} {{ {ty}_{x}({do('make', i)}) }}" for i, x in enumerate(names)) + f" else {{ {ty}_no }}", f"match x {{ {arms('see')}, {ty}_no => look(\"no\") }}", f"match mut x {{ {arms('bump')}, {ty}_no => {{}} }}", f"match move x {{ {arms('end')}, {ty}_no => {{}} }}"
        self.lacks[ty] = lacks
        self.taken[ty] = rows[3]
        return self.functions(ty, *rows[:3], rows[3] if linear else "")



class Var:
    def __init__(self, name, ty, owned, mutable):
        self.name, self.ty, self.owned, self.mutable = name, ty, owned, mutable


class Function:
    """`go{index}` and what calls it. `pair` names the two kinds of statement that must be in it."""

    def __init__(self, index, r, pair, own):
        self.news, self.ends, self.reads, self.changes = {**NEW, **own.new}, {**ENDS, **own.ends}, {**READS, **own.reads}, {**CHANGES, **own.changes}
        self.owned = OWNED + list(own.new)
        self.index, self.r, self.pair = index, r, pair
        self.out, self.scopes, self.count, self.loops, self.fuel = [], [[]], 0, 0, r.randrange(5, 14)
        # How often a variable is taken from anywhere, whether or not it can still be there.
        self.rash = r.choice([0.02, 0.1, 0.3])
        self.fallible = r.random() < 0.6
        self.kind = r.choices(["plain", "value", "lends", "access", "iter"], [4, 5, 2, 2, 2])[0]
        if "yield" in pair: self.kind = r.choice(["access", "iter"])
        # Only these are awaited. The others lend, and what lends cannot pause.
        self.waits = r.random() < 0.2 or not TASKS.isdisjoint(pair)
        # The words around this point that say what may stand here.
        self.inside = []
        if self.waits: self.kind = "access" if "yield" in pair else r.choice(["plain", "value", "access"])
        # What a caller has open may not pause.
        self.lending = False
        if "return" in pair and self.kind in ("access", "iter"): self.kind = "value"
        if "fail" in pair or "try" in pair or "errdefer" in pair: self.fallible = True
        self.gives = r.choice(self.owned) if self.kind == "value" else None
        self.gone = None

    # ---- writing

    def put(self, text):
        if not self.left() or text[0] in "})," or text == "else": self.out.append(text)

    def leave(self, text):
        self.put(text)
        self.gone = (id(self.out), len(self.out))

    def left(self):
        """Whether the last thing written leaves, so that nothing can follow in this block."""
        return self.gone == (id(self.out), len(self.out))

    def fresh(self, stem="v"):
        self.count += 1
        return f"{stem}{self.count}"

    def fill(self, text, x=""):
        self.count += 1
        return text.replace("{x}", x).replace("{n}", self.r.choice(["n", "n", "3"]) if '"' not in text else "{n}").replace("{u}", str(self.count))

    def new(self, ty):
        text = self.r.choice(self.news[ty])
        return text if '"' in text else text.replace("{n}", self.r.choice(["n", "1", "n + 2"]))

    def see(self, ty=None, owned=False, mutable=False):
        """A variable that is in sight. One that is `rash` may be gone, lent or another's."""
        r = self.r
        rash = r.random() < self.rash
        all_ = [v for s in self.scopes for v in s if ty is None or v.ty == ty]
        fit = all_ if rash else [v for v in all_ if (v.owned or not owned) and (v.mutable or not mutable)]
        near = [v for v in self.scopes[-1] if v in fit]
        return r.choice(near if near and r.random() < 0.5 else fit) if fit else None

    def have(self, ty, owned=False, mutable=False):
        found = self.see(ty, owned, mutable) if self.r.random() < 0.85 else None
        return found or self.make(ty, mutable or self.r.random() < 0.5)

    def make(self, ty, mutable):
        v = Var(self.fresh(), ty, True, mutable)
        self.put(f"{'var' if mutable else 'let'} {v.name}: {ty} = {self.new(ty)}")
        self.scopes[-1].append(v)
        self.shield(v)
        return v

    def shield(self, v):
        """Where a task may be cancelled, only a `defer` ends what is linear on every path."""
        if self.may_wait() and v.ty in self.ends and v.owned and self.r.random() > self.rash:
            self.put("defer " + self.ends[v.ty].replace("{x}", v.name))
            v.owned = False

    def drop(self, v):
        """`v` was given away. It is mostly not used again."""
        if self.r.random() > self.rash:
            for s in self.scopes:
                if v in s: s.remove(v)

    def place(self, ty, mutable=False):
        """A place that holds a `ty`, as text."""
        ways = [p for p in PARTS if p[1] == ty]
        if ways and self.r.random() < 0.4:
            of, _, text = self.r.choice(ways)
            v = self.have(of, mutable=mutable)
            return text.replace("{x}", v.name)
        return self.have(ty, mutable=mutable).name

    def value(self, ty, depth=1):
        """An expression that gives a `ty` away."""
        r = self.r
        way = r.randrange(9)
        if depth and way == 0:
            return "{\n" + self.quoted(lambda: self.stmts(1, ty), self.scopes[-1]) + "\n}"
        if depth and way == 1:
            return f"if n % 2 == 0 {{ {self.value(ty, 0)} }} else {{ {self.value(ty, 0)} }}"
        if way == 2 and ty not in self.ends: return f"copy {self.place(ty)}"
        if way in (3, 4, 5):
            v = self.have(ty, owned=True)
            self.drop(v)
            return f"move {v.name}"
        if ty == "string" and way == 6: return self.text(depth)
        if ty == "string" and way == 7 and self.fallible: return "try risky(n)"
        return self.new(ty)

    def text(self, depth):
        """Calls whose arguments do something themselves."""
        r = self.r
        way = r.randrange(6)
        a = self.place("string")
        if way == 0: return f"two({a}, {self.value('string', 0)})"
        if way == 1: return f"taken({a}, {self.value('string', 0)})"
        if way == 2: return f"copy {self.place('vec[string]')}[{self.key()}]"
        if way == 3: return f"copy row({self.place('vec[rec]')}, 0).items[{self.key()}]"
        if way == 4: return f'(risky(n) catch e{self.fresh("")} {{ {self.value("string", 0)} }})'
        return f'"{{{a}}}|{{{self.key()}}}|{{{a}}}"'

    def key(self):
        """A small number, for which something may be changed."""
        r = self.r
        if r.random() < 0.3: return r.choice(["0", "1", "n % 2"])
        ty, text = r.choice([("vec[string]", "renewed(mut {x})"), ("string", "replaced(mut {x})"), ("vec[rec]", "recs_renewed(mut {x})")])
        return text.replace("{x}", self.place(ty, mutable=True))

    def quoted(self, write, scope=()):
        """What `write` puts out, as text."""
        out, self.out = self.out, []
        self.scopes.append([])
        write()
        self.finish()
        self.scopes.pop()
        out, self.out = self.out, out
        return "\n".join(out)

    def finish(self):
        """Ends what is linear in this block, mostly."""
        if self.left(): return
        for v in self.scopes[-1]:
            if v.ty in self.ends and v.owned and self.r.random() > self.rash / 3:
                self.put(self.ends[v.ty].replace("{x}", v.name))

    def block(self, binds=(), word="", need=None, gives=None):
        """A block with these names in it, and the statement `need` if there is one."""
        self.out[-1] += " {"
        self.scopes.append(list(binds))
        self.inside.append(word)
        watch = [(v.name, self.fresh("was")) for v in binds if v.ty in ("string", "str") and not v.mutable and not v.owned]
        for name, was in watch: self.put(f"let {was} = copy {name}")
        at = self.r.random()
        if need and at < 0.5: self.stmt(need)
        self.stmts(self.r.choice([0, 1, 1, 2]))
        if need and at >= 0.5: self.stmt(need)
        for name, was in watch: self.put(f"assert {name} == {was}")
        value = self.value(gives, 0) if gives else None
        self.finish()
        if gives: self.put(value)
        self.inside.pop()
        self.scopes.pop()
        self.put("}")

    def stmts(self, n, gives=None):
        for _ in range(n):
            if self.fuel > 0: self.stmt(self.r.choices(NAMES, WEIGHTS)[0])
        if gives: self.put(self.value(gives, 0))

    def stmt(self, kind, need=None):
        self.fuel -= 1
        if self.left(): return
        KINDS[kind][0](self, need)

    # ---- statements that hold others

    def if_(self, need):
        asks = self.r.choice(["n % 2 == 0", "n > 1"])
        # What stands behind `and` or `or` runs on one of two paths.
        if self.r.random() < 0.2: asks = self.r.choice(["{a} and {b}", "{a} or {b}"]).format(a=asks, b=f"len({self.value('string', 0)}) > 5")
        self.put("if " + asks)
        self.block(need=need)
        if self.r.random() < 0.5:
            self.put("else")
            self.block()

    def condition(self, need):
        """Statements in the condition of an `if`."""
        self.put("if {")
        self.scopes.append([])
        if need: self.stmt(need)
        self.stmts(1)
        self.finish()
        self.scopes.pop()
        self.put("n > 1")
        self.put("}")
        self.block()

    def count_up(self, need):
        self.put(f"for {self.fresh('i')} in 0..2")
        self.looping(need)

    def looping(self, need, binds=()):
        self.loops += 1
        self.block(binds, "loop", need)
        self.loops -= 1

    def over(self, need):
        """A loop over what is there, over an `iter fn`, or over something new."""
        r, x = self.r, self.fresh("r")
        mutable = r.random() < 0.4
        text, ty = r.choice([(self.place("vec[string]", mutable), "string"), (self.place("vec[rec]", mutable), "rec")])
        if r.random() < 0.6:
            text, ty, mutable = r.choice([(lambda: f"each({self.place('vec[string]')})", "string", False), (lambda: f"each_mut(mut {self.place('rec', True)})", "string", True), (lambda: "made(n) catch _ { return }" if self.gives is None else f"made(n) catch _ {{ return {self.value(self.gives, 0)} }}", "string", False),
                                          (lambda: "new_list(n)", "string", False), (lambda: f"words({self.place('string')})", "str", False), *[(lambda: "try made(n)", "string", False)] * self.fallible])
            text = text()
        self.put(f"for {'mut ' * mutable}{x} in {text}")
        self.looping(need, [Var(x, ty, False, mutable)])

    def while_(self, need):
        k = self.fresh("k")
        self.put(f"var {k} = 0")
        self.put(f"while {{\n{k} += 1\n{k} < 3\n}}")
        self.looping(need)

    def while_condition(self, need):
        """Statements in the condition of a `while`, which run once for each round."""
        k = self.fresh("k")
        self.put(f"var {k} = 0")
        self.put("while {")
        self.scopes.append([])
        self.put(f"{k} += 1")
        if need: self.stmt(need)
        self.stmts(1)
        self.finish()
        self.scopes.pop()
        self.put(f"{k} < 3")
        self.put("}")
        self.looping(None)

    def with_(self, need):
        of, ty, text = self.r.choice([l for l in LENT if self.fallible or "try" not in l[2]] + PARTS)
        x = self.fresh("r")
        self.put(f"with {x} = {text.replace('{x}', self.place(of))}")
        self.block([Var(x, ty, False, False)], "with", need)

    def with_mut(self, need):
        of, ty, text = self.r.choice(LENT_MUT + PARTS)
        x = self.fresh("r")
        self.put(f"with mut {x} = {text.replace('{x}', self.place(of, True))}")
        self.block([Var(x, ty, False, True)], "with", need)

    def with_else(self, need):
        of, ty, text, mutable = self.r.choice(MAYBE)
        x, inner = self.fresh("r"), self.r.random() < 0.5
        self.put(f"with {'mut ' * mutable}{x} = {text.replace('{x}', self.place(of, mutable))}")
        self.block([Var(x, ty, False, mutable)], "with", need if inner else None)
        self.put("else")
        self.block(need=None if inner else need)

    def with_checked(self, need):
        x = self.fresh("r")
        leave = "try " if self.fallible else ""
        self.put(f"with {x} = {leave}open_checked({self.place('vec[string]')}, n){'' if leave else f' catch _ {{ {self.leaves()} }}'}")
        self.block([Var(x, "string", False, False)], "with", need)

    def leaves(self):
        # No item leaves a `par for`, so there it goes on with the rest of the block.
        if "par" in self.inside[-1:] and self.r.random() > self.rash: return "_ = 0"
        return "continue" if self.loops else f"return {self.value(self.gives, 0)}" if self.gives else "return"

    def match(self, need):
        r = self.r
        ty = r.choice(["kind", "option[string]", "way", "option[tok]", "result[rec, string]", "option[vec[string]]"])
        mode = r.choice(["", "mut ", "move ", "new"])
        if mode == "new": text, v = self.news[ty][-1].replace("{n}", "n") if ty != "kind" else "new_kind(n)", None
        else:
            v = self.have(ty, owned=mode == "move ", mutable=mode == "mut ")
            text = mode + v.name
            if mode == "move ": self.drop(v)
        owned, mutable = mode in ("move ", "new"), mode == "mut "
        arms = {"kind": [("word({})", ["string"]), ("both({}, {})", ["rec", "option[string]"]), ("deep({})", ["kind"]), ("blank", [])], "option[string]": [("some({})", ["string"]), ("none", [])], "option[tok]": [("some({})", ["tok"]), ("none", [])],
                "way": [("busy({})", ["tok"]), ("twice({}, {})", ["tok", "way"]), ("idle", [])], "result[rec, string]": [("ok({})", ["rec"]), ("err({})", ["string"])], "option[vec[string]]": [("some({})", ["vec[string]"]), ("none", [])]}[ty]
        self.put(f"match {text} {{")
        chosen = r.randrange(len(arms))
        for i, (shape, types) in enumerate(arms):
            names = [self.fresh("r") for _ in types]
            self.put(shape.format(*names) + " =>")
            binds = [Var(x, t, owned, mutable) for x, t in zip(names, types)]
            if owned and ty == "way" and len(types) == 2 and r.random() > self.rash:
                binds.pop()
                self.put("{")
                self.block(binds, "match", need if i == chosen else None)
                self.put(f"end_way(move {names[1]})\n}}")
            else:
                self.block([b for b in binds if b.ty in self.news], "match", need if i == chosen else None)
            self.put(",")
        self.put("}")

    def arms_that_leave(self, need):
        """The value of the whole function from arms that do not meet."""
        if not self.gives: return self.if_(need)
        self.put("if n % 2 == 1 {")
        self.put("return if n > 2")
        self.block(need=need, gives=self.gives)
        self.put("else")
        self.block(gives=self.gives)
        self.put("}")

    def deferred(word):
        def write(self, need):
            if word == "errdefer" and not self.fallible: self.fallible = True
            loops, self.loops = self.loops, 0
            self.inside.append("defer")
            if need or self.r.random() < 0.4:
                self.put(word)
                self.block(word="defer", need=need)
            else:
                v = self.see(None, owned=True)
                if v and v.ty in self.ends:
                    self.put(f"{word} {self.ends[v.ty].replace('{x}', v.name)}")
                    if word == "defer": self.drop(v)
                elif v and self.r.random() < 0.6:
                    self.put(f"{word} eat(move {v.name})")
                    if word == "defer": self.drop(v)
                else:
                    self.put(word)
                    self.block(word="defer")
            self.inside.pop()
            self.loops = loops
        return write

    def closure(self, need):
        """A function that is given to a call, which may use, change or take what is around it."""
        r = self.r
        way = r.choice(["run", "change", "once", "maybe_run"] if self.fallible else ["run", "change", "once"])
        modes = {"run": [], "maybe_run": [], "change": ["mut "], "once": ["move ", "mut "]}[way]
        takes = {}
        for _ in range(r.randrange(4) if modes else 0):
            mode = r.choice(modes)
            v = self.see(None, owned=mode == "move ", mutable=mode == "mut ")
            if v: takes.setdefault(v.name, (mode, v))
        moved = [v for mode, v in takes.values() if mode == "move "]
        listed = f"[{', '.join(mode + name for name, (mode, _) in takes.items())}]" if takes else ""
        takes = [v for _, v in takes.values()]
        loops, self.loops, scopes, fallible, gives = self.loops, 0, self.scopes, self.fallible, self.gives
        self.fallible = way == "maybe_run"
        self.gives = "string" if way != "change" else None
        # What it does not list can only be read.
        self.scopes = [[Var(v.name, v.ty, False, False) for s in scopes for v in s if v not in takes], [Var(v.name, v.ty, v in moved, v.mutable) for v in takes]]
        self.put({"run": "look(run(", "once": "look(once(", "change": "change(", "maybe_run": "look(try maybe_run("}[way] + f"fn{listed}({self.fresh('i')}: i64)")
        self.block(self.scopes.pop(), "fn", need, self.gives)
        self.put(", n))" if way != "change" else ", n)")
        self.loops, self.scopes, self.fallible, self.gives = loops, scopes, fallible, gives
        for v in moved: self.drop(v)

    def nursery(self, need):
        """Tasks that change or take what is around them, while the block goes on."""
        if not self.may_wait(): return self.if_(need)
        r, w, fallible = self.r, self.fresh("w"), self.fallible
        self.fallible = fallible and r.random() < 0.5
        self.put(f"{'try ' * self.fallible}await nursery {w}")
        self.out[-1] += " {"
        self.scopes.append([])
        chosen = r.randrange(3)
        for i in range(r.choice([1, 2])):
            takes = sorted({v.name: (v, r.choice(["mut ", "move ", ""])) for v in [self.see(mutable=r.random() < 0.5) for _ in range(r.randrange(3))] if v}.values(), key=lambda t: t[0].name)
            self.put(f"spawn({w}, fn[{', '.join(m + v.name for v, m in takes)}]()" if takes else f"spawn({w}, fn()")
            loops, self.loops, scopes, gives, self.gives = self.loops, 0, self.scopes, self.gives, None
            self.scopes = [[Var(v.name, v.ty, m == "move ", m == "mut ") for v, m in takes]]
            self.block(self.scopes.pop(), "task", need if i == chosen else None)
            self.put(")")
            self.loops, self.scopes, self.gives = loops, scopes, gives
            for v, m in takes:
                if m == "move ": self.drop(v)
        if need and chosen == 2: self.stmt(need)
        self.stmts(1)
        self.finish()
        self.scopes.pop()
        self.put("}")
        self.fallible = fallible

    def may_wait(self): return self.waits and not self.lending and not {"fn", "defer", "par"} & {*self.inside}

    def pause(self, _):
        self.put(f"await clock.sleep(ms({self.r.randrange(3)}))" if self.may_wait() else "n = n")

    def par(self, need, front="", word="par"):
        """One round, so that there is one order."""
        x, loops = self.fresh("r"), self.loops
        self.loops = 0
        if self.r.random() < 0.5:
            self.put(f"{front}par for {self.fresh('i')} in 0..1")
            binds = []
        else:
            self.put(f"{front}par for mut {x} in {self.place('vec[rec]', True)}[0..1]")
            binds = [Var(x, "rec", False, True)]
        if front and not need: need = "pause"
        scopes, fallible = self.scopes, self.fallible
        if self.r.random() > self.rash:
            # Another item may be running, so what is around the loop can only be read, and nothing leaves it.
            self.scopes, self.fallible = [[Var(v.name, v.ty, False, False) for s in scopes for v in s]], False
        self.block(binds, word, need)
        self.loops, self.scopes, self.fallible = loops, scopes, fallible

    def par_await(self, need):
        if self.may_wait(): self.par(need, "await ", "await par")
        else: self.par(need)

    def files(self, need):
        """Something that holds files and sockets, for as long as the block runs."""
        if not self.may_wait(): return self.if_(need)
        x, i = self.fresh("w"), self.fresh("i")
        ty, change = self.r.choice([("desk", 'append(mut {x}.note, "!")'), ("desk", 'end(replace(mut {x}.t, new_tok(n)))'), ("seats", "push(mut {x}, nobody)"), ("seats", "swap(mut {x}, 0, len({x}) - 1)"),
                                    ("seats", 'for mut ' + i + ' in {x} { match mut ' + i + ' { pair(d, l) => look("{d.note} {port(l) > 0}"), one(_) => look("one"), nobody => look("nobody") } }')])
        # The `defer` runs before a `yield` that comes later.
        self.put("if true {")
        self.put(f"var {x} = await new_{ty}(n)")
        # Whatever pauses may be cancelled, so without the `defer` the block may not.
        late = self.r.random() < 0.3
        if not late: self.put(f"defer await end_{ty}(move {x})")
        self.put("if true")
        self.block(need=need)
        self.put(change.replace("{x}", x))
        if late: self.put(f"await end_{ty}(move {x})")
        self.put("}")

    def channel(self, need):
        """What goes through a channel, and what is left in it."""
        if not self.may_wait(): return self.if_(need)
        r, ty = self.r, self.r.choice(self.owned)
        tx, rx, e = self.fresh("tx"), self.fresh("rx"), self.fresh()
        # A pattern looks into a box.
        item = Var(e, ty.removeprefix("box[").removesuffix("]") if ty.startswith("box[") else ty, True, False)
        gone = lambda x: self.ends[ty].replace("{x}", x) if ty in self.ends else f"eat(move {x})"
        self.put("if true {")
        self.put(f"let channel({tx}, {rx}) = channel.new[{ty}](2)")
        self.put(f"defer await drain(move {rx}, fn({e}: move {ty}) {{ {gone(e)} }})")
        for _ in range(r.randrange(1, 3)): self.put(f"with slot = await reserve({tx}) catch _ {{ {self.leaves()} }} {{ put(move slot, {self.value(ty, 0)}) }}")
        if r.random() < 0.4:
            self.put(f"_ = move {tx}")
            self.put(f"for await {e} in {rx}")
            self.loops += 1
            self.block([item], "for", need)
            self.loops -= 1
            return self.put("}")
        head, rest = r.choice([(f"await recv({rx}) {{ some", "none"), (f"poll({rx}) {{ item", "empty | over")])
        self.put(f"match {head}({e}) =>")
        self.block([item], "match", need)
        self.put(f", {rest} => {{}} }}")
        self.put("}")

    def catch(self, need):
        x = self.fresh()
        self.put(f"let {x} = risky(n) catch {self.fresh('e')}")
        leaves = self.r.random() < 0.3
        self.block(word="catch", need=need, gives=None if leaves else "string")
        if leaves:
            self.out.pop()
            self.leave(self.leaves())
            self.put("}")
        self.scopes[-1].append(Var(x, "string", True, False))

    def operand(self, need):
        """Statements in one argument of a call, after another one was worked out."""
        if self.r.random() < 0.3:
            # A linear value is on its way into the call.
            self.put("end_named(new_tok(n),")
            self.block(need=need, gives="string")
            return self.put(")")
        a, x = self.place("string"), self.fresh()
        give = self.value("string", 0)
        self.put(f"let {x} = " + self.r.choice([f"taken({give},", f"two({a},"]))
        self.block(need=need, gives="string")
        self.put(")")
        self.scopes[-1].append(Var(x, "string", True, False))

    def index(self, need):
        """Statements in an index, after what stands in front of it."""
        v, front = self.place("vec[rec]"), self.r.choice(["{}[", "row({}, 0).items["])
        self.put(f"term.print(\"seen\")\nlook({front.format(v)}")
        self.scopes.append([])
        self.put("{")
        if need: self.stmt(need)
        self.stmts(1)
        self.finish()
        self.scopes.pop()
        self.put("0")
        self.put("}]" + (".name)" if front == "{}[" else ")"))

    def built(self, need):
        """Statements in one field of a new value, after another one was filled."""
        x = self.fresh()
        self.put(f"let {x} = rec(name: {self.value('string', 0)}, n: n, items:")
        self.block(need=need, gives="vec[string]")
        self.put(")")
        self.scopes[-1].append(Var(x, "rec", True, False))

    def assigned(self, need):
        """Statements in the new value of a place."""
        ty = self.r.choice(["string", "rec", "vec[string]", "kind"])
        self.put(f"{self.place(ty, True)} =")
        self.block(need=need, gives=ty)

    # ---- statements that hold none

    def let(self, _):
        self.make(self.r.choice(list(self.news)), self.r.random() < 0.6)

    def name_place(self, _):
        """A name for what is inside something else, for the rest of the block. Something new ends with the statement."""
        of, ty, text = self.r.choice(PARTS + [l for l in LENT if "catch" not in l[2] and "try" not in l[2]])
        x = self.fresh("r")
        self.put(f"let {x} = {text.replace('{x}', self.new(of) if self.r.random() < self.rash else self.place(of))}")
        if ty in self.reads and self.r.random() < 0.3: self.put(self.fill(self.reads[ty], x))
        self.scopes[-1].append(Var(x, ty, False, False))

    def read(self, _):
        if v := self.see(): self.put(self.fill(self.reads.get(v.ty, "n = n"), v.name)) if v.ty in self.reads else None

    def change(self, _):
        v = self.see(None, mutable=True) or self.make("rec", True)
        if v.ty in self.changes: self.put(self.fill(self.r.choice(self.changes[v.ty]), v.name))

    def move(self, _):
        v = self.have(self.r.choice(self.owned), owned=True)
        to = self.r.randrange(4)
        if to == 0:
            x = self.fresh()
            self.put(f"var {x} = move {v.name}")
            self.scopes[-1].append(Var(x, v.ty, True, True))
        elif to == 1 and v.mutable: self.put(f"{v.name} = keep(move {v.name})")
        else: self.put(self.ends[v.ty].replace("{x}", v.name) if v.ty in self.ends else f"eat(move {v.name})")
        if to != 1: self.drop(v)

    def put_back(self, _):
        """Gives a variable away, and gives it a new value."""
        v = self.have(self.r.choice(self.owned), owned=True, mutable=True)
        self.put(self.ends[v.ty].replace("{x}", v.name) if v.ty in self.ends else f"eat(move {v.name})")
        self.put(f"{v.name} = {self.value(v.ty, 0)}")

    def linear(self, _):
        if self.r.random() < self.rash: self.put(self.fill(self.r.choice(LOST)))
        else: self.make(self.r.choice(list(self.ends)), self.r.random() < 0.6)

    def apart(self, _):
        a, b, c = self.fresh(), self.fresh(), self.fresh()
        if self.r.random() < 0.5:
            v = self.have("rec", owned=True)
            self.put(f"var rec({a}, {b}, {c}) = move {v.name}")
            self.scopes[-1] += [Var(a, "string", True, True), Var(c, "vec[string]", True, True)]
        elif self.r.random() < 0.6:
            v = self.have("pack", owned=True)
            self.put(f"let pack({a}, {b}) = move {v.name}")
            self.scopes[-1] += [Var(a, "tok", True, False), Var(b, "rec", True, False)]
        else:
            v = self.have("box[tok]", owned=True)
            self.put(f'term.print("-{{{v.name}.n}} {{{v.name}.name}}")\nlet tok({a}, {b}) = move {v.name}')
            self.scopes[-1] += [Var(b, "string", True, False)]
        self.drop(v)

    def drain(self, _):
        x = self.fresh()
        ty = self.r.choice(["vec[tok]", "vec[string]", "vec[rec]"])
        v = self.have(ty, owned=True)
        self.put(f"drain(move {v.name}, fn({x}: move {ty[4:-1]}) {{ {'end' if ty == 'vec[tok]' else 'eat'}(move {x}) }})")
        self.drop(v)

    def return_(self, _):
        if {"par", "await par"} & {*self.inside} and "fn" not in self.inside and self.r.random() > self.rash: return self.read(_)
        # All that is linear and in sight ends here.
        if self.kind in ("access", "iter") and self.kind == "access": return self.read(_)
        self.ending()
        self.leave(f"return {self.value(self.gives, 0)}" if self.gives else f"return {self.lent()}" if self.kind == "lends" and "fn" not in self.inside else "return")

    def ending(self):
        if "defer" in self.inside: return
        for s in self.scopes[1:] if len(self.scopes) > 1 else self.scopes:
            for v in s:
                if v.ty in self.ends and v.owned and self.r.random() > self.rash: self.put(self.ends[v.ty].replace("{x}", v.name))

    def fail(self, _):
        if not self.fallible: return self.return_(_)
        self.ending()
        self.leave(self.r.choice(["fail odd(n)", f"fail bad({self.value('string', 0)})"]))

    def leave_loop(self, _):
        if self.loops: self.leave(self.r.choice(["break", "continue"]))
        else: self.return_(_)

    def try_(self, _):
        if not self.fallible: return self.catch(_)
        x = self.fresh()
        self.put(f"let {x} = try risky(n + {self.r.randrange(4)})")
        self.scopes[-1].append(Var(x, "string", True, False))

    def yield_(self, _):
        if self.kind not in ("access", "iter") or "fn" in self.inside: return self.read(_)
        self.put(f"yield {self.lent()}")
        self.lending = self.kind == "access"

    def lent(self):
        """What a function lends, mostly of `a`."""
        if self.r.random() < self.rash / 2: return self.r.choice([f"{self.new('rec')}.name", f"first({self.new('rec')}.items)", *(v.name for s in self.scopes for v in s if v.ty == "string" and v.owned)])
        near = [v.name for s in self.scopes for v in s if v.ty == "string" and v.name != "a" and (not v.owned or self.r.random() < self.rash)]
        return self.r.choice(near) if near and self.r.random() < 0.6 else self.r.choice(["a.name", "a.items[0]", "first(a.items)"])

    # ---- the whole function

    def text_of(self):
        """The function, and one that calls it and says what came of it."""
        r, i = self.r, self.index
        a = Var("a", "rec", False, r.random() < 0.6 if self.kind != "lends" else r.random() < 0.3)
        b = Var("b", r.choice(self.owned), True, True)
        if self.kind == "iter" and b.ty in self.ends or self.kind == "lends" and r.random() < 0.3: b.ty = "string"
        c = Var("c", r.choice(self.owned), r.random() < 0.3 and self.kind != "iter", True)
        self.scopes = [[a, b, c], []]
        modes = {(False, False): "", (False, True): "mut ", (True, True): "move "}
        params = [(v, modes[v.owned, v.mutable]) for v in (a, b, c)]
        for v in (b, c): self.shield(v)
        outer, inner = self.pair
        if self.kind in ("access", "iter") and "yield" not in self.pair: self.stmts(1)
        at = r.randrange(3)
        self.stmts(at)
        self.stmt(outer, inner)
        self.stmts(2 - at)
        # The rest of `open_items` still runs, and renews what this leaves with.
        if self.kind == "lends" and a.mutable and r.random() < self.rash: self.put(self.fill("if n > 1 { with r{u} = open_items(mut a) { return r{u}[1] } }"))
        if self.kind == "iter" or self.kind == "access" and not any(l.startswith("yield") for l in self.out):
            self.put(f"yield {self.lent()}")
        self.stmts(r.randrange(2))
        gives = self.value(self.gives, 1) if self.gives else self.lent() if self.kind == "lends" else None
        self.finish()
        for v in self.scopes[0]:
            if v.ty in self.ends and v.owned: self.put(self.ends[v.ty].replace("{x}", v.name))
        if gives: self.put(gives)
        word = {"access": "access ", "iter": "iter "}.get(self.kind, "")
        ret = f" -> {self.gives}" if self.gives else " -> string from a" if self.kind != "plain" else ""
        fails = " fails bad" if self.fallible else ""
        more = ", suspend, io.clock, io.fs.read, io.net.listen" * self.waits
        head = f"{word}fn go{i}(n: i64, {', '.join(f'{v.name}: {m}{v.ty}' for v, m in params)}){ret}{fails} needs {{ alloc, io.term, par{more} }} {{"
        calls = [f"fn try{i}(n: i64) needs {{ alloc, io.term, par{more} }} {{", f'term.print("go{i} {{n}}")']
        calls += [f"var {v.name}: {v.ty} = {self.new(v.ty)}" for v, _ in params]
        call = f"{'await ' * self.waits}go{i}(n, {', '.join(m + v.name for v, m in params)})"
        catch = f' catch e {{\nterm.print("{{e}}")\n@}}' if self.fallible else ""
        ends = [self.ends[v.ty].replace("{x}", v.name) for v, m in params if v.ty in self.ends and m != "move "]
        leave = "\n".join(ends + ["return"]) + "\n"
        reads = [self.fill(self.reads[v.ty], v.name) for v, m in params if m != "move "]
        if self.kind == "plain": calls += [call + catch.replace("@", "")]
        elif self.kind == "value": calls += [f"let got = {call}{catch.replace('@', leave)}", self.fill(self.reads[self.gives], "got"), *([self.ends[self.gives].replace("{x}", "got")] if self.gives in self.ends else [])]
        elif self.kind == "iter": calls += [f"for got in {call}{catch.replace('@', leave)} {{", "look(got)", *["if n % 2 == 1 { break }"] * r.randrange(2), "}"]
        else: calls += [f"with got = {call}{catch.replace('@', leave)} {{", "look(got)", "}"]
        # Unlike a refused program, one that lends `a` for good cannot be read behind it.
        text = "\n".join([head, *self.out, "}", *calls, *reads, *ends, "}"]) + "\n"
        return re.sub(r"\n(?=[,)\]])", " ", text)


F = Function
# Each kind of statement, how it is written, and how often it is drawn where nothing asks for it.
KINDS = {
    "if": (F.if_, 3), "condition": (F.condition, 1), "for": (F.count_up, 2), "for in": (F.over, 3), "while": (F.while_, 1), "while condition": (F.while_condition, 1),
    "with": (F.with_, 3), "with mut": (F.with_mut, 3), "with else": (F.with_else, 2), "with checked": (F.with_checked, 1), "match": (F.match, 4), "arms that leave": (F.arms_that_leave, 1),
    "defer": (F.deferred("defer"), 2), "errdefer": (F.deferred("errdefer"), 2), "closure": (F.closure, 3), "catch": (F.catch, 1), "operand": (F.operand, 1), "index": (F.index, 1), "built": (F.built, 1), "assigned": (F.assigned, 1),
    "nursery": (F.nursery, 1), "par for": (F.par, 1), "await par for": (F.par_await, 1), "files": (F.files, 1), "channel": (F.channel, 1),
    "let": (F.let, 5), "name place": (F.name_place, 3), "read": (F.read, 4), "change": (F.change, 8), "move": (F.move, 4), "put back": (F.put_back, 2), "linear": (F.linear, 2), "apart": (F.apart, 1), "drain": (F.drain, 1),
    "return": (F.return_, 1), "fail": (F.fail, 1), "leave loop": (F.leave_loop, 2), "try": (F.try_, 2), "yield": (F.yield_, 1), "pause": (F.pause, 2),
}
# What stands only in a function that may wait.
TASKS = {"nursery", "pause", "await par for", "files", "channel"}
NAMES, WEIGHTS = list(KINDS), [k[1] for k in KINDS.values()]
HOLDS = NAMES[:NAMES.index("let")]
PAIRS = [(a, b) for a in HOLDS for b in NAMES]


def functions(seed):
    """The functions of a program, each with its pair. Seeds that follow each other go through all pairs."""
    out, own = [], Types(seed)
    for i in range(MANY):
        pair = PAIRS[(seed * MANY + i) % len(PAIRS)]
        out.append((pair, Function(i, random.Random(f"{seed} {i}"), pair, own).text_of()))
    return out


def program(seed, texts, chosen):
    calls = "".join(f"        {'await ' * ('await go' in texts[i])}try{i}(n)\n" for i in chosen)
    return HEAD + Types(seed).text + "".join(texts[i] for i in chosen) + f"fn main() needs {{ alloc, io.term, par, suspend, io.clock, io.fs.read, io.net.listen }} {{\n    for n in 0..5 {{\n{calls}    }}\n}}\n"


def told(command, wave=None, limit=60, **more):
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=limit, errors="replace", env={**os.environ, "ASAN_OPTIONS": "detect_stack_use_after_return=1", **more})
    except subprocess.TimeoutExpired:
        return None, "", "it does not end"
    return p.returncode, p.stdout, "\n".join(l for l in p.stderr.split("\n") if not l.startswith("    in `"))


def refused(text):
    """The functions that are refused, and with what. `None` stands for the rest of the program."""
    found = {}
    for code, name in re.findall(r": (E\d+) .*?(?:\(in `(?:go|try)(\d+)`\))?$", text, re.M):
        found.setdefault(int(name) if name else None, []).append(code)
    return found


def accepted(seed, folder, wave=WAVE, env={}):
    """The functions that are accepted together, what the others were refused with, and what went wrong on the way."""
    pairs, texts = zip(*functions(seed))
    chosen, codes, path = list(range(MANY)), Counter(), folder / f"{seed}.wave"
    # A function that is refused for its types is not looked at again, so its other mistakes show in the next round.
    for _ in range(6):
        path.write_text(program(seed, texts, chosen))
        code, out, err = told([wave, "check", path], **env)
        bad = refused(out)
        if code not in (0, 1) or "panicked" in err: return path, pairs, chosen, codes, f"check: {err[-600:]}"
        if None in bad: return path, pairs, chosen, codes, f"the program itself is refused: {out[:600]}"
        for name, found in bad.items():
            codes.update(set(found))
        if code == 0: return path, pairs, chosen, codes, ""
        if not bad: return path, pairs, chosen, codes, f"check: {out[:600]}"
        chosen = [i for i in chosen if i not in bad]
    return path, pairs, [], codes, ""


def unbalanced(text):
    """The linear values that were made and not ended, or ended twice, in a run that came to its end."""
    count = Counter(m[1] for m in re.finditer(r"^\+(-?\d+)$", text, re.M))
    count.subtract(m[1] for m in re.finditer(r"^-(-?\d+) ", text, re.M))
    return {n: k for n, k in count.items() if k}


def one(seed, folder, wave=WAVE, env={}):
    path, pairs, chosen, codes, wrong = accepted(seed, folder, wave, env)
    drawn = [pairs[i] for i in chosen]
    if wrong or not chosen: return seed, drawn, codes, wrong and f"{path}: {wrong}"
    a = told([wave, "run", "--seed", str(seed), path], **env)
    if a[0] not in (0, 101) or "panicked" in a[2] or "internal error" in a[2]: return seed, drawn, codes, f"{path}: run: {last(a[1])}: {a[2][-600:]}"
    if "assertion is false" in a[2]: return seed, drawn, codes, f"{path}: what was lent has changed: {last(a[1])}: {a[2][-600:]}"
    if a[0] == 0 and (lost := unbalanced(a[1])): return seed, drawn, codes, f"{path}: linear values are lost or ended twice: {lost}"
    binary = path.with_suffix("")
    code, out, err = told([wave, "build", path, "-o", binary, "--sanitize"], limit=300, **env)
    if code: return seed, drawn, codes, f"{path}: does not build: {out[:500]} {err[:500]}"
    b = told([binary], WAVE_SEED=str(seed))
    if a != b: return seed, drawn, codes, f"{path}: compiled it differs after {last(b[1])}:\n  run   {a[0]} {a[1][-200:]!r} {a[2][-300:]}\n  build {b[0]} {b[1][-200:]!r} {b[2][:700]}"
    binary.unlink()
    path.unlink()
    return seed, drawn, codes, "it traps: " + last(a[1]) + a[2] if a[0] else ""


# The rules that keep memory and linear values safe. What they report is what a program here would go wrong by.
GUARDS = re.compile(r"flow\.rs:\d+$"), re.compile(r"\"(E0206|E0207|E0208|E0214|E0303|E0307|E0312|E0403|E0405)\"|\.(leak|outlives)\(")
# Off alone it does no harm: an `errdefer` of what is gone does not run. `tests/reject` looks after what it says.
HARMLESS = "this `errdefer` uses up"


def mistakes(folder):
    """Switches off each of these rules in turn, and says how soon that is found."""
    import mutate
    wave, missed = mutate.build(), []
    for here, (there, _), line in mutate.places():
        if GUARDS[0].match(here) and GUARDS[1].search(line) and HARMLESS not in line:
            begun = time.time()
            tried, _, _, wrong, _ = search(180, 0, folder, wave, {"MUTE": there}, enough=1)
            print(f"src/{here}: {'found' if wrong else 'NOT FOUND'} after {tried} functions and {time.time() - begun:.0f} s: {line[:90]}", flush=True)
            if wrong: print("    " + wrong[0].split(": ", 1)[1][:150].replace("\n", " "))
            else: missed.append(here)
    return bool(missed)


def last(text):
    return next((l for l in reversed(text.splitlines()) if re.match(r"go\d+ \d", l)), "the start")


def search(seconds, first, folder, wave=WAVE, env={}, enough=5):
    """Tries seeds until the time is over or enough is wrong."""
    end, seed, drawn, codes, wrong, traps, tried = time.time() + seconds, first, Counter(), Counter(), [], [], 0
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < enough:
            for _, got, found, text in pool.map(lambda s: one(s, folder, wave, env), range(seed, seed + 2 * JOBS)):
                tried += MANY
                drawn.update(got)
                codes += found
                if text: (traps if text.startswith("it traps") else wrong).append(text)
            seed += 2 * JOBS
    return tried, drawn, codes, wrong, traps


def main():
    if sys.argv[1:2] == ["one"]: return print(program(int(sys.argv[2]), [t for _, t in functions(int(sys.argv[2]))], range(MANY)))
    folder = Path(tempfile.mkdtemp(prefix="wave-shapes-"))
    if sys.argv[1:2] == ["mistakes"]: return mistakes(folder)
    seconds, first = float((sys.argv[1:2] or [60])[0]), int((sys.argv[2:3] or [random.randrange(10**6)])[0])
    tried, drawn, codes, wrong, traps = search(seconds, first, folder)
    print("refused with:", ", ".join(f"{c} {n}" for c, n in codes.most_common()))
    never = [f"{b} in {a}" for a, b in PAIRS if not drawn[a, b]]
    print(f"{len(PAIRS) - len(never)} of {len(PAIRS)} pairs in what was accepted; never: {', '.join(never[:60])}")
    print("\n".join(traps[:3]))
    if not wrong: shutil.rmtree(folder)
    return verdict.over(sum(drawn.values()), wrong, f"from seed {first}: {tried} functions, {sum(drawn.values())} of them accepted and run, {len(traps)} programs that trap, {len(wrong)} findings")


if __name__ == "__main__":
    sys.exit(main())
