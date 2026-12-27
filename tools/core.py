#!/usr/bin/env python3
"""Has the same small programs judged by the rules that are proved and by the checker, and shows where the two differ.

Usage: core.py [SECONDS] [SEED]     (needs `cargo build` first)

A program is of the core of `proofs/Signs.lean`. It is made to be right, and then one thing in it is changed: a clause, a type, a
bound, a pattern, a `return` or a function that is given. `judge.lean` says what the proved rules make of it, with all of
them and with each of the 16 left out, and `wave check` says what the checker makes of the same program written as Wave. Where
the checker accepts what the rules refuse there may be a hole, and the other way round it is stricter than it has to be.
A difference that is known and harmless has a row in STRICTER or LOOSER.

It needs Lean 4.36.0, as `lean` or by its path in the variable LEAN. Without it nothing is tried, and it says so.
"""
import collections, copy, os, random, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

import verdict

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target" / "debug" / "wave"
BUILT = ROOT / "target" / "lean"
# In the order of `off` in judge.lean.
RULES = ["handed", "written", "boxed", "moved", "branch", "exact", "early", "handedM", "oneName", "decided", "noDyn", "oneTag", "openTag", "allTags", "asked", "kept"]
# The checker says where a mark is missing, and the core has no marks. So they are put where it wants them.
MARKS = {"E0119": {"try"}, "E0701": {"await"}, "E0703": {"await", "box"}}
UNNAMED = ["int", "data", "dyn"]
INT, SUSPEND, ALLOC = ("int",), ("atom", 0), ("atom", 1)
ATOMS = {0: "suspend", 1: "alloc", 2: "io.term", 3: "io.clock"}
HEAD = """import clock
import term
fn act0() -> i64 needs { suspend } {
    let n = signal.new()
    notify(n)
    await wait(n)
    0
}
fn act1() -> i64 needs { alloc } {
    _ = box 1
    0
}
fn act2() -> i64 needs { io.term } {
    term.print("x")
    0
}
fn act3() -> i64 needs { io.clock } {
    _ = clock.now()
    0
}
type d0 = copy struct { n: i64 }
type d1 = copy struct { n: i64 }
type err20 = copy enum { mk(i64), other }
type err21 = copy enum { mk(i64), other }
type err22 = copy enum { mk(i64), other }
type tag5[t] = enum { mk(t), other }
type tag6[t] = enum { mk(t), other }
"""


def waits(n):
    return n == SUSPEND or n[0] in ("par", "meth") and n[-1]


def covers(m, n):
    return m[:-1] == n[:-1] and (m[-1] or not n[-1]) if n[0] != "atom" else m == n


def fn_type(pointer, r, fails, needs, p=INT, q=INT):
    return ("fn", pointer, p, q, r, tuple(sorted(fails)), tuple(sorted(needs)))


def sub(t, ts):
    if t[0] == "tv":
        return ts[t[1]] if t[1] < len(ts) else t
    return tuple(sub(x, ts) if isinstance(x, tuple) and x and isinstance(x[0], str) and x[0] not in ("atom", "par", "meth")
                 else tuple(sub(y, ts) for y in x) if i == 5 and t[0] == "fn" else x for i, x in enumerate(t))


# ---- the same program, for Lean and as Wave


class Lean:
    """What judge.lean reads. Variables are counted from the one declared last."""

    def __init__(self, p):
        iface = lambda i: f"( {i['name']} {i['tvs']} {self.param(i['q'], 1, i['needs'])} {self.type(i['ret'])} {self.all(i['fails'])} {self.all(i['needs'])} )"
        self.impls, self.fns = p["impls"], p["fns"]
        impls = " ".join(f"( {int(k == 'dyn')} {n} {i} {g} )" for (k, n, i), g in p["impls"].items())
        self.text = f"( ( {' '.join(map(self.fn, p['fns']))} ) ( {' '.join(map(iface, p['ifs']))} ) ( {impls} ) )"

    def tree(self, *words):
        return f"( {' '.join(map(str, words))} )"

    def all(self, l):
        return self.tree(*map(self.type, l))

    def type(self, t):
        """A type or a need."""
        if len(t) == 1:
            return t[0]
        if t[0] == "fn":
            return self.tree("fn", int(t[1]), *map(self.type, t[2:5]), self.all(t[5]), self.all(t[6]))
        return self.tree(t[0], *(self.type(x) if isinstance(x, tuple) else int(x) for x in t[1:]))

    def given(self, ts, takes, method):
        """Type arguments. A struct or a number that stands for an error is an enum of its own here, since the core has
        no other errors. No pattern names it, just as none can in Wave."""
        def one(i, t):
            fails = method or any(p["type"][0] == "fn" and ("tv", i) in p["type"][5] for p in takes)
            return ("tag", 90 + UNNAMED.index(t[0]), t) if fails and t[0] in UNNAMED else t
        return self.all(one(i, t) for i, t in enumerate(ts))

    def param(self, p, j, needs):
        # In Wave a type without `needs` is open only where the clause names the parameter, and else it needs nothing.
        return self.tree(int(p["lent"]), self.type(p["type"]), int(p["open"] and named(needs, j) is not None))

    def fn(self, f):
        bounds = self.tree(*(self.tree(*b) for b in f["bounds"]))
        return self.tree(bounds, self.param(f["p"], 0, f["needs"]), self.param(f["q"], 1, f["needs"]), self.type(f["ret"]), self.all(f["fails"]), self.all(f["needs"]), self.expr(f["body"], ["p", "q"]))

    def expr(self, e, g):
        k, at = e[0], lambda x: g.index(x)
        go = lambda e, *new: self.expr(e, [*new, *g])
        maybe = lambda t: self.type(t) if t else "none"
        match k:
            case "num" | "data" | "act" | "name":
                return self.tree(k, e[1])
            case "var":
                return self.tree(k, at(e[1]))
            case "tag" | "dyn":
                return self.tree(k, e[1], go(e[2]))
            case "pair":
                return self.tree(k, go(e[1]), go(e[2]))
            case "fst" | "snd" | "box" | "fail" | "ret":
                return self.tree(k, go(e[1]))
            case "bind" | "new":
                return self.tree(k, maybe(e[2]), go(e[3]), go(e[4], e[1]))
            case "set":
                return self.tree(k, at(e[1]), go(e[2]))
            case "ite":
                return self.tree(k, *map(go, e[1:]))
            case "clos":
                return self.tree(k, self.type(e[2]), self.type(e[4]), maybe(e[5]), go(e[6], e[1], e[3]))
            case "call":
                takes = self.fns[e[1]]["p"], self.fns[e[1]]["q"]
                return self.tree(k, e[1], self.given(e[2], takes, False), go(e[4]), go(e[5]))
            case "app":
                return self.tree(k, *map(go, e[1:]))
            case "meth":
                # For a struct the checker goes by the function in the `impl`, and the core by the interface, which allows more.
                if (own := self.impls.get((*e[3], e[1]))) is not None:
                    return self.tree("call", own, self.given(e[2], [], True), go(e[4]), go(e[5]))
                return self.tree(k, e[1], self.given(e[2], [], True), go(e[4]), go(e[5]))
            case "catch":
                return self.tree(k, go(e[1]), e[2], go(e[4], e[3]), go(e[5]))
            case "only":
                return self.tree(k, go(e[1]), e[2], go(e[4], e[3]))
        raise ValueError(k)


class Wave:
    """The program as Wave. `marks` holds which calls have a `try` and an `await`, by their number."""

    def __init__(self, p, marks, head):
        self.p, self.marks, self.calls, self.pairs = p, marks, 0, {}
        impls = {g: key for key, g in p["impls"].items()}
        text = [self.fn(f, f"f{i}") for i, f in enumerate(p["fns"]) if i not in impls]
        for i, f in enumerate(p["ifs"]):
            q = self.param(f["q"])
            text.append(f"interface if{i} {{\n    fn m{f['name']}{self.generics([[]] * f['tvs'])}(p: self, q: {q}) -> {self.type(f['ret'])} {self.clauses(f, i)}\n}}\n")
        for g, (k, n, i) in impls.items():
            on = f"d{n}" if k == "data" else f"dyn[if{n}]"
            text.append(f"impl if{i} for {on} {{\n{self.fn(p['fns'][g], 'm' + str(p['ifs'][i]['name']))}}}\n")
        made = [f"type duo{i} = copy struct {{ l: {a}, r: {b} }}\n" for (a, b), i in self.pairs.items()]
        self.text, self.places = "", {}
        for piece in re.split("(\x01\\d+\x02)", head + "".join(made + text)):
            if piece[:1] == "\x01":
                self.places[self.text.count("\n") + 1, len(self.text) - self.text.rfind("\n")] = int(piece[1:-1])
            else:
                self.text += piece

    def generics(self, bounds):
        return "[" + ", ".join(f"s{i}" + (": " + " + ".join(f"if{j}" for j in b) if b else "") for i, b in enumerate(bounds)) + "]" if bounds else ""

    def type(self, t, open=False):
        match t[0]:
            case "int":
                return "i64"
            case "data":
                return f"d{t[1]}"
            case "dyn":
                return f"dyn[if{t[1]}]"
            case "tv":
                return f"s{t[1]}"
            case "tag":
                return f"tag{t[1]}[{self.type(t[2])}]" if t[1] < 20 else f"err{t[1]}"
            case "box":
                return f"box[{self.type(t[1])}]"
            case "pair":
                return "duo" + str(self.pairs.setdefault((self.type(t[1]), self.type(t[2])), len(self.pairs)))
            case "lk":
                return "pq"[t[1]]
            case "lm":
                return f"s{t[1]}.m{t[2]}"
            case "fn":
                fails = f" fails {' | '.join(map(self.type, t[5]))}" if t[5] else ""
                needs = "" if open else " " + self.needs(t[6])
                return f"{'fnptr' if t[1] else 'fn'}({self.type(t[2])}, {self.type(t[3])}) -> {self.type(t[4])}{fails}{needs}"
        raise ValueError(t)

    def needs(self, ns):
        one = lambda n: ATOMS[n[1]] if n[0] == "atom" else "await " * bool(n[-1]) + ("pq"[n[1]] if n[0] == "par" else f"s{n[1]}.m{n[2]}")
        return f"needs {{ {', '.join(map(one, ns))} }}" if ns else "needs {}"

    def clauses(self, f, _=None):
        return (f"fails {' | '.join(map(self.type, f['fails']))} " if f["fails"] else "") + self.needs(f["needs"])

    def param(self, p):
        return "mut " * p["lent"] + self.type(p["type"], p["open"])

    def fn(self, f, name):
        return f"fn {name}{self.generics(f['bounds'])}(p: {self.param(f['p'])}, q: {self.param(f['q'])}) -> {self.type(f['ret'])} {self.clauses(f)} {{\n{self.block(f['body'])}\n}}\n"

    def called(self, text):
        i, self.calls = self.calls, self.calls + 1
        return "".join(f"{m} " for m in ("try", "await", "box") if m in self.marks.get(i, ())) + f"\x01{i}\x02" + text

    def block(self, e):
        """The lines of a block that gives `e`."""
        if e[0] in ("bind", "new"):
            of = f": {self.type(e[2])}" if e[2] else ""
            return f"{'let' if e[0] == 'bind' else 'var'} {e[1]}{of} = {self.expr(e[3])}\n{self.block(e[4])}"
        if e[0] == "set":
            return f"{e[1]} = {self.expr(e[2])}\n0"
        if e[0] in ("fail", "ret"):
            return f"{'fail' if e[0] == 'fail' else 'return'} {self.expr(e[1])}"
        return self.expr(e)

    def given(self, e, lent):
        return "mut " * lent + self.expr(e)

    def expr(self, e):
        types = lambda ts: f"[{', '.join(map(self.type, ts))}]" if ts else ""
        match e[0]:
            case "num":
                return str(e[1])
            case "var":
                return e[1]
            case "data":
                return f"d{e[1]}(n: 0)"
            case "act":
                return self.called(f"act{e[1]}()")
            case "name":
                return f"f{e[1]}"
            case "tag":
                return f"{'tag' if e[1] < 20 else 'err'}{e[1]}.mk({self.expr(e[2])})"
            case "dyn":
                return f"dyn[if{e[1]}]({self.expr(e[2])})"
            case "pair":
                a, b = e[3]
                return f"{self.type(('pair', a, b))}(l: {self.expr(e[1])}, r: {self.expr(e[2])})"
            case "fst" | "snd":
                return f"{self.expr(e[1])}.{'l' if e[0] == 'fst' else 'r'}"
            case "box":
                return f"box {self.expr(e[1])}"
            case "bind" | "new" | "set" | "fail" | "ret":
                return f"{{\n{self.block(e)}\n}}"
            case "ite":
                return f"if {self.expr(e[1])} != 0 {{\n{self.block(e[2])}\n}} else {{\n{self.block(e[3])}\n}}"
            case "clos":
                return f"fn({e[1]}: {self.type(e[2])}, {e[3]}: {self.type(e[4])}) {{\n{self.block(e[6])}\n}}"
            case "call":
                f = self.p["fns"][e[1]]
                return self.called(f"f{e[1]}{'' if e[3] else types(e[2])}({self.given(e[4], f['p']['lent'])}, {self.given(e[5], f['q']['lent'])})")
            case "app":
                return self.called(f"{self.expr(e[1])}({self.expr(e[2])}, {self.expr(e[3])})")
            case "meth":
                return self.called(f"m{self.p['ifs'][e[1]]['name']}{types([*e[2], *[e[3]] * (e[3][0] != 'data')]) if e[2] else ''}({self.expr(e[4])}, {self.expr(e[5])})")
            case "catch" | "only":
                tag = f"{'tag' if e[2] < 20 else 'err'}{e[2]}"
                rest = f"_ => {{\n{self.block(e[5])}\n}}" if e[0] == "catch" else f"{tag}.other => 0"
                return f"{self.expr(e[1])} catch {e[3]}e {{\nmatch {e[3]}e {{\n{tag}.mk({e[3]}) => {{\n{self.block(e[4])}\n}},\n{rest},\n}}\n}}"
        raise ValueError(e[0])


# ---- making programs

def param(type=INT, open=False, lent=False):
    return {"type": type, "open": open, "lent": lent}


def named(ns, i):
    """How a clause names the parameter `i`: not, or with whether it may wait."""
    return next((n[2] for n in ns if n[:2] == ("par", i)), None)


class Place:
    """Where code stands: which variables it has, what it may do and fail with, and what a `return` gives."""

    def __init__(self, vars, may, fails, ret, depth):
        self.vars, self.may, self.fails, self.ret, self.depth = vars, frozenset(may), frozenset(fails), ret, depth

    def with_(self, name, type, does=None, fails=None, changes=False):
        return Place([*self.vars, (name, type, does, fails, changes)], self.may, self.fails, self.ret, self.depth)

    def allows(self, ns):
        return all(any(covers(m, n) for m in self.may) for n in ns)


class Program:
    """A random program that is right, as far as this can tell."""

    def __init__(self, seed):
        self.r, self.count = random.Random(seed), 0
        self.ifs, self.impls, self.fns = [], {}, {}
        self.fails_of = lambda some=0.4: tuple(e for e in (("tag", 20, INT), ("tag", 21, INT), ("tag", 22, INT)) if self.r.random() < some)
        # The functions are made from the last to the first, so that each may call those behind it.
        self.leaves = range(100, 106)
        for i in self.leaves:
            needs, fails = () if i < 102 else self.atoms(), () if i < 103 else self.fails_of()
            if i % 2 and self.r.random() < 0.8:
                # Often two of one type, since a `fnptr` stands only where that very type is wanted.
                needs, fails = self.fns[i - 1]["needs"], self.fns[i - 1]["fails"]
            body = ["ite", ["var", "p"], ["fail", ["tag", self.r.choice(fails)[1], ["num", 3]]], ["num", 0]] if fails else ["num", 0]
            for n in needs:
                body = ["bind", self.name(), None, ["act", n[1]], body]
            self.fns[i] = {"bounds": [], "p": param(), "q": param(), "ret": INT, "fails": fails, "needs": needs, "body": body}
        for i in range(self.r.randrange(1, 3)):
            self.interface(i)
        for i in reversed(range(self.r.randrange(3, 7))):
            self.other(i)
        if self.r.random() < 0.5:
            self.relay()
        # Numbers without gaps: `main`, the others, then what they use.
        self.function(-1, [], param(), param(), INT, (("atom", 0), ("atom", 1), ("atom", 2), ("atom", 3)), self.fails_of(), size=4)
        order = {g: i for i, g in enumerate(sorted(self.fns))}
        self.made = {"fns": [self.fns[g] for g in sorted(self.fns)], "ifs": self.ifs, "impls": {k: order[g] for k, g in self.impls.items()}}
        for e in walk(self.made):
            if e[0] in ("call", "name"):
                e[1] = order[e[1]]

    def name(self):
        self.count += 1
        return f"v{self.count}"

    def atoms(self, some=0.3):
        got = {("atom", a) for a in ATOMS if self.r.random() < some}
        return tuple(sorted(got | ({ALLOC} if SUSPEND in got else set())))

    def pointer(self, i):
        f = self.fns[i]
        return fn_type(1, f["ret"], f["fails"], f["needs"])

    def interface(self, i):
        tvs = int(self.r.random() < 0.5)
        name = 0 if i and self.r.random() < 0.3 else i
        q, needs, fails = param(), set(self.atoms()), set(self.fails_of())
        if self.r.random() < 0.8:
            q = param(fn_type(0, INT, (("tv", 0),) if tvs else (), ()), open=True)
            wait = self.r.random() < 0.4
            needs |= {("par", 1, wait)} | ({ALLOC} if wait else set())
            fails |= {("tv", 0)} if tvs else set()
            fails |= {("lk", 1)} if self.r.random() < 0.4 else set()
        self.ifs.append({"name": name, "tvs": tvs, "q": q, "ret": INT, "fails": tuple(sorted(fails)), "needs": tuple(sorted(needs))})
        for n in range(self.r.randrange(1, 3)):
            g = 90 + 2 * i + n
            keep = lambda x: x[0] not in ("atom", "tag") or self.r.random() < 0.8 or x == ALLOC
            self.impls["data", n, i] = g
            self.function(g, [[]] * tvs, param(("data", n)), q, INT, tuple(filter(keep, sorted(needs))), tuple(filter(keep, sorted(fails))))

    def relay(self):
        """A function that names a parameter with a limit and hands it on, as it is or from inside a closure. The limits
        fit, or one of them leaves out all but the pause."""
        r = self.r
        limit = tuple(sorted({*self.atoms(0.6), *((SUSPEND, ALLOC) if r.random() < 0.5 else ())}))
        pause = {SUSPEND, ALLOC} & set(limit) if SUSPEND in limit else set()
        less = lambda: limit if r.random() < 0.5 else tuple(sorted(pause))

        def taker(g, type_needs, body=None):
            """`fn(p: fn() needs {..}) needs {..}`, which calls `p` unless it has another body."""
            wait = r.random() < 0.5
            clause = {("par", 0, wait), *({SUSPEND, ALLOC} & set(type_needs))} | ({ALLOC} if wait else set()) if r.random() < 0.8 else set(type_needs)
            call = body or ["bind", self.name(), None, ["app", ["var", "p"], ["num", 0], ["num", 0]], ["num", 0]]
            self.fns[g] = {"bounds": [], "p": param(fn_type(0, INT, (), type_needs)), "q": param(), "ret": INT, "fails": (), "needs": tuple(sorted(clause)), "body": call}
            return clause

        taker(80, less())
        hand = ["call", 80, [], False, ["var", "p"], ["num", 0]]
        more = set()
        if r.random() < 0.6:
            said = less()
            more = {n for n in taker(81, said) if n[0] == "atom"}
            hand = ["call", 81, [], False, ["clos", self.name(), INT, self.name(), INT, INT, hand], ["num", 0]]
        mine = taker(82, limit, ["bind", self.name(), None, hand, ["num", 0]])
        self.fns[82]["needs"] = tuple(sorted({*mine, *more}))

    def given(self, i, error, value):
        """A parameter that is a function, and what the clauses say of it."""
        ret = value or INT
        if self.r.random() < 0.7:
            wait = self.r.random() < 0.4
            type = fn_type(0, ret, (error,) if error else (), ())
            likes = self.r.random() < 0.4
            return param(type, open=True), {("par", i, wait)} | ({ALLOC} if wait else set()), ({("lk", i)} if likes else set()) | ({error} if error else set())
        fails, needs = ((error,) if error else self.fails_of()), self.atoms()
        return param(fn_type(0, ret, fails, needs)), {("par", i, True)} if self.r.random() < 0.7 else set(), {error} if error else set(fails)

    def other(self, i):
        """A function that is given things."""
        roll, needs, fails, bounds, p, q = self.r.random(), set(self.atoms(0.5)), set(self.fails_of()), [], param(), param()
        ret = INT
        if roll < 0.25:
            bounds, taken = [[]], self.r.random() < 0.5
            p, n, f = self.given(0, ("tv", 0) if taken else None, None if taken else ("tv", 0))
            needs, fails = needs | n, fails | f
            if taken and self.r.random() < 0.5:
                bounds = [[], []]
                q, n, f = self.given(1, ("tv", 1), None)
                needs, fails = needs | n, fails | f
        elif roll < 0.5:
            all = range(len(self.ifs))
            bounds = [[b for b in all if self.r.random() < 0.7] or [0]]
            p = param(("tv", 0))
            for b in bounds[0]:
                j = self.ifs[b]
                if sum(self.ifs[c]["name"] == j["name"] for c in bounds[0]) == 1:
                    wait = any(waits(n) for n in j["needs"] if n[0] == "atom")
                    needs |= {("meth", 0, j["name"], wait)} | ({ALLOC} if wait else set()) if self.r.random() < 0.8 else {n for n in j["needs"] if n[0] == "atom"}
                    fails |= {("lm", 0, j["name"])} if self.r.random() < 0.8 else set()
            if self.r.random() < 0.6:
                q, n, f = self.given(1, None, None)
                needs, fails = needs | n, fails | f
        elif roll < 0.6:
            p = param(self.pointer(self.r.choice(self.leaves)), lent=True)
        elif roll < 0.7:
            ret = self.pointer(self.r.choice(self.leaves))
        else:
            p, n, f = self.given(0, None, None)
            needs, fails = needs | n, fails | f
            if self.r.random() < 0.4:
                q, n, f = self.given(1, None, None)
                needs, fails = needs | n, fails | f
        self.function(i, bounds, p, q, ret, needs, fails)

    def function(self, i, bounds, p, q, ret, needs, fails, size=2):
        needs, fails = tuple(sorted(set(needs))), tuple(sorted(set(fails)))
        vars = []
        for j, a in enumerate((p, q)):
            t = a["type"]
            does = failing = None
            if t[0] == "fn" and not a["lent"]:
                does = {("par", j, bool(named(needs, j)))} if a["open"] else set(t[6])
                failing = set(t[5]) | ({("lk", j)} if ("lk", j) in fails else set())
            vars.append(("pq"[j], t, does, failing, a["lent"]))
        self.current = {"bounds": bounds, "needs": needs, "fails": fails}
        body = self.body(Place(vars, needs, fails, ret, 0), ret, size)
        self.fns[i] = {"bounds": bounds, "p": p, "q": q, "ret": ret, "fails": fails, "needs": needs, "body": body}

    def body(self, at, type, size):
        """Some things in a row, and then a value of this type."""
        r = self.r
        if size == 0:
            return self.value(at, type)
        x, roll = self.name(), r.random()
        if roll < 0.12 and ALLOC in at.may:
            v, t = self.pointed(at)
            return ["bind", x, ("box", t) if r.random() < 0.5 else None, ["box", v], self.body(at.with_(x, ("box", t), set(t[6]), set(t[5])), type, size - 1)]
        if roll < 0.24:
            (v, t), y = self.pointed(at), self.name()
            pair = ["pair", v, ["num", 1], (t, INT)]
            return ["bind", x, None, pair, ["bind", y, None, ["fst", ["var", x]], self.body(at.with_(y, t, set(t[6]), set(t[5])), type, size - 1)]]
        if roll < 0.36:
            v, t = self.pointed(at)
            rest = self.body(at.with_(x, t, set(t[6]), set(t[5]), True), type, size - 1)
            return ["new", x, t if r.random() < 0.5 else None, v, ["bind", self.name(), None, ["set", x, self.less(at, t)], rest] if r.random() < 0.7 else rest]
        if roll < 0.46:
            v, t = self.pointed(at)
            return ["bind", x, t if r.random() < 0.7 else None, ["ite", self.number(at), v, self.less(at, t)], self.body(at.with_(x, t, set(t[6]), set(t[5])), type, size - 1)]
        if roll < 0.52 and at.fails & {("tag", k, INT) for k in (20, 21, 22)}:
            e = r.choice(sorted(t for t in at.fails if t[0] == "tag"))
            return ["bind", x, None, ["ite", self.number(at), ["fail", ["tag", e[1], self.number(at)]], ["num", 2]], self.body(at.with_(x, INT), type, size - 1)]
        if roll < 0.6 and at.ret:
            return ["bind", x, None, ["ite", self.number(at), ["ret", self.value(at, at.ret)], ["num", 2]], self.body(at.with_(x, INT), type, size - 1)]
        given = [v for v in at.vars if v[0] in ("p", "q") and v[1][0] == "fn" and not v[4]]
        if roll < 0.68 and given and r.random() < 0.5:
            v = r.choice(given)
            return ["bind", x, None, ["var", v[0]], self.body(at.with_(x, *v[1:4]), type, size - 1)]
        lends = [i for i, f in self.fns.items() if f["p"]["lent"] and at.allows(f["needs"]) and set(f["fails"]) <= at.fails]
        if roll < 0.68 and lends:
            i = r.choice(lends)
            t = self.fns[i]["p"]["type"]
            rest = self.body(at.with_(x, t, set(t[6]), set(t[5]), True), type, size - 1)
            return ["new", x, t if r.random() < 0.5 else None, self.less(at, t), ["bind", self.name(), None, ["call", i, [], False, ["var", x], self.number(at)], rest]]
        dyns = [i for i, f in enumerate(self.ifs) if not f["tvs"]]
        if roll < 0.75 and dyns and ALLOC in at.may:
            i = r.choice(dyns)
            n = r.choice([n for _, n, j in self.impls if j == i])
            return ["bind", x, None, ["dyn", i, ["data", n]], self.body(at.with_(x, ("dyn", i)), type, size - 1)]
        for v in at.vars:
            # What a type parameter stands for can only be dropped.
            if v[1][0] == "fn" and v[1][4][0] == "tv" and at.allows(v[2]) and set(v[3]) <= at.fails:
                return ["bind", x, None, ["app", ["var", v[0]], ["num", 0], ["num", 0]], self.body(at, type, size - 1)]
        return ["bind", x, None, self.does(at), self.body(at.with_(x, INT), type, size - 1)]

    def number(self, at):
        known = [v[0] for v in at.vars if v[1] == INT and v[0]]
        return ["var", self.r.choice(known)] if known and self.r.random() < 0.6 else ["num", self.r.randrange(3)]

    def pointed(self, at):
        """The name of a function that may be stored."""
        i = self.r.choice(self.leaves)
        return ["name", i], self.pointer(i)

    def less(self, at, t):
        """Another value of the type `t`, which is a `fnptr`."""
        fits = lambda s: s == t
        known = [["var", v[0]] for v in at.vars if fits(v[1])] + [["name", i] for i in self.leaves if fits(self.pointer(i))]
        return self.r.choice(known)

    def value(self, at, t):
        if t == INT:
            return self.does(at) if self.r.random() < 0.6 else self.number(at)
        if t[0] == "fn":
            return self.less(at, t)
        if t[0] == "data":
            return ["data", t[1]]
        raise ValueError(t)

    def does(self, at):
        """A number that something is done for."""
        r = self.r
        if at.depth > 3:
            return self.number(at)
        for _ in range(12):
            roll = r.random()
            if roll < 0.12:
                if acts := [n[1] for n in at.may if n[0] == "atom"]:
                    return ["act", r.choice(sorted(acts))]
            elif roll < 0.35:
                known = [v for v in at.vars if v[1][0] == "fn" and v[1][2:5] == (INT, INT, INT) and v[2] is not None and at.allows(v[2])]
                if known:
                    v = r.choice(known)
                    if got := self.handled(at, ["app", ["var", v[0]], self.number(at), self.number(at)], v[3]):
                        return got
            elif roll < 0.5:
                if got := self.method(at):
                    return got
            elif got := self.call(at):
                return got
        return self.number(at)

    def handled(self, at, call, fails):
        """A call that fails with these, with a `catch` around it if that may not leave or if it is time for one."""
        fails, r, x = set(fails), self.r, self.name()
        tags = sorted(t for t in fails if t[0] == "tag")
        catches = tags and len(tags) == len(fails) and len({t[1] for t in tags}) == len(tags)
        if fails <= at.fails and not (catches and r.random() < 0.4):
            return call
        if not catches:
            return None
        tag = r.choice(tags)
        inner = Place(at.vars, at.may, at.fails, at.ret, at.depth + 2)
        arm = self.body(inner.with_(x, tag[2]), INT, 0)
        if len(tags) == 1 and r.random() < 0.3:
            return ["only", call, tag[1], x, arm]
        return ["catch", call, tag[1], x, arm, self.body(inner, INT, 0)]

    def closure(self, at, t, may, fails):
        x, y = self.name(), self.name()
        inner = Place([*((n, s, d, f, False) for n, s, d, f, _ in at.vars), (x, t[2], None, None, False), (y, t[3], None, None, False)], may, fails, t[4], at.depth + 1)
        return ["clos", x, t[2], y, t[3], t[4], self.body(inner, t[4], self.r.randrange(2))]

    def argument(self, at, a, t, name, like):
        """Something for the parameter `a`, whose type is `t` here. Also what it does and fails with, if it is a function."""
        r = self.r
        if t[0] != "fn":
            if t == INT:
                return self.number(at), (), ()
            known = [["var", v[0]] for v in at.vars if v[1] == t]
            return (r.choice(known) if known else ["data", t[1]] if t[0] == "data" else None), (), ()
        if a["open"]:
            may = {n for n in at.may if name or not waits(n)} if name is not None else set()
        else:
            may = {n for n in t[6] if name is None or n in at.may}
        fails = set(t[5]) | (at.fails if like else set())
        fits = lambda does, failing: does is not None and all(any(covers(m, n) for m in may) for n in does) and set(failing) <= fails
        inside = lambda s: s[1] if s[0] == "box" else s
        known = [(["var", v[0]], v[2], v[3]) for v in at.vars if inside(v[1])[0] == "fn" and inside(v[1])[2:5] == t[2:5] and not (t[1] and not inside(v[1])[1]) and fits(v[2], v[3])]
        known += [(["name", i], self.fns[i]["needs"], self.fns[i]["fails"]) for i in self.leaves if self.pointer(i)[2:5] == t[2:5] and fits(self.fns[i]["needs"], self.fns[i]["fails"])]
        known += [k for k in known if k[0][1] in ("p", "q")] * 6
        if t[1] or known and r.random() < 0.5:
            return r.choice(known) if known else (None, (), ())
        return self.closure(at, t, may, fails), may if name is not None else (), fails

    def call(self, at):
        r = self.r
        some = [i for i in self.fns if i not in self.impls.values()]
        i = r.choice(some)
        f, ts = self.fns[i], []
        if f["ret"] != INT:
            return None
        infer = False
        used = [t for a in (f["p"], f["q"]) if a["type"][0] == "fn" for t in a["type"][5]] if f["bounds"] else []
        for s, bound in enumerate(f["bounds"]):
            own = [("tv", j) for j, b in enumerate(self.current["bounds"]) if set(bound) <= set(b) and (bound or ("tv", j) in at.fails)]
            if bound:
                ts.append(r.choice(own + [("data", n) for n in (0, 1) if all(("data", n, b) in self.impls for b in bound)]
                    + [("dyn", b) for b in bound if len(bound) == 1 and any(v[1] == ("dyn", b) for v in at.vars)] or [None]))
            elif ("tv", s) in used:
                ts.append(r.choice(own + [("tag", 20, INT), ("tag", 21, INT), ("tag", 5, INT), ("tag", 5, INT), ("tag", 5, ("data", 0)), ("tag", 6, INT)]))
            else:
                ts.append(r.choice([INT, ("data", 0), *[self.pointer(j) for j in self.leaves]]))
                infer = r.random() < 0.6
        if None in ts:
            return None
        args, does, fails = [], set(), set()
        if f["p"]["lent"]:
            return None
        for j, a in enumerate((f["p"], f["q"])):
            if a["lent"]:
                continue
            e, d, x = self.argument(at, a, sub(a["type"], ts), named(f["needs"], j), ("lk", j) in f["fails"])
            if e is None:
                return None
            args.append(e)
            does |= set(d) if named(f["needs"], j) is not None else set()
            fails |= set(x) if ("lk", j) in f["fails"] else set()
        for n in f["needs"]:
            does |= {n} if n[0] == "atom" else self.behind(ts[n[1]], n[2], f["bounds"][n[1]])[0] if n[0] == "meth" else set()
        for t in f["fails"]:
            fails |= self.behind(ts[t[1]], t[2], f["bounds"][t[1]])[1] if t[0] == "lm" else {sub(t, ts)} if t[0] != "lk" else set()
        if not at.allows(does):
            return None
        infer = infer and args[0][0] == "clos"
        return self.handled(at, ["call", i, ts, infer, *args], fails)

    def behind(self, t, m, bound):
        """What the method `m` of `t` does and fails with by itself."""
        i = next(b for b in bound if self.ifs[b]["name"] == m)
        if t[0] == "tv":
            return {n for n in self.current["needs"] if n[:3] == ("meth", t[1], m)} or {("meth", t[1], m, True)}, {("lm", t[1], m)}
        f = self.ifs[i] if t[0] == "dyn" else self.fns[self.impls["data", t[1], i]]
        return {n for n in f["needs"] if n[0] == "atom"}, {x for x in f["fails"] if x[0] == "tag"}

    def method(self, at):
        r = self.r
        on = [(["var", v[0]], v[1], i) for v in at.vars if v[1][0] == "tv" for i in self.current["bounds"][v[1][1]]]
        on = [x for x in on if sum(self.ifs[c]["name"] == self.ifs[x[2]]["name"] for c in self.current["bounds"][x[1][1]]) == 1]
        on = on * 4 + [(["var", v[0]], v[1], v[1][1]) for v in at.vars if v[1][0] == "dyn"] * 2 
        on += [(["data", n], ("data", n), i) for _, n, i in self.impls if len(self.ifs) == 1 or self.ifs[0]["name"] != self.ifs[1]["name"]]
        if not on:
            return None
        e, t, i = r.choice(on)
        f = self.ifs[i]
        ts = [r.choice([("tag", 20, INT), ("tag", 5, INT), ("tag", 6, INT), *(("tv", j) for j in range(len(self.current["bounds"])) if ("tv", j) in at.fails)])] if f["tvs"] else []
        a, d, x = self.argument(at, f["q"], sub(f["q"]["type"], ts), named(f["needs"], 1), ("lk", 1) in f["fails"])
        if a is None:
            return None
        said = self.fns.get(self.impls["data", t[1], i]) if t[0] == "data" else f
        if not said:
            return None
        own, errs = {n for n in said["needs"] if n[0] == "atom"}, {sub(x, ts) for x in said["fails"] if x[0] in ("tag", "tv")}
        if t[0] == "tv":
            m = [n for n in self.current["needs"] if n[:3] == ("meth", t[1], f["name"])]
            own = set(m) or own
            if ("lm", t[1], f["name"]) in self.current["fails"]:
                errs = {("lm", t[1], f["name"])} | {sub(x, ts) for x in f["fails"] if x[0] == "tv"}
        does = own | (set(d) if named(f["needs"], 1) is not None else set())
        if not at.allows(does):
            return None
        return self.handled(at, ["meth", i, ts, t, e, a], errs | (set(x) if ("lk", 1) in f["fails"] else set()))


def seen(p):
    """Every expression, the kind of the one around it, whether that is in a closure, and the variables it sees."""
    def inside(e, around, closed, vars):
        yield e, around, closed, vars
        new = {"bind": [(4, e[1:2])], "new": [(4, e[1:2])], "clos": [(6, e[1:4:2])], "catch": [(4, e[3:4])], "only": [(4, e[3:4])]}.get(e[0], [])
        for i, x in enumerate(e):
            if isinstance(x, list) and x and isinstance(x[0], str):
                yield from inside(x, e[0], closed or e[0] == "clos", vars + [n for j, ns in new if i == j for n in ns])
    for f in p["fns"]:
        yield from inside(f["body"], "function", False, ["p", "q"])


def walk(p):
    """Every expression, those in it after it."""
    def inside(e):
        yield e
        for x in e:
            if isinstance(x, list) and x and isinstance(x[0], str):
                yield from inside(x)
    for f in p["fns"]:
        yield from inside(f["body"])


# ---- changing one thing

def type_of(p, e, vars):
    """The type of `e` where it can be told at once."""
    match e[0]:
        case "num" | "act":
            return INT
        case "data":
            return ("data", e[1])
        case "name":
            f = p["fns"][e[1]]
            return fn_type(1, f["ret"], f["fails"], f["needs"], f["p"]["type"], f["q"]["type"])
        case "var":
            return vars.get(e[1])
        case "tag":
            t = type_of(p, e[2], vars)
            return t and ("tag", e[1], t)
        case "ite":
            # Two functions give a union of what they do, which the core does not write as the checker does.
            t = type_of(p, e[2], vars) or type_of(p, e[3], vars)
            return t if t and t[0] != "fn" else None
        case "fst":
            t = type_of(p, e[1], vars)
            return t and t[0] == "pair" and t[1] or None
        case "bind" | "new":
            return type_of(p, e[4], {**vars, e[1]: e[2] or type_of(p, e[3], vars)})
    return None


def first(e):
    """The first `return` in a closure, with the variables it sees, or else its end."""
    def returns(e, vars):
        if e[0] == "ret":
            yield e[1], vars
        for x in e[1:]:
            if isinstance(x, list) and x and isinstance(x[0], str) and x[0] != "clos":
                yield from returns(x, vars)
    return next(returns(e, {}), (e, {}))[0]


def settle(p):
    """Works out what Wave leaves unsaid: what a closure gives, the types of a pair, and type arguments that are not written."""
    def go(e, vars, want=None):
        k = e[0]
        if k == "clos":
            e[5] = want[4] if want and want[0] == "fn" else None
            go(e[6], {**vars, e[1]: e[2], e[3]: e[4]})
        elif k in ("call", "meth"):
            if k == "meth":
                # Wave finds the interface by the type of the first argument and the name of the method.
                on = type_of(p, e[4], vars) or e[3]
                has = f["bounds"][on[1]] if on[0] == "tv" else [on[1]] if on[0] == "dyn" else [i for t, n, i in p["impls"] if (t, n) == on]
                named = [i for i in has if p["ifs"][i]["name"] == p["ifs"][e[1]]["name"]]
                e[1], e[3] = named[0] if len(named) == 1 else e[1], on
            takes = [p["fns"][e[1]]["p"], p["fns"][e[1]]["q"]] if k == "call" else [None, p["ifs"][e[1]]["q"]]
            if k == "call" and e[3]:
                t = e[4][0] == "clos" and type_of(p, first(e[4][6]), {**vars, e[4][1]: INT, e[4][3]: INT})
                if t and t[0] in ("int", "data", "fn"):
                    e[2] = [t]
                else:
                    e[3] = False
            for a, x in zip(takes, e[4:]):
                go(x, vars, a and sub(a["type"], e[2]))
            if k == "call" and e[3]:
                e[4][5] = None
        elif k in ("bind", "new"):
            go(e[3], vars)
            go(e[4], {**vars, e[1]: e[2] or type_of(p, e[3], vars)})
        elif k in ("catch", "only"):
            go(e[1], vars)
            go(e[4], vars)
            if k == "catch":
                go(e[5], vars)
        else:
            for x in e[1:]:
                if isinstance(x, list) and x and isinstance(x[0], str):
                    go(x, vars)
            if k == "pair":
                e[3] = tuple(type_of(p, x, vars) or INT for x in e[1:3])
    for f in p["fns"]:
        go(f["body"], {"p": f["p"]["type"], "q": f["q"]["type"]})
    return p


def other_needs(r, ns, more=()):
    """The needs with one left out, put in, or changed about whether it may wait."""
    ns = list(ns)
    turned = [n for n in ns if n[0] in ("par", "meth")]
    roll = r.random()
    if ns and roll < 0.55:
        ns.remove(r.choice(ns))
    elif turned and roll < 0.8:
        n = r.choice(turned)
        ns[ns.index(n)] = (*n[:-1], not n[-1])
    else:
        n = r.choice([("atom", a) for a in ATOMS] + list(more))
        # `needs { f, await f }` says one thing twice.
        ns = [m for m in ns if m[0] == "atom" or m[:-1] != n[:-1]] + [n]
    return tuple(sorted(set(ns)))


def other_fails(r, fs, more=()):
    fs = list(fs)
    if fs and r.random() < 0.7:
        fs.remove(r.choice(fs))
    else:
        fs.append(r.choice([("tag", 20, INT), ("tag", 21, INT), ("tag", 22, INT), *more]))
    return tuple(sorted(set(fs)))


def other_type(r, t):
    """A function type that says something else."""
    return (*t[:5], other_fails(r, t[5]), t[6]) if r.random() < 0.4 else (*t[:6], other_needs(r, t[6]))


def changed(p, r):
    """The program with one thing in it changed, and what that was: the place, or the kinds of the expressions."""
    p = copy.deepcopy(p)
    plain = [i for i, f in enumerate(p["fns"]) if not f["bounds"] and f["p"]["type"] == f["q"]["type"] == INT and f["ret"] == INT and i not in p["impls"].values() and i]
    f = r.choice(p["fns"])
    exprs = lambda *kinds: [s for s in seen(p) if s[0][0] in kinds]
    own = [("par", 0, False), ("par", 1, False)] + [("meth", s, p["ifs"][i]["name"], r.random() < 0.5) for s, b in enumerate(f["bounds"]) for i in b]

    def handed():
        """The arguments that are functions."""
        takes = {id(e[i]) for e in walk(p) if e[0] in ("call", "meth") for i in (4, 5)
                 for a in [p["fns"][e[1]]["pq"[i - 4]] if e[0] == "call" else p["ifs"][e[1]]["q"]] if a["type"][0] == "fn" and (e[0], i) != ("meth", 4)}
        return [s for s in seen(p) if id(s[0]) in takes]

    def put(one, new):
        """Puts `new` where the expression was."""
        e, around, closed, _ = one
        kinds = {e[0], new[0], around} | ({"clos"} if closed else set())
        e[:] = new
        return p, kinds

    def needs(at, more=()):
        at["needs"] = other_needs(r, at["needs"], more)

    def fails(at, more=()):
        at["fails"] = other_fails(r, at["fails"], more)

    ways = "needs needs fails type type type bound interface impl arm arm act act name name name return return return fail types types let only var given given given part method side side wider wider boxed twins"
    match r.choice(ways.split()):
        case "needs":
            needs(f, own)
            return p, {"`needs` of a function"}
        case "fails":
            fails(f, [("lk", 0), ("lk", 1)] + [("lm", *n[1:3]) for n in own if n[0] == "meth"])
            return p, {"`fails` of a function"}
        case "type":
            if all := [(a, "type") for f in p["fns"] + p["ifs"] for a in (f.get("p"), f["q"]) if a and a["type"][0] == "fn"] + [(f, "ret") for f in p["fns"] if f["ret"][0] == "fn"]:
                a, k = r.choice(all)
                if r.random() < 0.15 and k == "type" and not a["lent"]:
                    a["open"] = not a["open"]
                    a["type"] = (*a["type"][:6], ())
                elif not a.get("open") or k == "ret":
                    a[k] = other_type(r, a[k])
                else:
                    a[k] = (*a[k][:5], other_fails(r, a[k][5]), ())
                return p, {"the type of a parameter" if k == "type" else "the type of a result"}
        case "bound":
            if all := [b for f in p["fns"] for b in f["bounds"] if b]:
                b, i = r.choice(all), r.randrange(len(p["ifs"]))
                b.remove(i) if i in b else b.append(i)
                b.sort()
                return p, {"a bound"}
        case "interface":
            i = r.choice(p["ifs"])
            needs(i, [("par", 1, False)]) if r.random() < 0.6 else fails(i, [("lk", 1)])
            return p, {"an interface"}
        case "impl":
            if r.random() < 0.5 and len(p["ifs"]) > 1:
                p["ifs"][1]["name"] = 1 - p["ifs"][1]["name"]
                return p, {"an interface"}
            key = r.choice(list(p["impls"]))
            g, i = p["impls"].pop(key), r.randrange(len(p["ifs"]))
            p["impls"][("dyn", i, key[2])] = g
            p["fns"][g]["p"]["type"] = ("dyn", i)
            return p, {"an `impl`"}
        case "arm":
            if all := exprs("catch", "only"):
                one = r.choice(all)
                e = one[0]
                return put(one, [*e[:2], r.choice([n for n in (20, 21, 22, 5, 6) if n != e[2]]), *e[3:]])
        case "only":
            if all := exprs("catch", "only"):
                one = r.choice(all)
                e = one[0]
                return put(one, ["only", *e[1:5]] if e[0] == "catch" else ["catch", *e[1:5], ["num", 0]])
        case "act":
            return put(r.choice(exprs("num") or exprs("var")), ["act", r.choice(list(ATOMS))])
        case "name":
            if all := exprs("name"):
                return put(r.choice(all), ["name", r.choice(plain)])
        case "var":
            if all := exprs("var"):
                one = r.choice(all)
                return put(one, ["var", r.choice(one[3])])
        case "given":
            # An argument that is a function becomes another one, or any variable, such as one with a box.
            if all := handed():
                one = r.choice(all)
                return put(one, ["var", r.choice(one[3])] if r.random() < 0.6 else ["name", r.choice(plain)])
        case "boxed":
            if all := handed():
                return put(r.choice(all), ["box", ["name", r.choice(plain)]])
        case "side":
            if all := [s for s in exprs("name") if s[1] == "ite"]:
                return put(r.choice(all), ["name", r.choice(plain)])
        case "wider":
            # A given function that is handed on may do more than it did.
            mine = lambda f: {e[1] for e in walk({"fns": [f]}) if e[0] == "var"} & {"p", "q"}
            if all := [f[x] for f in p["fns"] for x in sorted(mine(f)) if f[x]["type"][0] == "fn" and not f[x]["open"] and not f[x]["lent"]]:
                a = r.choice(all)
                a["type"] = (*a["type"][:6], tuple(sorted({*a["type"][6], r.choice([("atom", 2), ("atom", 3)])})))
                return p, {"the type of a parameter", "var"}
        case "twins":
            if all := [s for s in seen(p) if s[0][0] in ("catch", "only") and s[0][1][0] == "call" and len(s[0][1][2]) == 2]:
                e = r.choice(all)[0]
                e[1][2], e[2] = [("tag", 5, INT), ("tag", 5, ("data", 0))], 5
                return p, {e[0], "type arguments"}
        case "part":
            if all := exprs("data", "tag", "dyn", "fst", "box", "pair"):
                one = r.choice(all)
                e = one[0]
                match e[0]:
                    case "data":
                        return put(one, ["data", 1 - e[1]])
                    case "tag":
                        return put(one, ["tag", r.choice([20, 21, 22]), e[2]])
                    case "dyn":
                        return put(one, ["dyn", r.randrange(len(p["ifs"])), e[2]])
                    case "fst":
                        return put(one, ["snd", e[1]])
                    case "box":
                        return put(one, e[1])
                    case "pair":
                        return put(one, ["pair", e[2], e[1], None])
        case "method":
            if all := exprs("meth"):
                one = r.choice(all)
                e = one[0]
                return put(one, ["meth", r.randrange(len(p["ifs"])), *e[2:]])
        case "return" | "fail" as k:
            # In a closure more often, where nothing is written about what it gives.
            bodies = [(e[6], e[0], True, vars + [e[1], e[3]]) for e, _, _, vars in exprs("clos")] * 3 + [(f["body"], "function", False, ["p", "q"]) for f in p["fns"]]
            gives = r.choice([["num", 7], ["name", r.choice(plain)], ["name", r.choice(plain)], ["data", 0]])
            leaves = ["ret", gives] if k == "return" else ["fail", ["tag", r.choice([20, 21, 22, 5, 6]), ["num", 7]]]
            one = r.choice(bodies)
            _, kinds = put(one, ["bind", f"w{r.randrange(10**6)}", None, ["ite", ["num", 1], leaves, ["num", 0]], copy.deepcopy(one[0])])
            return p, {leaves[0]} | (kinds & {"clos"})
        case "types":
            if all := [s for s in exprs("call", "meth") if s[0][2] and not (s[0][0] == "call" and s[0][3])]:
                e = r.choice(all)[0]
                e[2][r.randrange(len(e[2]))] = r.choice([INT, ("data", 0), ("data", 1), ("dyn", 0), ("tv", 0), ("tag", 20, INT), ("tag", 5, INT), ("tag", 5, ("data", 0)), ("tag", 6, INT)])
                return p, {e[0], "type arguments"}
        case "let":
            if all := [s for s in exprs("bind", "new") if s[0][2] and s[0][2][0] == "fn"]:
                e = r.choice(all)[0]
                e[2] = other_type(r, e[2])
                return p, {e[0]}
    return changed(p, r)


# ---- making a program smaller

def smaller(p):
    """The program with less in it, in each way that is one step: an expression that gives way to a part of it or to `0`,
    a function that does nothing, and a clause with one name less."""
    used = {e[1] for e in walk(p) if e[0] in ("call", "name")} | {*p["impls"].values()}
    idle = {"bounds": [], "p": param(), "q": param(), "ret": INT, "fails": (), "needs": (), "body": ["num", 0]}
    for i, f in enumerate(p["fns"]):
        if i not in used and f != idle:
            yield {**p, "fns": [*p["fns"][:i], idle, *p["fns"][i + 1:]]}
    count = sum(1 for _ in walk(p))
    for i in range(count):
        kinds = next(e for n, e in enumerate(walk(p)) if n == i)
        parts = [k for k, x in enumerate(kinds) if isinstance(x, list) and x and isinstance(x[0], str)]
        for k in parts[::-1] + [None] * (kinds[0] != "num"):
            q = copy.deepcopy(p)
            e = next(e for n, e in enumerate(walk(q)) if n == i)
            e[:] = ["num", 0] if k is None else e[k]
            yield q
    for i, f in enumerate(p["fns"] + p["ifs"]):
        for k in ("needs", "fails"):
            for n in f[k]:
                q = copy.deepcopy(p)
                g = (q["fns"] + q["ifs"])[i]
                g[k] = tuple(x for x in g[k] if x != n)
                yield q


def shrunk(p, same):
    """The least program that can be reached step by step and is still `same`."""
    while True:
        try:
            p = next(q for q in smaller(p) if same(q))
        except StopIteration:
            return p


# ---- judging

FOUND = re.compile(r"^\S+?:(\d+):(\d+): (E\d+) (.*)$", re.M)


def checked(p, folder):
    """What the checker says: each error with its text. The marks are put in as it asks for them."""
    marks = {}
    for _ in range(20):
        w = Wave(p, marks, HEAD)
        path = Path(tempfile.mkstemp(".wave", dir=folder)[1])
        path.write_text(w.text)
        r = subprocess.run([WAVE, "check", path], capture_output=True, text=True, timeout=20)
        path.unlink()
        out = r.stdout + r.stderr
        found = [(int(l), int(c), code, text) for l, c, code, text in FOUND.findall(out)]
        if not found and r.returncode:
            return w.text, [("E0000", out[:400])]
        before = dict(marks)
        for l, c, code, _ in found:
            i = w.places.get((l, c))
            if i is not None and code in MARKS:
                marks[i] = marks.get(i, set()) | MARKS[code]
        if marks == before:
            return w.text, [(code, text) for _, _, code, text in found]
    raise AssertionError("the marks never settle\n" + w.text)


class Server:
    """Lean, started once, running a script of `tools/` that rests on a proof. It answers a line for a line."""

    def __init__(self, lean, proof, script):
        BUILT.mkdir(parents=True, exist_ok=True)
        for source in (ROOT / "proofs" / proof, ROOT / "tools" / "tree.lean"):
            built = BUILT / f"{source.stem}.olean"
            if not built.exists() or built.stat().st_mtime < source.stat().st_mtime:
                subprocess.run([lean, "-M", "2000", "-o", built, source], check=True, stdout=subprocess.DEVNULL, timeout=600)
        self.lean = subprocess.Popen([lean, "-M", "2000", "--run", ROOT / "tools" / script], text=True, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, env={**os.environ, "LEAN_PATH": str(BUILT)})

    def ask(self, program):
        self.lean.stdin.write(f"{program}\n")
        self.lean.stdin.flush()
        line = self.lean.stdout.readline().strip()
        assert line and not line.startswith("error"), line or "Lean stopped"
        return line


class Judge(Server):
    def __init__(self, lean):
        super().__init__(lean, "Signs.lean", "judge.lean")

    def __call__(self, p):
        """Whether all rules accept it, which rule alone refuses it, and what a run of it does."""
        real, off, end = self.ask(Lean(p).text).split(" ", 2)
        return real == "1", [r for r, b in zip(RULES, off) if b == "1" and real == "0"], end


# ---- the differences that are known

# What only the checker refuses, by its code and text.
STRICTER = [
    ("E0110", r"expected `(box\[)?fnptr.*, found `(box\[)?fnptr", "an `fnptr` stands only where that very type is wanted, also when it does less"),
    ("E0107", r"each have a `m\d+` for this argument", "a struct has two interfaces with a method of one name, and the call does not say which"),
    ("E0105", r"is a `box.*, not a function", "a function in a `box` is not called there"),
    ("E0107", r"would be either", "one enum with two types meets itself in a union, and no pattern names it"),
    ("E0115", r"", "a value that nothing uses"),
    ("E0125", r"", "an interface that no `dyn` can have"),
    ("E0503", r"may be called here while another call of it waits", "the rule on frames, which the core leaves out"),
    ("E0101", r"there is no type", "a type parameter that the function does not have"),
    ("E0212", r"is only lent here", "a value that is only lent is given away, and the core has no holds"),
]


def without_lent(p):
    for f in p["fns"]:
        for k in ("needs", "fails"):
            f[k] = tuple(t for t in f[k] if t[0] not in ("lk", "par") or not f["pq"[t[1]]]["lent"])


def without_unsaid(p):
    for (_, _, i), g in p["impls"].items():
        p["fns"][g]["fails"] = tuple(t for t in p["fns"][g]["fails"] if t[0] != "lk" or t in p["ifs"][i]["fails"])


def with_unsaid(p):
    said = {i for (_, _, i), g in p["impls"].items() if ("lk", 1) in p["fns"][g]["fails"]}
    for at in [p["ifs"][i] for i in said] + [p["fns"][g] for (_, _, i), g in p["impls"].items() if i in said]:
        at["fails"] = tuple(sorted({*at["fails"], ("lk", 1)}))


def with_union(p):
    for e in walk(p):
        if e[0] in ("bind", "new") and not e[2] and e[3][0] == "ite":
            a, b = (type_of(p, x, {}) for x in e[3][2:])
            if a and b and a[0] == b[0] == "fn" and a[:5] == b[:5]:
                e[2] = fn_type(a[1], a[4], {*a[5], *b[5]}, {*a[6], *b[6]})


def without_plain(p):
    """No pattern of an enum without type parameters. What it stood on goes too, unless that has a pattern of another enum."""
    for e in walk(p):
        if e[0] == "catch" and e[2] >= 20 and all(x[2] >= 20 for x in walk({"fns": [{"body": e[1]}]}) if x[0] in ("catch", "only")):
            e[:] = ["bind", e[3], None, ["num", 0], ["ite", ["num", 1], e[4], e[5]]]


# What only the core refuses: once the program says it in the way of the core, all rules accept it.
LOOSER = [
    ("a clause names a variable that the function is lent, whose type says all it does", without_lent),
    ("an `impl` says `fails q` and its interface does not, so nobody gives it a `q` that fails", without_unsaid),
    ("an `impl` says `fails q` and its interface does not, so nobody gives it a `q` that fails", with_unsaid),
    ("the core compares what two functions of an `if` do as it is written, and `never | never` is not `never`", with_union),
]


# Only where that rule alone refuses.
PLAIN = ("a pattern of an enum without type parameters, beside an error that is a type parameter", without_plain)


def known(p, judge, refused, off, end, errors):
    """The rows that explain why the two differ, or none."""
    if not refused:
        rows = [next((why for c, at, why in STRICTER if c == code and re.search(at, text)), None) for code, text in errors]
        return set(rows) if None not in rows else set()
    if end in ("lies", "stuck"):
        return set()
    for why, change in LOOSER + [PLAIN] * (off == ["openTag"]):
        q = copy.deepcopy(p)
        change(q)
        if q != p and judge(q)[0]:
            return {why}
    return set()


# ---- the run

KINDS = "num var data act tag pair fst snd box bind new set ite name clos call app dyn meth fail ret catch only".split()


def table(head, counts, all=()):
    print(head)
    for k in sorted({*all, *counts}, key=lambda k: -counts[k]):
        print(f"  {counts[k]:6} {k}")


def main():
    args = sys.argv[1:]
    seconds, seed = float(args[0]) if args else 60, int(args[1]) if len(args) > 1 else random.randrange(10**8)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        sys.exit("Lean is not here, so nothing was compared. Put `lean` on the path, or its path into LEAN.")
    folder = tempfile.mkdtemp()
    judge, both = Judge(lean), collections.Counter()
    rules, kinds, places, differ, found = collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter(), []

    def judged(p):
        q = settle(copy.deepcopy(p))
        ok, off, end = judge(q)
        text, errors = checked(q, folder)
        rows = known(q, judge, not ok, off, end, errors) if ok != (not errors) else set()
        return ok, not errors, off, end, text, errors, rows

    def new(p, was):
        """Whether the two differ over `p` as they did, and no row says why."""
        try:
            got = judged(p)
        except (ValueError, IndexError, KeyError, TypeError, StopIteration):
            return False
        return alike(got) == was and not got[-1]

    alike = lambda got: (got[0], got[1], got[2], {c for c, _ in got[5]})
    end_at, count = time.time() + seconds, 0
    while time.time() < end_at:
        base, r = Program(seed + count).made, random.Random(seed + count)
        count += 1
        sound = False
        for i in range(5):
            p, what = (base, set()) if i == 0 else changed(base, r)
            got = ok, accepted, off, end, text, errors, rows = judged(p)
            sound = sound or i == 0 and ok and accepted
            both["accepted by both" if ok and accepted else "refused by both" if not ok and not accepted else "refused by the core only" if accepted else "refused by the checker only"] += 1
            if not ok and not accepted:
                rules.update(off)
                if sound:
                    kinds.update(what & {*KINDS})
                    places.update(what - {*KINDS, "function"})
            differ.update(rows)
            if ok != accepted and not rows:
                found.append((p, alike(got)))
    print(f"from seed {seed}: {count} programs and {sum(both.values()) - count} with one change")
    table("judged:", both)
    table("changes that made a right program wrong for both, by the kind of the expression changed and the one around it:", kinds, KINDS)
    table("the same, by the place that is no expression:", places)
    table("refused by both, and accepted with this rule alone switched off in the core, which is then a difference:", rules, RULES)
    table("differences that are known:", differ)
    for p, was in found[:5]:
        _, accepted, off, end, text, errors, _ = judged(shrunk(p, lambda q: new(q, was)))
        print(f"\nNOT KNOWN: {'the core' if accepted else 'the checker'} alone refuses this. " + (f"Rules that decide: {off or 'more than one'}. Its run {end}." if accepted else str(errors)))
        lines = re.findall(r"^\S.*?^\}\n", text[len(HEAD):], re.S | re.M)
        idle = re.compile(r"fn (f\d+)\(p: i64, q: i64\) -> i64 needs \{( alloc )?\} \{\n\d\n\}\n")
        print("".join(l for l in lines if not (m := idle.fullmatch(l)) or len(re.findall(rf"\b{m[1]}\b", text)) > 1))
    shutil.rmtree(folder)
    judge.lean.stdin.close()
    sys.exit(verdict.over(count, [], f"{len(found)} differences that no row explains") or bool(found))


if __name__ == "__main__":
    main()
