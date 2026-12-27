#!/usr/bin/env python3
"""Has the same small programs judged by the rules of `proofs/Roots.lean` and by the checker, and shows where the two differ.

Usage: roots.py [SECONDS] [SEED] [--check COMMAND]     (needs `cargo build` first)
       roots.py mistakes [SECONDS] [SEED] [PART OF A NAME]

A program owns texts, pairs of them and `struct`s of them, lends them, builds views out of them and changes them while views
are about. It is written twice: as an expression of the core, which `roots.lean` judges with a procedure that is proved to
agree with the rules, and as Wave. A list there is in the core `pair`s of its parts, an element of it `fst` or `snd`, and an
`ok` is `inl`. A field is a path of its variable.

What the rules refuse the checker has to refuse, with a code that speaks of roots. Where only the checker refuses, a row in
STRICTER has to say which rule of its own that is: the program, said in the core with that rule, is then refused too, and the
checker must not accept it in any form. Of what both accept, one in RUN is built with `--sanitize` and run, and so is
the first that only the checker accepts. `--check` names another command that checks a file, as `wave check` does.

`mistakes` is the test of this tool. Each row of MISTAKES is put into `src/flow.rs` of a copy below `target/`, and the copy
has to accept something that the rules refuse. The checker's own `traced` stops it on some of these first, so each is tried
with it and without.

It needs Lean 4.36.0, as `lean` or by its path in the variable LEAN. Without it nothing is tried, and it says so.
"""
import collections, os, random, shlex, shutil, subprocess, sys, tempfile, time
from pathlib import Path

import cache, core, verdict

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target" / "debug" / "wave"
RUN = 5
# What a checker says of roots. Any other code for a program that the rules refuse is a difference.
CODES = {"E0205", "E0303", "E0304", "E0306", "E0312"}
# The rules of the checker beyond Roots.lean, each as a way to say a program in the core that the rules then refuse.
STRICTER = {"what a call was lent stays lent while its later arguments are worked out": {"lending": True}}

# The two mends that `SPEC.md` names under Holes closed, taken out again, and one mistake for each kind of rule.
LISTS = "ExKind::Struct(parts) | ExKind::Variant(_, parts) | ExKind::Array(parts) if reference && (self.class(&e.ty) == Class::View || e.ty.absent_view().is_some()) =>"
CAUGHT = "let view = self.class(&e.ty) == Class::View;\n                let (roots, failed) = self.attempt(call, view);"
MISTAKES = {
    "a list of views and a caught view hold nothing (769e6ef9)": [
        (LISTS, LISTS.replace(" | ExKind::Array(parts)", "")),
        (CAUGHT, CAUGHT.replace("self.class(&e.ty) == Class::View", "false"))],
    "what is built does not hold by its type (03027c99)": [
        (LISTS, "ExKind::Array(parts) if reference && self.class(&e.ty) == Class::View =>"),
        (CAUGHT, CAUGHT.replace("class(&e.ty)", "class(&call.ty)"))],
    "choice: only the first arm's roots go on": [("roots.extend(found);\n            self.join(state, at);", "if roots.is_empty() { roots.extend(found) }\n            self.join(state, at);")],
    "let: what a name refers to is not held": [("self.hold(&roots, e.at);\n                self.names[*i]", "self.names[*i]")],
    "block end: a variable may be left by what refers into it": [("self.outlives(p, at);\n                    }\n                    out.extend", "}\n                    out.extend")],
    "parts: the arm does not hold what was matched": [("self.hold(&held, value.at);\n                    }\n                    self.scopes", "}\n                    self.scopes")],
    "call: what was lent is free while the later arguments are worked out": [("self.lending.push(Hold { place: p, mutable: false, at: e.at });", "let _ = p;")],
    "call: of a parameter that `from` names, any field may be given back": [("r.param == *name && covers(&r.fields, &p)", "r.param == *name")],
    "call: `from` is not held against the body": [("} else if !sig.from.iter().any(", "} else if false && !sig.from.iter().any(")],
}
TRACED = ("self.traced(e, &roots);", "")


# ---- the functions that every program has

HEAD = """const lasts: str = "a text that lasts"
type err = enum { bad }
type pair = enum { two(string, string) }
type rec = struct { a: string, b: string }

fn view_of(s: str) -> str from s fails err { s }
fn part(p: pair) -> str from p { match p { two(l, r) => l[0..] } }
fn same(s: mut string) -> mut string from s { mut s }
fn make(k: i64) -> pair needs { alloc } { two("left {k} of a pair, long enough for the heap", "right {k} of a pair, long enough") }
fn renew(p: mut pair, k: i64) needs { alloc } { p = make(k + 100) }
fn change(s: mut string) needs { alloc } {
    for i in 0..40 { append(mut s, "more {i}") }
}
fn see(a: str) needs { alloc } { _ = "{a}" }
fn look(p: pair) needs { alloc } {
    match p { two(l, r) => { see(l[0..])
        see(r[0..]) } }
}
fn make_rec(k: i64) -> rec needs { alloc } { rec(a: "field a of {k}, long enough for the heap", b: "field b of {k}, long enough too") }
fn redo(r: mut rec, k: i64) needs { alloc } { r = make_rec(k + 100) }
fn look_rec(r: rec) needs { alloc } {
    see(r.a[0..])
    see(r.b[0..])
}
fn apply(g: fn() needs { alloc }) needs { alloc } { g() }
fn apply_mut(g: mut fn() needs { alloc }) needs { alloc } { g() }
fn apply_with(g: mut fn() needs { alloc }, a: str) needs { alloc } {
    g()
    see(a)
}
"""
# The same functions for the core, with their modes, `from` and type of result. A parameter is a variable, counted from 0.
LIBRARY = {
    "view_of": ([0], [(0, (), 0)], "view", ["refs", [(0, (), 0)]]),
    "part": ([0], [(0, (), 0)], "view", ["parts", 0, (), 0, ["refs", [(1, (), 0)]]]),
    "same": ([1], [(0, (), 1)], "view", ["refs", [(0, (), 1)]]),
    "apply": ([0], [], "plain", ["read", 0, ()]),
    "apply_mut": ([1], [], "plain", ["write", 0, ()]),
    "apply_with": ([1, 0], [], "plain", ["seq", ["write", 0, ()], ["read", 1, ()]]),
}
# The fields of a `rec`, each with its path in the core.
FIELDS = {"a": 0, "b": 1}


def sexpr(x):
    return f"( {' '.join(map(sexpr, x))} )" if isinstance(x, (list, tuple)) else str(x)


# ---- a program

# Types: "str", "S" a text that is owned or bound to a part, "P" a pair, "C" a `rec`, "R" a `result` of a view, and
# ("A", of, n) a list. A field of a `rec` is a variable of type "S" whose name has a dot.
def declared(x, t):
    """What a variable of this type adds to those that can be named."""
    return [(x, t), *((f"{x}.{f}", "S") for f in FIELDS if t == "C")]

class Program:
    """A random program. Its trees are lists that begin with the kind."""

    def __init__(self, seed):
        self.r, self.count = random.Random(seed), 0
        self.fns, self.built = {}, {}
        for i in range(self.r.choice((0, 1, 1, 2))):
            self.function(f"f{i}")
        self.main = self.block([], self.r.randrange(3, 8), 3, None)

    def name(self):
        self.count += 1
        return f"v{self.count}"

    def pick(self, weighted):
        kinds = [k for k, w in weighted if w]
        return self.r.choices(kinds, [w for _, w in weighted if w])[0]

    def function(self, f):
        r = self.r
        params = [(self.name(), r.choice(("str", "S", "P", "C")), 0) for _ in range(r.randrange(1, 4))]
        params = [(n, t, int(t != "str" and r.random() < 0.5)) for n, t, _ in params]
        for n, t, _ in params:
            self.holding(n, t)
        # What is lent in front of an operand that may change it is where the order of the operands shows.
        if r.random() < 0.6:
            params.sort(key=lambda p: p[1] == "str")
        ret = "str" if r.random() < 0.8 else None
        vars = [v for n, t, _ in params for v in declared(n, t)]
        source = []
        if ret:
            for n, t, _ in r.sample(params, r.randrange(1, len(params) + 1)):
                source.append(f"{n}.{r.choice(tuple(FIELDS))}" if t == "C" and r.random() < 0.7 else n)
        body = self.block(vars, r.randrange(0, 3), 2, ret)
        self.fns[f] = (params, ret, source, body)

    def block(self, vars, length, depth, value):
        """Statements, and then a value of type `value` if there is one."""
        vars, stmts = list(vars), []
        for _ in range(length):
            stmts += self.statement(vars, depth)
        return [stmts, self.value(vars, value, depth, False) if value else None]

    def having(self, vars, *types):
        return [n for n, t in vars if t in types]

    def holding(self, x, t):
        """A view of `x` shows what is in it, and a field of it is in the whole."""
        for n, _ in declared(x, t):
            self.built[n] = {n, x}

    def behind(self, tree):
        """The texts and pairs that are named anywhere in what built a value."""
        if isinstance(tree, str):
            return self.built.get(tree, set())
        return set().union(*map(self.behind, tree)) if isinstance(tree, (list, tuple)) else set()

    def statement(self, vars, depth):
        """One statement, or a few. What they declare is added to `vars`."""
        r = self.r
        texts, pairs, recs = self.having(vars, "S"), self.having(vars, "P"), self.having(vars, "C")
        owned = texts + pairs + recs
        # What can be tried: change what a view may hold, and then look at the view.
        pries = [(n, t, x) for n, t in vars if t not in ("S", "P") for x in sorted(self.built.get(n, ())) if x in owned]
        kind = self.pick([("pry", 6 if pries else 0), ("own", 4 if len(owned) < 2 else 1), ("let", 8), ("write", 6 if owned else 0),
                          ("read", 5 if vars else 0), ("parts", 2 if pairs and depth else 0), ("copies", 1 if pairs and depth else 0), ("with", 1 if texts and depth else 0),
                          ("closure", 2 if vars else 0), ("do", 2 + 2 * len(self.fns)), ("if", 1 if depth else 0), ("block", 1 if depth else 0)])
        x = self.name()
        if kind == "pry":
            n, t, changed = r.choice(pries)
            return [["write", changed], ["read", n, t]]
        if kind == "own":
            t = r.choice(("S", "S", "P", "C"))
            vars += declared(x, t)
            self.holding(x, t)
            return [["own", x, t]]
        if kind == "let":
            t = self.kind(2)
            # A written type gives a bare `ok` below it its type.
            written = t != "str" and r.random() < 0.4
            v = self.value(vars, t, depth, written)
            vars.append((x, t))
            self.built[x] = self.behind(v)
            return [["let", x, t, v, written or t == "str"]]
        if kind == "write":
            return [["write", r.choice(owned)]]
        if kind == "read":
            n, t = r.choice(vars)
            return [["read", n, t]]
        if kind == "parts":
            l, q = self.name(), self.name()
            of = r.choice(pairs)
            self.built[l] = self.built[q] = {of}
            return [["parts", of, int(r.random() < 0.4), l, q, self.block([*vars, (l, "S"), (q, "S")], r.randrange(1, 4), depth - 1, None)]]
        if kind == "copies":
            return [["copies", r.choice(pairs), self.block(vars, r.randrange(1, 4), depth - 1, None)]]
        if kind == "with":
            self.built[x] = {x}
            return [["with", x, r.choice(texts), self.block([*vars, (x, "S")], r.randrange(1, 3), depth - 1, None)]]
        if kind == "closure":
            body = [self.inside(vars) for _ in range(r.randrange(1, 3))]
            beside = self.value(vars, "str", depth - 1, False) if r.random() < 0.3 else None
            return [["closure", body, beside]]
        if kind == "do":
            return [["do", self.called(vars, depth)]]
        if kind == "if":
            return [["if", r.choice((2, 3, 5)), self.block(vars, r.randrange(1, 3), depth - 1, None), self.block(vars, r.randrange(0, 2), depth - 1, None)]]
        return [["block", self.block(vars, r.randrange(1, 4), depth - 1, None)]]

    def inside(self, vars):
        """What a closure does: it reads or changes a variable from outside."""
        # A closure takes a variable, not a field.
        n, t = self.r.choice([v for v in vars if "." not in v[0]])
        return ["write", n, t] if t in ("S", "P", "C") and self.r.random() < 0.5 else ["read", n, t]

    def kind(self, depth):
        kind = self.pick([("str", 6), ("R", 3), ("A", 3 if depth else 0)])
        return ("A", self.kind(depth - 1), self.r.randrange(1, 3)) if kind == "A" else kind

    def called(self, vars, depth):
        """A call of one of the functions of this program, or of `view_of`."""
        r = self.r
        for f in r.sample(sorted(self.fns), len(self.fns)):
            params, ret, source, _ = self.fns[f]
            args = []
            for _, t, mode in params:
                places = self.having(vars, t)
                if t == "str":
                    value = self.value(vars, "str", depth - 1, False)
                    # An operand may change what an argument before it lent.
                    lent = [a[1] for a in args if a[0] == "place"]
                    if lent and r.random() < 0.5:
                        value = ["block", [["write", r.choice(lent)]], value]
                    args.append(["e", value])
                elif places:
                    args.append(["place", r.choice(places), mode])
            if len(args) == len(params):
                return ["call", f, args]
        return ["try", self.value(vars, "str", depth - 1, False)]

    def value(self, vars, t, depth, typed):
        """A value of type `t`. `typed` says that something beside it gives it its type, which a bare `ok` needs."""
        r = self.r
        deeper = depth > 0
        same = self.having(vars, t)
        elements = [(n, v) for n, v in vars if isinstance(v, tuple) and v[1] == t]
        common = [("var", 5 if same else 0), ("elem", 2 if elements else 0), ("if", 4 if deeper else 0), ("match", 1 if deeper else 0), ("block", 1 if deeper else 0)]
        if t == "str":
            texts, pairs = self.having(vars, "S"), self.having(vars, "P")
            made = [f for f in self.fns if self.fns[f][1] == "str"]
            kind = self.pick([*common, ("slice", 6 if texts else 0), ("part", 2 if pairs else 0), ("lit", 1), ("else", 2 if deeper else 0), ("call", 3 if made and deeper else 0)])
        elif t == "R":
            kind = self.pick([*common, ("try", 4), ("ok", 4 if typed else 0)])
        else:
            kind = self.pick([*common, ("list", 6)])
        d = depth - 1
        if kind == "var":
            return ["var", r.choice(same)]
        if kind == "elem":
            n, v = r.choice(elements)
            return ["elem", n, r.randrange(v[2])]
        if kind in ("if", "match"):
            return [kind, r.choice((2, 3, 5)), self.value(vars, t, d, typed), self.value(vars, t, d, True)]
        if kind == "block":
            return ["block", self.block(vars, r.randrange(1, 3), d, None)[0], self.inner(vars, t, d, typed)]
        if kind == "slice":
            return ["slice", r.choice(self.having(vars, "S"))]
        if kind == "part":
            return ["part", r.choice(self.having(vars, "P"))]
        if kind == "lit":
            return ["lit"]
        if kind == "else":
            return ["else", self.value(vars, "str", d, False), self.value(vars, "str", d, True)]
        if kind == "call":
            for f in r.sample(made, len(made)):
                call = self.called(vars, depth)
                if call[0] == "call" and self.fns[call[1]][1] == "str":
                    return call
            return ["lit"]
        if kind == "try":
            return ["try", self.value(vars, "str", d, False)]
        if kind == "ok":
            return ["ok", self.value(vars, "str", d, False)]
        return ["list", [self.value(vars, t[1], d, typed or i > 0) for i in range(t[2])]]

    def inner(self, vars, t, depth, typed):
        """The value of a block, which may refer to what the block declares."""
        vars = list(vars)
        stmts = [s for _ in range(self.r.randrange(0, 2)) for s in self.statement(vars, depth)]
        value = self.value(vars, t, depth, typed)
        return ["block", stmts, value] if stmts else value


# ---- as the core

def viewed(t):
    """The type of the core for a type of the program."""
    if t in ("str", "R"):
        return "view" if t == "str" else ["node", "view", "plain"]
    return ["node", viewed(t[1]), viewed(t[1]) if t[2] == 2 else "plain"]


class Core:
    """A program for `roots.lean`. `env` holds the number of each variable, and `n` of them are declared."""

    def __init__(self, p, lending=False):
        self.lending = lending
        self.ids = {f: i for i, f in enumerate([*LIBRARY, *p.fns])}
        fns = [list(row) for row in LIBRARY.values()]
        for params, ret, source, body in p.fns.values():
            env = {n: i for i, (n, _, _) in enumerate(params)}
            frm = [self.place(n, env) for n in source]
            fns.append([[m for _, _, m in params], frm, "view" if ret else "plain", self.block(body, env, len(params))])
        self.text = sexpr([fns, self.block(p.main, {}, 0)])

    def place(self, name, env, mode=0):
        """A variable, the path of fields in it and the mode."""
        x, _, f = name.partition(".")
        return (env[x], (FIELDS[f],) if f else (), mode)

    def call(self, f, args):
        return ["call", self.ids[f], args]

    def block(self, block, env, n):
        stmts, value = block
        return self.stmts(stmts, env, n, lambda env, n: self.value(value, env, n) if value else ["lit"])

    def operands(self, values, env, n, then):
        """Each in a variable of its own, in order, which holds it while the later ones are worked out."""
        if not values:
            return then([], n)
        return ["let", self.value(values[0], env, n), self.operands(values[1:], env, n + 1, lambda held, m: then([n, *held], m))]

    def stmts(self, stmts, env, n, last):
        if not stmts:
            return last(env, n)
        s, rest = stmts[0], stmts[1:]
        go = lambda env=env, n=n: self.stmts(rest, env, n, last)
        then = lambda e: ["seq", e, go()]
        match s[0]:
            case "let":
                return ["let", self.value(s[3], env, n), go({**env, s[1]: n}, n + 1)]
            case "own":
                return ["own", go({**env, s[1]: n}, n + 1)]
            case "write" | "read":
                return then([s[0], *self.place(s[1], env)[:2]])
            case "parts":
                _, x, m, l, r, body = s
                return then(["parts", env[x], (), m, self.block(body, {**env, l: n, r: n + 1}, n + 2)])
            case "copies":
                return then(["copies", env[s[1]], (), self.block(s[2], env, n + 2)])
            case "with":
                return then(["let", self.call("same", [self.place(s[2], env, 1)]), self.block(s[3], {**env, s[1]: n}, n + 1)])
            case "closure":
                _, body, beside = s
                used = {env[b[1]]: 0 for b in body}
                used |= {env[b[1]]: 1 for b in body if b[0] == "write"}
                caps = ["refs", [(x, (), m) for x, m in sorted(used.items())]]
                mut = int(any(used.values()))
                if beside is None:
                    return then(["let", caps, self.call("apply_mut" if mut else "apply", [(n, (), mut)])])
                return then(["let", caps, ["let", self.value(beside, env, n + 1), self.call("apply_with", [(n, (), 1), (n + 1, (), 0)])]])
            case "do":
                return then(self.value(s[1], env, n))
            case "if":
                return then(["choice", self.block(s[2], env, n), self.block(s[3], env, n)])
            case "block":
                return then(self.block(s[1], env, n))
        raise ValueError(s[0])

    def value(self, e, env, n):
        go = lambda e: self.value(e, env, n)
        match e[0]:
            case "lit":
                return ["refs", []]
            case "var":
                return ["var", env[e[1]]]
            case "slice":
                return ["refs", [self.place(e[1], env)]]
            case "elem":
                return [("fst", "snd")[e[2]], env[e[1]]]
            case "part":
                return self.call("part", [self.place(e[1], env)])
            case "ok":
                return self.operands([e[1]], env, n, lambda held, m: ["inl", held[0], "plain"])
            case "list":
                if len(e[1]) == 2:
                    return self.operands(e[1], env, n, lambda held, m: ["pair", *held])
                return self.operands(e[1], env, n, lambda held, m: ["let", ["lit"], ["pair", held[0], m]])
            case "if" | "match":
                return ["choice", go(e[2]), go(e[3])]
            case "block":
                return self.stmts(e[1], env, n, lambda env, n: self.value(e[2], env, n))
            case "try":
                return ["let", self.value(["viewed", e[1]], env, n), ["inl", n, "plain"]]
            case "viewed":
                return self.operands([e[1]], env, n, lambda held, m: self.call("view_of", [(held[0], (), 0)]))
            case "else":
                return ["choice", go(["viewed", e[1]]), go(e[2])]
            case "call":
                values = [a[1] for a in e[2] if a[0] == "e"]

                def call(held, m):
                    held = iter(held)
                    return self.call(e[1], [(next(held), (), 0) if a[0] == "e" else self.place(a[1], env, a[2]) for a in e[2]])

                said = self.operands(values, env, n, call)
                if not self.lending:
                    return said
                lent = []
                for a in e[2]:
                    if a[0] == "place":
                        lent.append(self.place(a[1], env))
                    elif lent:
                        said = ["seq", ["let", ["refs", list(lent)], self.value(a[1], env, n + 1)], said]
                return said
        raise ValueError(e[0])


# ---- as Wave

class Wave:
    def __init__(self, p):
        self.types, self.failures, self.silent = {}, 0, {f for f, (_, ret, _, _) in p.fns.items() if not ret}
        fns = []
        for f, (params, ret, source, body) in p.fns.items():
            said = ", ".join(f"{n}: {'mut ' if m else ''}{ {'str': 'str', 'S': 'string', 'P': 'pair', 'C': 'rec'}[t]}" for n, t, m in params)
            gives = (f" -> str" + (f" from {', '.join(source)}" if source else "")) if ret else ""
            self.types |= {v: k for n, t, _ in params for v, k in declared(n, t)}
            fns.append(f"fn {f}({said}, k: i64){gives} needs {{ alloc }} {{\n{self.block(body)}}}\n")
        self.text = HEAD + "".join(fns) + f"pub fn main(args: vec[string]) needs {{ alloc }} {{\n    let k = len(args)\n{self.block(p.main)}}}\n"

    def block(self, block):
        stmts, value = block
        lines = [self.statement(s) for s in stmts] + ([self.value(value)] if value else [])
        # Else it would go with the line before it.
        lines = [f"({line})" if line.startswith("catch ") else line for line in lines]
        return "".join(f"    {line}\n" for line in lines)

    def type(self, t):
        return {"str": "str", "R": "result[str, err]"}[t] if isinstance(t, str) else f"array[{self.type(t[1])}, {t[2]}]"

    def braces(self, block):
        return "{\n" + self.block(block) + "}"

    def use(self, x, t):
        """Reads all that `x` shows."""
        if t in ("str", "S"):
            return f"see({x})" if t == "str" else f"see({x}[0..])"
        if t == "P":
            return f"look({x})"
        if t == "C":
            return f"look_rec({x})"
        if t == "R":
            return f"match {x} {{ ok(seen) => {{ see(seen) }}, err(_) => {{}} }}"
        return "\n    ".join(self.use(f"{x}[{i}]", t[1]) for i in range(t[2]))

    def write(self, x):
        return {"P": f"renew(mut {x}, k)", "C": f"redo(mut {x}, k)", "S": f"change(mut {x})"}[self.types[x]]

    def statement(self, s):
        match s[0]:
            case "let":
                _, x, t, v, written = s
                self.types[x] = t
                return f"let {x}{': ' + self.type(t) if written else ''} = {self.value(v)}"
            case "own":
                self.types |= dict(declared(s[1], s[2]))
                made = {"P": "make(k)", "C": "make_rec(k)", "S": f'"text {s[1]} of k = {{k}}, long enough for the heap"'}[s[2]]
                return f"var {s[1]} = {made}"
            case "write":
                return self.write(s[1])
            case "read":
                return self.use(s[1], s[2])
            case "parts":
                _, x, m, l, r, body = s
                self.types |= {l: "S", r: "S"}
                return f"match {'mut ' if m else ''}{x} {{ two({l}, {r}) => {self.braces(body)} }}"
            case "copies":
                return f"match {s[1]} {{ two(_, _) => {self.braces(s[2])} }}"
            case "with":
                self.types[s[1]] = "S"
                return f"with mut {s[1]} = same(mut {s[2]}) {self.braces(s[3])}"
            case "closure":
                _, body, beside = s
                muts = sorted({b[1] for b in body if b[0] == "write"})
                made = f"fn{'[' + ', '.join('mut ' + m for m in muts) + ']' if muts else ''}() {{ " + "\n    ".join(self.write(b[1]) if b[0] == "write" else self.use(b[1], b[2]) for b in body) + " }"
                if beside is not None:
                    return f"apply_with({made}, {self.value(beside)})"
                return f"{'apply_mut' if muts else 'apply'}({made})"
            case "do":
                return self.value(s[1]) if s[1][0] == "call" and s[1][1] in self.silent else f"_ = {self.value(s[1])}"
            case "if":
                return f"if k % {s[1]} == 0 {self.braces(s[2])} else {self.braces(s[3])}"
            case "block":
                return f"if true {self.braces(s[1])}"
        raise ValueError(s[0])

    def value(self, e):
        go = self.value
        match e[0]:
            case "lit":
                return "lasts"
            case "var":
                return e[1]
            case "slice":
                return f"{e[1]}[0..]"
            case "elem":
                return f"{e[1]}[{e[2]}]"
            case "part":
                return f"part({e[1]})"
            case "ok":
                return f"ok({go(e[1])})"
            case "list":
                return f"[{', '.join(map(go, e[1]))}]"
            case "if":
                return f"if k % {e[1]} == 0 {{ {go(e[2])} }} else {{ {go(e[3])} }}"
            case "match":
                return f"match k % {e[1]} {{ 0 => {go(e[2])}, _ => {go(e[3])} }}"
            case "block":
                return "{\n" + self.block([e[1], e[2]]) + "}"
            case "try":
                return f"catch view_of({go(e[1])})"
            case "else":
                self.failures += 1
                return f"view_of({go(e[1])}) catch why{self.failures} {{ {go(e[2])} }}"
            case "call":
                args = [go(a[1]) if a[0] == "e" else f"mut {a[1]}" if a[2] else a[1] for a in e[2]]
                return f"{e[1]}({', '.join([*args, 'k'])})"
        raise ValueError(e[0])


# ---- judging

class Judge(core.Server):
    def __init__(self, lean):
        super().__init__(lean, "Roots.lean", "roots.lean")

    def __call__(self, p, **rules):
        """Which function the rules refuse first, or nothing."""
        answer = self.ask(Core(p, **rules).text)
        return "" if answer == "1" else answer[2:]


def checked(text, folder, check):
    """Each error with its code. An internal error of the checker is one of its own."""
    path = folder / "p.wave"
    path.write_text(text)
    code, out, err = verdict.told([*check, str(path)])
    found = [(c, t) for _, _, c, t in core.FOUND.findall(out + err)]
    if "nothing holds what the view" in out + err:
        return [("traced", "")]
    return found if found or code == 0 else [("E0000", (out + err)[:600])]


def run(folder, wave):
    """What goes wrong when the program that was checked last is built with the sanitizers and run."""
    out = folder / "p"
    code, said, err = verdict.told([wave, "build", "--sanitize", str(folder / "p.wave"), "-o", str(out)], limit=300)
    if code:
        return f"it does not build: {(said + err)[:600]}"
    for args in range(4):
        code, said, err = verdict.told([str(out), *"x" * args], limit=60)
        if code:
            return f"with {args} arguments it ends with {code}: {err[:600]}"


def compare(judge, seconds, seed, check):
    """Judges random programs for so long, and returns what was counted and the differences."""
    folder = Path(tempfile.mkdtemp())
    # A compiler that only checks leaves the building to the one here.
    wave = check[0] if check[1:] == ["check"] else str(WAVE)
    n = collections.defaultdict(collections.Counter)
    found, end, count = [], time.time() + seconds, 0
    while time.time() < end:
        p = Program(seed + count)
        count += 1
        refused, text = judge(p), Wave(p).text
        errors = checked(text, folder, check)
        accepted = not errors
        n["judged"]["accepted by both" if accepted and not refused else "refused by both" if refused and errors else "refused by the checker only" if errors else "refused by the rules only"] += 1
        wrong = None
        if any(c == "traced" for c, _ in errors):
            n["stopped"]["traced"] += 1
        if refused and accepted:
            # A few runs show that it is real, and more would only be slow.
            ran = (run(folder, wave) or "A run of it shows nothing.") if n["run"]["only the checker accepts"] < 3 else "Not run."
            n["run"]["only the checker accepts"] += 1
            wrong = f"the checker accepts what the rules refuse in {refused}. {ran}"
        elif refused:
            n["codes"].update({c for c, _ in errors})
            if not {c for c, _ in errors} <= CODES | {"traced"}:
                wrong = f"refused for something else than roots: {errors[:3]}"
        elif errors:
            rows = [why for why, rule in STRICTER.items() if judge(p, **rule)]
            if not rows or not {c for c, _ in errors} <= CODES:
                wrong = f"only the checker refuses it, and no row says why: {errors[:3]}"
            else:
                n["stricter"].update(rows)
        elif any(judge(p, **rule) for rule in STRICTER.values()):
            n["run"]["only the checker accepts"] += 1
            wrong = "the checker accepts what one of its own rules refuses."
        elif (seed + count) % RUN == 0:
            n["run"]["both accept"] += 1
            wrong = run(folder, wave)
        if wrong:
            found.append((seed + count - 1, wrong, text))
    shutil.rmtree(folder)
    return count, n, found


def planted(judge, seconds, seed, only):
    """Builds the checker with each mistake and compares. A mistake that shows no difference fails the tool."""
    copy = ROOT / "target" / "mistakes"
    shutil.rmtree(copy / "src", ignore_errors=True)
    for part in ("src", "vendor", "tests"):
        shutil.copytree(ROOT / part, copy / part, dirs_exist_ok=True)
    for part in ("Cargo.toml", "Cargo.lock"):
        shutil.copy(ROOT / part, copy / part)
    source = (ROOT / "src" / "flow.rs").read_text()
    missed, lines = [], []
    chosen = {name: edits for name, edits in MISTAKES.items() if only in name}
    for name, edits in chosen.items():
        for traced in ("with", "without"):
            text = source
            for old, new in edits + [TRACED] * (traced == "without"):
                assert text.count(old) == 1, f"{name}: `{old}` is not once in src/flow.rs"
                text = text.replace(old, new)
            (copy / "src" / "flow.rs").write_text(text)
            subprocess.run(["cargo", "build", "--quiet", "--manifest-path", str(copy / "Cargo.toml"), "--target-dir", str(copy / "target")],
                           check=True, capture_output=True, timeout=1800)
            count, n, found = compare(judge, seconds, seed, [str(copy / "target" / "debug" / "wave"), "check"])
            faults = [w for _, w, _ in found if "with " in w and "ends with" in w]
            lines.append(f"{name}, {traced} `traced`: {count} programs, {n['run']['only the checker accepts']} accepted against the rules, "
                         f"{n['stopped']['traced']} stopped by `traced`" + (f"; run: {' '.join(faults[0].split())[:150]}" if faults else ""))
            print(lines[-1], flush=True)
        # Without `traced` a mistake has to show as a program that is accepted and should not be.
        if not n["run"]["only the checker accepts"]:
            missed.append(name)
    return len(chosen), [f"not found: {m}" for m in missed], f"{len(chosen) - len(missed)} of {len(chosen)} planted mistakes are found"


def main():
    args, check = sys.argv[1:], [str(WAVE), "check"]
    if "--check" in args:
        at = args.index("--check")
        args, check = args[:at], shlex.split(args[at + 1])
    mistakes = args[:1] == ["mistakes"]
    args = args[mistakes:]
    seconds, seed = float(args[0]) if args else 60, int(args[1]) if len(args) > 1 else random.randrange(10**8)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        sys.exit("Lean is not here, so nothing was compared. Put `lean` on the path, or its path into LEAN.")
    judge = Judge(lean)
    if mistakes:
        sys.exit(verdict.over(*planted(judge, seconds, seed, "".join(args[2:]))))
    count, n, found = compare(judge, seconds, seed, check)
    print(f"from seed {seed}: {count} programs, of which {n['run']['both accept']} of those that both accept were run with the sanitizers")
    core.table("judged:", n["judged"])
    core.table("the codes with which the checker refuses what the rules refuse:", n["codes"])
    core.table("refused by the checker only, by the rule of its own:", n["stricter"])
    for s, wrong, text in found[:5]:
        print(f"\nDIFFERENCE, seed {s}: {wrong}\n{text[len(HEAD):]}")
    judge.lean.stdin.close()
    sys.exit(verdict.over(count, [], f"{len(found)} differences that no row explains") or bool(found))


if __name__ == "__main__":
    main()
