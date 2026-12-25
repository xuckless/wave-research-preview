"""The core of `proofs/Tasks.lean`, for `core.py --tasks`: how a program of it is made, changed, and written for Lean and as Wave.

A program is kept as in `core.py`, with other expressions:

    num n | name f | var x | act a | clos b | call f a b | app f | ite a b | fail n | ret e | catch e n a b
    bind x type e b | new x type e b | set x e | defer only_on_failure c b | nurs name within b | spawn name c

An effect is a number as in `core.py`, and an error is 0 for `timed_out` or 1 to 3 for `err20` to `err22`. Every clause and
type says `alloc` in Wave, and the core has no such effect. A function of a type takes two numbers, which the core leaves out.
"""
import copy, random, re

NAME = "tasks"
# In the order of `Tasked.off` in judge.lean.
RULES = "tasks fails named timeout holds block cleanup deferred sets waits hands outside returns".split()
KINDS = "num name var act clos call app ite fail ret catch bind new set defer nurs spawn".split()
BLUNT = ("E0107", "E0108", "E0110", "E0119", "E0701", "E0502", "E0503", "E0705")
INT, ATOMS, ERRORS = ("int",), {0: "suspend", 2: "io.term", 3: "io.clock"}, {0: "timed_out", 1: "err20", 2: "err21", 3: "err22"}
SUSPEND, CLOCK, TIMED_OUT = ("one", 0), ("one", 3), ("one", 0)


def covers(m, n):
    return m == n or m[:2] == n[:2] and m[0] == "par" and m[2]


def fn_type(ret, fails, needs):
    return ("fn", ret, tuple(sorted(fails)), tuple(sorted(needs)))


def param(type=INT, open=False):
    return {"type": type, "open": open}


def parts(e):
    return [x for x in e if isinstance(x, list)]


def walk(e):
    yield e
    for x in parts(e):
        yield from walk(x)


def changes(e):
    """The variables that `e` sets, without its own."""
    own = {e[1]} if e[0] == "new" else set()
    return ({e[1]} if e[0] == "set" else set()).union(*map(changes, parts(e))) - own


# ---- the same program, for Lean and as Wave


class Lean:
    """What judge.lean reads. Variables and nurseries are counted from the one opened last."""

    def __init__(self, p):
        self.count = 0
        self.text = self.tree(*map(self.fn, p["fns"]))

    def tree(self, *words):
        return f"( {' '.join(map(str, words))} )"

    def items(self, ns):
        return self.tree(*(self.tree(n[0], *map(int, n[1:])) for n in ns))

    def type(self, t):
        return t[0] if len(t) == 1 else self.tree("fn", self.type(t[1]), self.items(t[2]), self.items(t[3]))

    def fn(self, f):
        a, b = (self.tree(self.type(f[k]["type"]), int(f[k]["open"])) for k in "pq")
        return self.tree(a, b, self.type(f["ret"]), self.items(f["fails"]), self.items(f["needs"]), self.expr(f["body"], [("let", "p"), ("let", "q")], []))

    def named(self, e, g):
        """The arguments `e`, each a value or a variable, and what has to be named before."""
        first, args = [], []
        for a in e:
            if a[0] in ("num", "name", "clos") or a[0] == "var" and ("cell", a[1]) not in g:
                args.append(a)
            else:
                self.count += 1
                first.append((f"t{self.count}", a))
                args.append(["var", f"t{self.count}"])
        return first, args

    def expr(self, e, g, ns):
        k = e[0]
        go = lambda e, *new: self.expr(e, [*new, *g], ns)
        at = lambda x: f"( var {[v[1] for v in g].index(x)} )"
        takes = {"set": 2, "call": 2, "app": 1, "ret": 1}.get(k)
        if takes:
            first, args = self.named(e[takes:], g)
            if first:
                e = [*e[:takes], *args]
                for x, a in reversed(first):
                    e = ["bind", x, None, a, e]
                return go(e)
        match k:
            case "num":
                return "( num )"
            case "name" | "act" | "fail":
                return self.tree(k, e[1])
            case "var":
                return self.tree("get", at(e[1])) if ("cell", e[1]) in g else at(e[1])
            case "clos":
                return self.tree(k, "int", go(e[1]))
            case "bind" | "new":
                return self.tree(k, self.type(e[2]) if e[2] else "none", go(e[3]), go(e[4], ("cell" if k == "new" else "let", e[1])))
            case "set":
                return self.tree(k, at(e[1]), go(e[2]))
            case "ite" | "app" | "ret":
                return self.tree(k, *map(go, e[1:]))
            case "call":
                return self.tree(k, e[1], *map(go, e[2:]))
            case "catch":
                return self.tree(k, go(e[1]), e[2], go(e[3]), go(e[4]))
            case "defer":
                return self.tree(k, int(e[1]), go(e[2]), go(e[3]))
            case "nurs":
                made = self.tree(k, int(e[2]), self.expr(e[3], [("let", "")] * e[2] + g, [e[1], *ns]))
                return self.tree("bind", "none", "( act 3 )", made) if e[2] else made
            case "spawn":
                # From a closure or a `defer` the nurseries outside are counted too, so the number is too high there.
                return self.tree(k, ns.index(e[1]), go(e[2]))
        raise ValueError(k)


class Wave:
    """The program as Wave. `marks` holds which calls and nurseries have a `try` and an `await`, by their number."""

    def __init__(self, p, marks, head):
        self.p, self.marks, self.calls, self.names, self.task = p, marks, 0, 0, False
        self.text, self.places = "", {}
        for piece in re.split("(\x01\\d+\x02)", head + "".join(self.fn(f, i) for i, f in enumerate(p["fns"]))):
            if piece[:1] == "\x01":
                self.places[self.text.count("\n") + 1, len(self.text) - self.text.rfind("\n")] = int(piece[1:-1])
            else:
                self.text += piece

    def type(self, t, open=False):
        if t == INT:
            return "i64"
        return f"fn(i64, i64) -> {self.type(t[1])} {self.fails(t[2])}{'' if open else self.needs(t[3])}".strip()

    def pointer(self, t):
        return "fnptr" + self.type(t)[2:] if t != INT else "i64"

    def item(self, n, names):
        return names[n[1]] if n[0] == "one" else "pq"[n[1]]

    def fails(self, fs):
        return f"fails {' | '.join(self.item(n, ERRORS) for n in fs)} " if fs else ""

    def needs(self, ns):
        return f"needs {{ {', '.join(['alloc', *('await ' * (n[0] == 'par' and n[2]) + self.item(n, ATOMS) for n in ns)])} }}"

    def fn(self, f, i):
        p, q = (self.type(f[k]["type"], f[k]["open"]) for k in "pq")
        return f"fn f{i}(p: {p}, q: {q}) -> {self.pointer(f['ret'])} {self.fails(f['fails'])}{self.needs(f['needs'])} {{\n{self.block(f['body'])}\n}}\n"

    def called(self, text):
        i, self.calls = self.calls, self.calls + 1
        return "".join(f"{m} " for m in ("try", "await", "box") if m in self.marks.get(i, ())) + f"\x01{i}\x02" + text

    def name(self, letter):
        self.names += 1
        return f"{letter}{self.names}"

    def body(self, e, task, empty):
        """The block of a closure or of a task. A `return` in a task gives nothing."""
        around, self.task = self.task, task
        text = self.block(e, empty)
        self.task = around
        return text

    def block(self, e, empty=False):
        """The lines of a block that gives `e`, or that gives nothing."""
        rest = lambda e: self.block(e, empty)
        match e[0]:
            case "bind" if e[1] == "_" and e[3][0] == "set":
                return f"{e[3][1]} = {self.expr(e[3][2])}\n{rest(e[4])}"
            case "bind" if e[3][0] == "spawn":
                return f"{self.spawn(e[3])}\n{rest(e[4])}"
            case "bind" | "new":
                return f"{'let' if e[0] == 'bind' else 'var'} {'v0' if e[1] == '_' else e[1]}{': ' + self.pointer(e[2]) if e[2] else ''} = {self.expr(e[3])}\n{rest(e[4])}"
            case "defer":
                return f"{'errdefer' if e[1] else 'defer'} {{\n{self.block(e[2], True)}\n}}\n{rest(e[3])}"
            case "fail":
                return "fail " + ("timed_out" if e[1] == 0 else f"{ERRORS[e[1]]}.mk(1)")
            case "ret":
                return f"let {self.name('r')}: i64 = {self.expr(e[1])}\nreturn" if self.task else f"return {self.expr(e[1])}"
            case "set":
                return f"{e[1]} = {self.expr(e[2])}" + "\n0" * (not empty)
            case "spawn":
                return self.spawn(e) + "\n0" * (not empty)
        return f"_ = {self.expr(e)}" if empty else self.expr(e)

    def spawn(self, e):
        takes = sorted(changes(e[2]))
        return f"spawn({e[1]}, fn{'[' + ', '.join('mut ' + x for x in takes) + ']' if takes else ''}() {{\n{self.body(e[2], True, True)}\n}})"

    def expr(self, e):
        match e[0]:
            case "num":
                return "0"
            case "var":
                return e[1]
            case "act":
                return self.called(f"act{e[1]}()")
            case "name":
                return f"f{e[1]}"
            case "clos":
                return f"fn({self.name('a')}: i64, {self.name('b')}: i64) {{\n{self.body(e[1], False, False)}\n}}"
            case "ite":
                return f"if 1 != 0 {{\n{self.block(e[1])}\n}} else {{\n{self.block(e[2])}\n}}"
            case "call":
                return self.called(f"f{e[1]}({self.expr(e[2])}, {self.expr(e[3])})")
            case "app":
                return self.called(f"{self.expr(e[1])}(0, 0)")
            case "nurs":
                return self.called(f"nursery {e[1]}{' within ms(1)' * e[2]} {{\n{self.block(e[3])}\n}}")
            case "catch":
                tag = "timed_out" if e[2] == 0 else f"{ERRORS[e[2]]}.mk(_)"
                x = self.name("e")
                return f"{self.expr(e[1])} catch {x} {{\nmatch {x} {{\n{tag} => {{\n{self.block(e[3])}\n}},\n_ => {{\n{self.block(e[4])}\n}},\n}}\n}}"
        return f"{{\n{self.block(e)}\n}}"


# ---- making programs


class Place:
    """Where code stands: its variables with what calling each does, how it fails and, for a `var`, how many nurseries were
    open around it, what it may do and fail with, what a
    `return` gives, and the nurseries it may spawn into with what their tasks may fail with."""

    def __init__(self, vars, may, fails, ret, nurs=(), depth=0):
        self.vars, self.may, self.fails, self.ret, self.nurs, self.depth = vars, frozenset(may), frozenset(fails), ret, nurs, depth

    def but(self, **new):
        return Place(**{**vars(self), **new})

    def with_(self, name, does=None, fails=(), open=0):
        return self.but(vars=[*self.vars, (name, does, fails, open)])

    def allows(self, ns):
        return all(any(covers(m, n) for m in self.may) for n in ns)


class Program:
    """A random program that is right, as far as this can tell."""

    def __init__(self, seed):
        self.r, self.count, self.fns = random.Random(seed), 0, {}
        self.leaves = range(100, 106)
        errors = [("one", n) for n in (1, 2, 3)]
        self.some = lambda l, p=0.4: tuple(sorted(x for x in l if self.r.random() < p))
        for i in self.leaves:
            needs, fails = self.some([("one", a) for a in ATOMS]), self.some(errors, 0.3)
            if i % 2 and self.r.random() < 0.8:
                # Often two of one type, since an `fnptr` stands only where that very type is wanted.
                needs, fails = self.fns[i - 1]["needs"], self.fns[i - 1]["fails"]
            body = ["ite", ["fail", self.r.choice(fails)[1]], ["num"]] if fails else ["num"]
            for n in needs:
                body = ["bind", self.name(), None, ["act", n[1]], body]
            self.fns[i] = {"p": param(), "q": param(), "ret": INT, "fails": fails, "needs": needs, "body": body}
        for i in reversed(range(self.r.randrange(1, 4))):
            p, needs, fails = param(), {SUSPEND, *self.some([("one", a) for a in ATOMS], 0.6)}, set(self.some([TIMED_OUT, *errors]))
            roll, more = self.r.random(), self.some(errors, 0.3)
            if roll < 0.5:
                p = param(fn_type(INT, more, ()), open=True)
                needs |= {("par", 0, self.r.random() < 0.5)}
            elif roll < 0.8:
                p = param(fn_type(INT, more, self.some([("one", a) for a in ATOMS])))
            if p["type"] != INT:
                fails |= set(more) | ({("par", 0, True)} if self.r.random() < 0.4 else set())
            ret = self.pointer(self.r.choice(self.leaves)) if self.r.random() < 0.2 else INT
            self.function(i, p, ret, needs, fails, 2)
        self.function(-1, param(), INT, {("one", a) for a in ATOMS}, set(self.some([TIMED_OUT, *errors])), 3)
        order = {g: i for i, g in enumerate(sorted(self.fns))}
        self.made = {"fns": [self.fns[g] for g in sorted(self.fns)], "ifs": [], "impls": {}}
        for f in self.made["fns"]:
            for e in walk(f["body"]):
                if e[0] in ("call", "name"):
                    e[1] = order[e[1]]

    def name(self, letter="v"):
        self.count += 1
        return f"{letter}{self.count}"

    def pointer(self, i):
        return fn_type(INT, self.fns[i]["fails"], self.fns[i]["needs"])

    def function(self, i, p, ret, needs, fails, size):
        vars = []
        if p["type"] != INT:
            does = {n for n in needs if n[0] == "par"} if p["open"] else set(p["type"][3])
            vars = [("p", does, set(p["type"][2]) | {n for n in fails if n[0] == "par"}, 0)]
        body = self.body(Place(vars, needs, fails, ret), ret, size)
        self.fns[i] = {"p": p, "q": param(), "ret": ret, "fails": tuple(sorted(fails)), "needs": tuple(sorted(needs)), "body": body}

    def body(self, at, type, size):
        """Some things in a row, and then a value of this type."""
        r = self.r
        if size <= 0:
            return self.value(at, type)
        x, roll, go = self.name(), r.random(), lambda at, less=1: self.body(at, type, size - less)
        errors = [n[1] for n in at.fails if n[0] == "one" and n[1]]
        if roll < 0.4 and SUSPEND in at.may and at.depth < 3:
            return ["bind", x, None, self.nursery(at, size), go(at.with_(x))]
        if roll < 0.6 and at.nurs:
            return ["bind", "_", None, self.spawn(at, size), go(at)]
        if roll < 0.7:
            inner = at.but(fails=(), ret=None, nurs=(), depth=at.depth + 1)
            return ["defer", r.random() < 0.4, self.body(inner, INT, r.randrange(2)), go(at)]
        if roll < 0.78 and errors:
            return ["bind", x, None, ["ite", ["fail", r.choice(errors)], ["num"]], go(at.with_(x))]
        if roll < 0.86 and at.ret:
            return ["bind", x, None, ["ite", ["ret", self.value(at, at.ret)], ["num"]], go(at.with_(x))]
        if roll < 0.92:
            i = r.choice(self.leaves)
            t = self.pointer(i)
            same = [["name", j] for j in self.leaves if self.pointer(j) == t]
            change = ["set", x, r.choice(same)]
            if SUSPEND in at.may and r.random() < 0.6:
                n = self.name("n")
                change = ["nurs", n, False, ["bind", "_", None, ["spawn", n, ["bind", "_", None, change, ["num"]]], ["num"]]]
            return ["new", x, t, ["name", i], ["bind", "_" if change[0] == "set" else self.name(), None, change, go(at.with_(x, set(t[3]), set(t[2]), len(at.nurs)))]]
        return ["bind", x, None, self.does(at), go(at.with_(x))]

    def nursery(self, at, size):
        """A nursery, with a `catch` around it if it is time for one."""
        r, n = self.r, self.name("n")
        caught = r.random() < 0.4
        fails = {("one", e) for e in ERRORS} | at.fails if caught else at.fails
        first = r.choice([1, 2, 3])
        within = CLOCK in at.may and TIMED_OUT in fails and r.random() < 0.4
        inner = at.but(fails=fails, nurs=((n, fails), *at.nurs), depth=at.depth + 1)
        body = self.body(inner, INT, size)
        if not caught:
            return ["nurs", n, within, body]
        fail = ["ite", ["fail", first], ["num"]]
        fail = ["bind", self.name(), None, fail, body] if r.random() < 0.5 else ["bind", "_", None, ["spawn", n, fail], body]
        return ["catch", ["nurs", n, within, fail], 0 if within and r.random() < 0.5 else first, self.value(at, INT), self.value(at, INT)]

    def spawn(self, at, size):
        i = self.r.randrange(len(at.nurs))
        n, fails = at.nurs[i]
        # A task may refer to what is declared outside its nursery.
        vars = [v for v in at.vars if v[3] < len(at.nurs) - i]
        return ["spawn", n, self.body(at.but(vars=vars, fails=fails, ret=INT, nurs=(), depth=at.depth + 1), INT, self.r.randrange(size + 1))]

    def value(self, at, t):
        if t == INT:
            return self.does(at) if self.r.random() < 0.6 else ["num"]
        return ["name", self.r.choice([i for i in self.leaves if self.pointer(i) == t])]

    def does(self, at):
        """A number that something is done for."""
        r = self.r
        for _ in range(8):
            roll = r.random()
            if roll < 0.35:
                if acts := sorted(n[1] for n in at.may if n[0] == "one"):
                    return ["act", r.choice(acts)]
            elif roll < 0.65:
                if known := [v for v in at.vars if v[1] is not None and at.allows(v[1]) and set(v[2]) <= at.fails]:
                    return ["app", ["var", r.choice(known)[0]]]
            elif call := self.call(at):
                return call
        return ["num"]

    def call(self, at):
        r = self.r
        i = r.choice(list(self.fns))
        f = self.fns[i]
        if f["ret"] != INT:
            return None
        does, fails, arg = {n for n in f["needs"] if n[0] == "one"}, {n for n in f["fails"] if n[0] == "one"}, ["num"]
        if (t := f["p"]["type"]) != INT:
            clause = next((n for n in f["needs"] if n[0] == "par"), None)
            may = {n for n in at.may if clause[2] or n != SUSPEND and not (n[0] == "par" and n[2])} if f["p"]["open"] else {n for n in t[3] if not clause or n in at.may}
            failing = set(t[2]) | (at.fails if ("par", 0, True) in f["fails"] else set())
            known = [["var", v[0]] for v in at.vars if v[1] is not None and set(v[2]) <= failing and all(any(covers(m, n) for m in may) for n in v[1])]
            known += [["name", j] for j in self.leaves if set(self.fns[j]["needs"]) <= may and set(self.fns[j]["fails"]) <= failing]
            if known and r.random() < 0.4:
                arg = r.choice(known)
            else:
                arg = ["clos", self.body(at.but(may=may, fails=failing, ret=INT, nurs=(), depth=at.depth + 1), INT, r.randrange(2))]
        return ["call", i, arg, ["num"]] if at.allows(does) and fails <= at.fails else None


# ---- changing one thing


IN = {"spawn": "a task", "clos": "a closure", "defer": "a `defer`", "nurs": "a nursery"}


def seen(p):
    """Every expression, the nurseries that are open around it, also outside a closure, and what it is in."""
    def inside(e, ns, around):
        yield e, ns, around
        for x in parts(e):
            place = around if e[0] == "defer" and x is e[3] else IN.get(e[0], around)
            yield from inside(x, [*ns, e[1]] if e[0] == "nurs" else ns, place)
    for f in p["fns"]:
        yield from inside(f["body"], [], "a function")


def other(r, ns, all):
    """The clause with one left out, put in, or changed about whether it may wait."""
    ns = list(ns)
    turned = [n for n in ns if n[0] == "par"]
    roll = r.random()
    if ns and roll < 0.6:
        ns.remove(r.choice(ns))
    elif turned and roll < 0.8:
        ns = [(*n[:2], not n[2]) if n[0] == "par" else n for n in ns]
    else:
        ns.append(r.choice(all))
    return tuple(sorted(set(ns)))


def changed(p, r):
    """The program with one thing in it changed, and what that was."""
    p = copy.deepcopy(p)
    needs, fails = [("one", a) for a in ATOMS], [("one", e) for e in ERRORS]
    plain = [i for i, f in enumerate(p["fns"]) if i and f["p"]["type"] == f["ret"] == INT]
    all = list(seen(p))
    of = lambda *kinds: [s for s in all if s[0][0] in kinds]

    def first(one, new):
        """Puts `new` before the expression, or instead of it when it is a value."""
        e = one[0]
        e[:] = new if e[0] == "num" else ["bind", "_" if new[0] == "spawn" else f"w{r.randrange(10**6)}", None, new, list(e)]
        return p, {new[-1][0] if new[0] == "ite" else new[0], one[2]}

    # Not where a function is wanted, nor between a `catch` and its nursery.
    names = {id(x) for e, _, _ in all for x in (e[1:2] if e[0] in ("app", "ret") else e[2:4] if e[0] == "call" else e[2:3] if e[0] == "set" else e[3:4] if e[0] == "new" else e[1:2] if e[0] == "catch" else [])}
    spots = [s for s in all if id(s[0]) not in names and s[0][0] not in ("set", "spawn", "name", "var")]
    match r.choice("needs needs needs fails fails fails type type act act act fail fail fail ret ret within spawn spawn spawn into into name name tag kind given given given".split()):
        case "needs" | "fails" as k:
            f = r.choice([f for i, f in enumerate(p["fns"]) if i not in plain] if r.random() < 0.8 else p["fns"])
            f[k] = other(r, f[k], needs if k == "needs" else fails)
            if k == "fails":
                f[k] = tuple(n for n in f[k] if n[0] == "one" or n[2])
            return p, {f"`{k}` of a function"}
        case "type":
            if any := [(f["p"], "type") for f in p["fns"] if f["p"]["type"] != INT] + [(f, "ret") for f in p["fns"] if f["ret"] != INT] + [(e, 2) for e, _, _ in of("new")]:
                on, k = r.choice(any)
                t = on[k]
                if k == "type" and on["open"]:
                    on[k] = fn_type(INT, other(r, t[2], fails), ())
                else:
                    on[k] = fn_type(INT, *((other(r, t[2], fails), t[3]) if r.random() < 0.4 else (t[2], other(r, t[3], needs))))
                return p, {"the type of a parameter" if k == "type" else "the type of a result" if k == "ret" else "new"}
        case "given":
            # Whether a given function may wait, or what a function of a closed type does.
            if any := [f for f in p["fns"] if f["p"]["type"] != INT]:
                f = r.choice(any)
                t = f["p"]["type"]
                if f["p"]["open"]:
                    f["needs"] = tuple((*n[:2], not n[2]) if n[0] == "par" else n for n in f["needs"])
                else:
                    f["p"]["type"] = fn_type(INT, t[2], r.sample(t[3], len(t[3]) - 1) if t[3] else [r.choice(needs)])
                return p, {"the type of a parameter"}
        case "act":
            return first(r.choice(spots), ["act", r.choice(list(ATOMS))])
        case "fail":
            return first(r.choice(spots), ["ite", ["num"], ["fail", r.choice([1, 2, 3])]])
        case "ret":
            return first(r.choice(spots), ["ite", ["num"], ["ret", r.choice([["num"], ["name", r.choice(plain)]])]])
        case "within":
            if any := of("nurs"):
                e = r.choice(any)[0]
                e[2] = not e[2]
                return p, {"nurs"}
        case "spawn":
            # Also from a closure or a `defer` into a nursery outside.
            if any := [s for s in spots if s[1]]:
                one = r.choice(any)
                return first(one, ["spawn", r.choice(one[1]), r.choice([["num"], ["act", r.choice(list(ATOMS))], ["ite", ["num"], ["fail", r.choice([1, 2, 3])]]])])
        case "into":
            if any := [s for s in of("spawn") if len(s[1]) > 1]:
                e, ns, _ = r.choice(any)
                e[1] = r.choice([n for n in ns if n != e[1]])
                return p, {"spawn"}
        case "name":
            if any := of("name"):
                r.choice(any)[0][1] = r.choice(plain)
                return p, {"name"}
        case "tag":
            if any := of("catch"):
                r.choice(any)[0][2] = r.choice(list(ERRORS))
                return p, {"catch"}
        case "kind":
            if any := of("defer"):
                e = r.choice(any)[0]
                e[1] = not e[1]
                return p, {"defer"}
    return changed(p, r)


def settle(p):
    return p


# ---- the differences that are known

# What only the checker refuses, by its code and text.
STRICTER = [
    ("E0110", r"expected `fnptr.*, found `fnptr", "an `fnptr` stands only where that very type is wanted, also when it does less"),
    ("E0110", r"cannot match a", "a pattern for an error that cannot come"),
    ("E0109", r"is a variant of `timed_out` and not of", "a pattern for an error that cannot come"),
    ("E0112", r"the arms above already cover this", "a pattern for an error that cannot come"),
    ("E0120", r"cannot fail|handles the failure of one call", "a `catch` where nothing can fail"),
    ("E0704", r"may be gone while this task still runs", "a task refers to a variable that ends before its nursery"),
    ("E0312", r"is held, so it cannot be", "a variable is used while a task may still set it"),
    ("E0503", r"this function needs .*, which `f\d+` does not allow", "a function is given to a parameter that no clause names, so nothing calls it"),
]


def known(p, judge, refused, off, end, errors):
    """The rows that explain why the two differ, or none."""
    if refused:
        return set()
    rows = [next((why for c, at, why in STRICTER if c == code and re.search(at, text)), None) for code, text in errors]
    return set(rows) if None not in rows else set()
