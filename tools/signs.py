"""Random programs for `holes.py` whose signatures may lie: about effects, failures and pauses, while function values take
every way through a program.

A program watches itself, with `dbg`, which needs no effect. Each function says when it is entered and left, each thing done
says what it was, just before it is done. A function that names a parameter in its `needs` first calls it with -1, and what
came in answers with its number. So the run alone shows what happened while a function was active, and through which of its
parameters. `broken` compares that with what the signature says, and knows nothing of how the checker works.

The generator keeps to the rules, so a program without a lie must be accepted. With a lie it breaks them in one place: a
signature leaves something out, or a value does more than the place it goes to allows."""
import random, re

# What a statement does, and what it takes.
DEEDS = [
    ({"io.term"}, 'term.print("t")'),
    ({"io.clock"}, "_ = clock.now()"),
    ({"alloc"}, '_ = len("a{x}")'),
    ({"alloc"}, "_ = box x"),
    ({"suspend"}, "{ let {n} = signal.new()\nnotify({n})\nawait wait({n}) }"),
    ({"suspend", "io.clock"}, "await clock.sleep(ms(1))"),
    ({"suspend", "io.fs.read"}, '_ = catch await fs.size("nowhere")'),
    ({"suspend", "io.clock", "alloc"}, "await nursery {n} within ms(1) { spawn({n}, fn() { await clock.sleep(sec(1)) }) } catch _ { }"),
    ({"par", "alloc"}, "{ let channel(tx{n}, rx{n}) = channel.new[i64](1)\n_ = offer(tx{n}, x) }"),
]
ATOMS = ["io.term", "io.clock", "alloc", "suspend", "io.fs.read", "par"]
# How each error is made. Both have a variant `both`, so that one is never written without its enum.
ERRORS = {"e1": ["no1", "e1.no1", "e1.both"], "e2": ["no2", "e2.no2", "e2.both"]}
ALL, NONE = frozenset(ATOMS), frozenset()
IO = frozenset(a for a in ATOMS if a.startswith("io."))

HEAD = """import clock
import fs
import term
type e1 = enum { no1, both }
type e2 = enum { no2, both }
type held[t] = struct { f: t, n: i64 }
fn same[t](x: move t) -> t needs {} { move x }
fn called[t](f: fn() -> t) -> t needs { f } { f() }
fn hush(x: i64) needs {} { _ = x }
fn risky(x: i64) fails e1 needs {} { if x == 1 { fail no1 } }
fn or_fail[t](x: i64, v: move t) -> t fails e1 needs {} { if x == 1 { fail no1 }
    v }
fn either[t](c: bool, a: t, b: t) -> t needs { alloc } { if c { copy a } else { copy b } }
fn thrown[e](f: fn() fails e) -> option[e] needs { f } { f() catch error { return some(move error) }
    none }
fn changed[t](v: move t, f: fn(t) -> t) -> t needs { f } { f(v) }
iter fn repeated[t](f: fn() -> t) -> t needs { f } { yield f()
    yield f() }
fn placed[t](x: mut t, v: move t) needs {} { x = move v }
fn at_once(c: mut fn()) needs { c } { c() }
fn seen_i64(v: i64) needs {} { dbg("#i64")
    dbg(v) }
fn seen_u8(v: u8) needs {} { dbg("#u8")
    dbg(v) }
fn seen_string(v: string) needs {} { dbg("#string")
    dbg(v) }
fn seen_bool(v: bool) needs {} { dbg("#bool")
    dbg(v) }
fn seen_pair(v: pair) needs {} { dbg("#pair")
    dbg(v) }
type pair = struct { a: i64, b: string } derives show
type bad[t] = enum { bad(t), fine }
fn wrong[t](v: move t) -> bad[t] needs {} { bad(move v) }
fn two_fail[p, q, t](x: i64, f: fn() fails p, g: fn() fails q, v: move t) -> t fails p | q needs { f, g } {
    if x > 0 { try f() } else { try g() }
    v
}
"""

# Values of some types, and what tells each from all others when it is shown.
VALUES = {
    "i64": ("(x + 1000)", r"1\d\d\d"),
    "u8": ("u8(x + 10)", r"\d\d"),
    "string": ('"s{x}"', r"s\d+"),
    "bool": ("(x > 0)", "true|false"),
    "pair": ('pair(a: x, b: "p{x}")', r'pair\(a: \d+, b: "p\d+"\)'),
}
# How a value of a type that is left open gets out of what makes it. `{a}` is of the type `{o}` and may be of another one than `{b}`,
# which is of type `{t}`, and then the program must be refused.
OUTS = {
    "a return": "called(fn() { if x > 0 { return {a} }\n{b} })",
    "the end": "called(fn() { if x > 0 { return {b} }\n{a} })",
    "two returns": "called(fn() { if x > 0 { return {b} } else { return {a} } })",
    "a return inside the end": "called(fn() { if x > 0 { return {a} } else { {b} } })",
    "an arm": "called(fn() { match x { 0 => {b}, _ => return {a} } })",
    "the last arm": "called(fn() { match x { 0 => return {b}, _ => {a} } })",
    "a loop": "called(fn() { for {n} in 0..3 { if {n} == x { return {a} } }\n{b} })",
    "a while": "called(fn() { while x > 0 { return {a} }\n{b} })",
    "a while that ends": "called(fn() { var {n} = 0\nwhile true { {n} += 1\nif {n} > x { return {a} }\nif {n} > 1 { return {b} } } })",
    "a closure inside": "called(fn() { called(fn() { if x > 0 { return {a} }\n{b} }) })",
    "a return beside a closure": "called(fn() { if x > 0 { return {a} }\ncalled(fn() { {b} }) })",
    "a catch that leaves": "called(fn() { risky(x) catch _ { return {a} }\n{b} })",
    "a catch": "or_fail(x, {b}) catch _ { {a} }",
    "a catch in a closure": "called(fn() { or_fail(x, {b}) catch _ { {a} } })",
    "a with": "called(fn() { with {n} = held(f: x, n: 1) { if {n}.f > 0 { return {a} } }\n{b} })",
    "a loop that is left": "called(fn() { for {n} in 0..3 { if {n} == x { break }\nif {n} == 1 { return {a} } }\n{b} })",
    "an else": "called(fn() { with {n} = lookup(map.new[i64, i64](), x) { _ = {n} } else { return {a} }\n{b} })",
    "an arm in a loop": "called(fn() { var {n} = vec.new[i64]()\npush(mut {n}, x)\nwhile len({n}) > 0 { match pop(mut {n}) { 0 => { continue }, _ => { return {a} } } }\n{b} })",
    "a value of an if": "if x > 0 { {b} } else { {a} }",
    "a value of a match": "match x { 0 => {b}, 1 => {a}, _ => {b} }",
    "an option": "unwrap_or(called(fn() { if x > 0 { return some({a}) }\nnone }), {b})",
    "a result": "match called(fn() { if x > 1 { return catch or_fail(x, {b}) }\nlet {n}r = catch or_fail(x, {a})\n{n}r }) { ok({n}) => move {n}, err(_) => {b} }",
    "a result of a failure": "match called(fn() { if x > 0 { return catch or_fail(x, x) }\nlet {n}r = catch or_fail(x, x)\n{n}r }) { ok(_) => {b}, err(_) => {a} }",
    "one of two": "either(x > 0, {b}, {a})",
    "a failure": "unwrap_or(thrown[{t}](fn() { if x > 0 { fail {a} }\nfail {b} }), {b})",
    "what is changed": "changed({a}, fn({n}: {t}) { copy {n} })",
    "what changes it": "changed({b}, fn(_{n}: {t}) { {a} })",
    "a field": "{ var {n} = held(f: {b}, n: 1)\n{n}.f = {a}\ncopy {n}.f }",
    "two tasks": "await nursery {n} { spawn({n}, fn() { if x < 9 { fail wrong({b}) } })\nspawn({n}, fn() { if x > 9 { fail wrong({a}) } })\n{b} } catch {n}e { match move {n}e { bad({n}v) => copy {n}v, fine => {b} } }",
    "two givers": "two_fail[bad[{t}], bad[{o}], {t}](x, fn() { if x < 9 { fail wrong({b}) } }, fn() { if x > 9 { fail wrong({a}) } }, {b}) catch {n}e { match move {n}e { bad({n}v) => copy {n}v, fine => {b} } }",
    "a list": "{ let {n} = [{b}, {a}]\ncopy {n}[1] }",
}

# Those of the ways below that also give a function that is only passed down.
DIRECT = ["if", "else", "match"]
# How a value of a type `{t}` that can be stored gets from here to there. `{w}` is another one of the same type. The last
# column says whether the way takes `alloc`.
WAYS = {
    "field": ("{ let {n} = held(f: {v}, n: 1)\n{n}.f }", False),
    "field put": ("{ var {n} = held(f: {w}, n: 1)\n{n}.f = {v}\n{n}.f }", False),
    "taken apart": ("{ let held({n}, {n}k) = held(f: {v}, n: 1)\n_ = {n}k\n{n} }", False),
    "option": ("{ let {n} = some({v})\nmatch {n} { some({n}g) => {n}g, none => {w} } }", False),
    "result": ("{ let {n}: result[{t}, i64] = ok({v})\nmatch {n} { ok({n}g) => {n}g, err(_) => {w} } }", False),
    "array": ("{ let {n} = [{w}, {v}]\n{n}[1] }", False),
    "array put": ("{ var {n} = [{w}, {w}]\n{n}[1] = {v}\n{n}[1] }", False),
    "array open": ("{ var {n} = [{w}]\nfor mut {n}g in {n} { {n}g = {v} }\n{n}[0] }", False),
    "vec": ("{ var {n} = vec.new[{t}]()\npush(mut {n}, {v})\n{n}[0] }", True),
    "map": ("{ var {n} = map.new[i64, {t}]()\ninsert(mut {n}, 1, {v})\nwith {n}g = lookup({n}, 1) { {n}g } else { {w} } }", True),
    "entry": ("{ var {n} = map.new[i64, {t}]()\nwith {n}g = entry(mut {n}, 1, {v}) { {n}g } }", True),
    "if": ("if x % 2 == 0 { {v} } else { {w} }", False),
    "else": ("if x % 2 == 0 { {w} } else { {v} }", False),
    "match": ("match x { 1 => {w}, _ => {v} }", False),
    "let": ("{ let {n}: {t} = {v}\n{n} }", False),
    "let bare": ("{ let {n} = {v}\n{n} }", False),
    "put": ("{ var {n}: {t} = {w}\n{n} = {v}\n{n} }", False),
    "put bare": ("{ var {n} = {w}\n{n} = {v}\n{n} }", False),
    "replace": ("{ var {n}: {t} = {v}\nreplace(mut {n}, {w}) }", False),
    "replaced": ("{ var {n}: {t} = {w}\n_ = replace(mut {n}, {v})\n{n} }", False),
    "same": ("same({v})", False),
    "called": ("called(fn() { {v} })", False),
    "called early": ("called(fn() { if x < 9 { return {v} }\n{w} })", False),
    "copy": ("copy {v}", False),
    "lent": ("with {n} = held(f: {v}, n: 1) { {n}.f }", False),
}


# A constant with a function in it: its type, its value, and how the function is got out of it.
CONSTANTS = [
    ("{t}", "{v}", "{c}"),
    ("{t}", "same({v})", "{c}"),
    ("{t}", "called(fn() {{ {v} }})", "{c}"),
    ("held[{t}]", "held(f: {v}, n: 1)", "{c}.f"),
    ("array[{t}, 2]", "[{w}, {v}]", "{c}[1]"),
    ("option[{t}]", "some({v})", "(match {c} {{ some(g_) => g_, none => {w} }})"),
]

# How a parameter `{p}` comes to hold `{v}`. `{k}` is a free name, `{t}` what stands behind it, and `{put}` a function that is
# lent it and stores `{v}`.
CHANGES = [
    "{p} = {v}",
    "_ = replace(mut {p}, {v})",
    "placed(mut {p}, {v})",
    "var {k}{t} = {v}\nswap_places(mut {p}, mut {k})",
    "match mut {p} {{ {k} => {{ {k} = {v} }} }}",
    "at_once(fn[mut {p}]() {{ {p} = {v} }})",
    "if x > -1 {{ {p} = {v} }}",
    "for {k} in 0..1 {{ _ = {k}\n{p} = {v} }}",
    "{put}(mut {p})",
]

# Where a program may lie. Each lies in one kind of place, so that all are tried equally often.
LIES = {
    "a deed": 1, "a way": 6, "a pointer": 2, "a let": 2, "a list": 2, "a constant": 2, "what is given back": 3, "a place that is lent": 2,
    "a place that allows less": 2, "an effect left out": 4, "a failure left out": 1, "a parameter left out": 2, "an await left out": 2,
    "a failure passed on left out": 2, "a method left out": 2, "a method that does more": 3, "a failure in a defer": 2, "a closure in a let": 3, "a box": 2, "a task": 2, "a mark left out": 1, "a name that two errors have": 2, "a generic error of two types": 1, "a frame that nobody makes room for": 2,
    "a named parameter that is changed": 8, "a value of another type": 8, "a clause that does more": 1, "a constant that does more": 1, "a show that does more": 6, "what a type allows": 3,
    "what may not pause": 3, "what is not named": 3, "what may not fail": 3, "what the giver may not do": 3,
}
# These are mistakes wherever they stand, so no run is needed to know that the program should have been refused.
ALWAYS = {"a mark left out", "a name that two errors have", "a generic error of two types", "a frame that nobody makes room for", "a value of another type"}


def spelled(effects):
    """The effects as they are written, always the same way, since a type that is stored must be the same type."""
    written = sorted(effects - IO) + (["io"] if IO <= effects else sorted(effects & IO))
    return f"needs {{ {', '.join(written)} }}" if written else "needs {}"


def failing(errors):
    return f"fails {' | '.join(sorted(errors))} " if errors else ""


def pauses(needs):
    return any(n == "suspend" or n.startswith("await ") for n in needs)


class Type:
    """A function that takes a number, and `inner` too if there is one. An open one does what its giver may do."""

    def __init__(self, needs=NONE, fails=NONE, pointer=False, mode="", inner=None, open=False):
        self.needs, self.fails, self.pointer, self.mode, self.inner, self.open = needs, fails, pointer, mode, inner, open

    def __str__(self):
        takes = "i64" + (f", {self.inner}" if self.inner else "")
        tail = "" if self.open else f" {failing(self.fails)}{spelled(self.needs)}"
        return f"{'fnptr' if self.pointer else (self.mode + ' ' if self.mode else '') + 'fn'}({takes}){tail}"


class Var:
    """A function that has a name here. `needs` holds effects, and names such as `f` and `await f` for what is open."""

    def __init__(self, name, type, needs, fails):
        self.name, self.type, self.needs, self.fails = name, type, frozenset(needs), frozenset(fails)


class Fn:
    """What callers may rely on. `given` names each open parameter, with whether it may pause and whether it may fail."""

    def __init__(self, name, params, needs, fails, given, kind="fn", gives=None):
        self.name, self.params, self.needs, self.fails, self.given = name, params, needs, fails, given
        self.kind, self.gives, self.object = kind, gives, None

    def plain(self):
        """Whether it takes a number and nothing else, so that its name is a value."""
        return self.kind == "fn" and not self.params and not self.gives and self.object is None


class Place:
    """Where code stands: what it may do, what it did, and which functions have a name."""

    def __init__(self, may, may_fail, vars, named=False, opens=False):
        self.may, self.may_fail, self.vars, self.named = may, may_fail, list(vars), named
        self.opens = opens
        self.used, self.failed, self.before = set(), set(), []
        # What a closure of this statement changes already.
        self.lent = []


class Program:
    def __init__(self, seed):
        self.r, self.count, self.ids = random.Random(seed), 0, 0
        self.plan = self.r.choices(list(LIES), LIES.values())[0] if self.r.random() < 0.8 else None
        self.lied = None
        # What each function with a signature may do, by its number: effects, errors, and parameters that it names.
        self.signs, self.fns, self.objects, self.consts, self.numbers = {}, [], [], [], []
        # Most of the signatures that pause say `alloc` as well, so that frames are no reason to refuse them.
        self.paired = self.r.random() < 0.8 and self.plan != "a frame that nobody makes room for"
        text = [self.counter(), *(self.leaf() for _ in range(self.r.randrange(4, 7)))]
        text += [self.constant() for _ in range(self.r.randrange(3))]
        text += [self.show(), self.interface()]
        for _ in range(self.r.randrange(3, 7)):
            text.append(self.r.choices([self.function, self.maker, self.opener, self.changer, self.keeper], [8, 2, 2, 1, 2])[0]())
        text.append(self.function(main=True))
        self.text = HEAD + "".join(text)

    def plain(self):
        return [f for f in self.fns if f.plain()]

    # ---- choices

    def name(self, stem="v"):
        self.count += 1
        return f"{stem}{self.count}"

    def number(self):
        self.ids += 1
        return self.ids

    def lie(self, what):
        """Whether to lie here. The first place that fits is often one that nobody comes by, so not always there."""
        if self.plan == what and not self.lied and self.r.random() < 0.5:
            self.lied = what
            return True
        return False

    def whole(self, needs):
        """With `alloc` where something may pause, so that a frame may always come from the heap."""
        return frozenset(needs) | ({"alloc"} if self.paired and pauses(needs) else set())

    def effects(self, within=ALL):
        within = [a for a in ATOMS if a in within]
        some = {a for a in within if self.r.random() < self.r.choice([0.1, 0.5])}
        if "io.fs.read" in some:
            some |= {"suspend"} & set(within)
        if "par" in some:
            some |= {"alloc"} & set(within)
        some = self.whole(some)
        return some if some <= set(within) else some - {"suspend"}

    def errors(self, within=frozenset(ERRORS)):
        often = 0.8 if self.plan == "a name that two errors have" else 0.25
        return frozenset(e for e in sorted(within) if e in ERRORS and self.r.random() < often)

    # ---- what a run writes down

    def entered(self, id, plain=True):
        """The first lines of a function: it answers when it is asked who it is, and says when it is entered and left."""
        return f'if x < 0 {{ dbg("?{id}")\nreturn }}\n' * plain + f'dbg("+{id}")\ndefer dbg("-{id}")\n'

    def deed(self, place):
        """Something is done that shows, if there is a thing that may be done here."""
        extra = {self.r.choice(ATOMS)} if (lied := self.lie("a deed")) else set()
        may = [(n, t) for n, t in DEEDS if n <= place.may | extra and (not lied or not n <= place.may)]
        errors = sorted(place.may_fail & set(ERRORS))
        if errors and self.r.random() < 0.25:
            e = self.r.choice(errors)
            place.failed.add(e)
            return f'if x > {self.r.randrange(3)} {{ dbg("^{e}")\nfail {self.r.choice(ERRORS[e])} }}'
        if not may:
            return "_ = x"
        needs, _ = self.r.choice(may)
        place.used |= needs & place.may
        return self.done(needs)

    def done(self, needs, error=None):
        """These things and no others, or this failure."""
        if error:
            return f'if x > 0 {{ dbg("^{error}")\nfail {self.r.choice(ERRORS[error])} }}'
        text = next((t for n, t in DEEDS if n == needs), "")
        if needs == {"alloc"} and self.r.random() < 0.3:
            text = '_ = len("{shown(n: x)}")'
        return "".join(f'dbg("!{n}")\n' for n in sorted(needs)) + text.replace("{n}", self.name())

    # ---- function values

    def pointer(self, type, place, depth=0, direct=False):
        """A named function of exactly this type, brought here on some way."""
        fits = [f for f in self.plain() if f.needs == type.needs and f.fails == type.fails]
        known = [v.name for v in place.vars if v.type.pointer and v.needs == type.needs and v.fails == type.fails]
        known += [c for c, t in self.consts if (t.needs, t.fails) == (type.needs, type.fails)]
        assert fits or known
        plain = lambda: self.r.choice([f.name for f in fits] + known)
        if depth > 2 or self.r.random() < 0.35:
            return plain()
        if makers := [f for f in self.fns if f.gives and (f.gives.needs, f.gives.fails) == (type.needs, type.fails)]:
            if self.r.random() < 0.3:
                return self.r.choice(makers).name + "(x)"
        way = self.r.choice([w for w, (_, heap) in WAYS.items() if (not heap or "alloc" in place.may) and (not direct or w in DIRECT)])
        text, heap = WAYS[way]
        place.used |= {"alloc"} if heap else set()
        value = self.rash(type, "a way") or self.pointer(type, place, depth + 1, direct)
        while "{w}" in text:
            text = text.replace("{w}", plain(), 1)
        return text.replace("{n}", self.name()).replace("{t}", str(type)).replace("{v}", value)

    def rash(self, type, where):
        """A named function that does more than `type` says, when it is time to lie."""
        more = [f.name for f in self.plain() if not (f.needs <= type.needs and f.fails <= type.fails)]
        return self.r.choice(more) if more and self.lie(where) else None

    def value(self, type, place, needs, fails, depth, boxes=False, place_of="what a type allows"):
        """A function that does no more than `needs` and `fails`: its text, and what it does do."""
        if type.pointer:
            return self.rash(type, "a pointer") or self.pointer(type, place), type.needs, type.fails, False
        if boxes and not (type.open or type.mode or type.inner) and "alloc" in place.may and (name := self.rash(type, "a box")):
            place.used.add("alloc")
            return f"box ({name})", type.needs, type.fails, False
        if not (type.open or type.mode or type.inner) and pauses(type.needs) and "alloc" not in type.needs:
            waits = [f.name for f in self.plain() if f.needs <= type.needs and f.fails <= type.fails and pauses(f.needs)]
            if waits and self.lie("a frame that nobody makes room for"):
                g = self.name("g")
                place.before.append(f"let {g} = {self.r.choice(waits)}")
                return g, type.needs, type.fails, False
        # More than is allowed: something is done, or it fails.
        does, error = NONE, None
        if place_of == "what is not named" and type.open and (needs or fails):
            place_of = "what may not fail"
        if self.lie(place_of):
            more = [n for n, _ in DEEDS if not n <= needs and (place_of != "what may not pause" or "suspend" in n)]
            if place_of == "what may not fail" or more == [] or place_of != "what may not pause" and self.r.random() < 0.3:
                error = next((e for e in ERRORS if e not in fails), None)
            else:
                does = self.r.choice(more)
        lied = does or error
        needs, fails = needs | does, fails | ({error} if error else NONE)
        fits = lambda n, f: n <= needs and f <= fails
        known = [(v.name, v.needs, v.fails, v.type.pointer) for v in place.vars if v.type.mode == "" and bool(v.type.inner) == bool(type.inner) and fits(v.needs, v.fails) and str(v.type.inner) == str(type.inner)]
        if lied:
            known = [k for k in known if not (k[1] <= type.needs and k[2] <= type.fails)]
        if type.mode == "" and not type.inner:
            named = [(f.name, f.needs, f.fails, False) for f in self.plain() if fits(f.needs, f.fails) and (not lied or not (f.needs <= type.needs and f.fails <= type.fails))]
            known = known * 2 + named
            stored = [Type(n, f, True) for _, n, f, _ in named if not pauses(n) or "alloc" in (needs if not type.open else place.may)]
            if stored and self.r.random() < 0.3:
                t = self.r.choice(stored)
                if direct := self.r.random() < 0.5:
                    text = self.pointer(t, place, direct=True)
                else:
                    text, value = self.name("g"), self.pointer(t, place)
                    place.before.append(f"let {text}{self.r.choice(['', f': {t}'])} = {value}")
                if boxes and "alloc" in place.may and self.r.random() < 0.3:
                    text = f"box ({text})"
                    place.used.add("alloc")
                return text, t.needs, t.fails, pauses(t.needs)
        if type.mode == "" and known and self.r.random() < 0.6:
            return self.r.choice(known)
        return *self.closure(type, place, needs, fails, depth, does, error), False

    def closure(self, type, place, needs, fails, depth, does=NONE, error=None):
        id = self.number()
        vars = [v for v in self.shared(place) if v.needs <= needs]
        takes = ""
        if type.mode == "mut" and (mine := [v for v in place.vars if v.type.mode == "mut" and v.needs <= needs and v not in place.lent]) and self.r.random() < 0.6:
            vars.append(v := self.r.choice(mine))
            place.lent.append(v)
            takes = f"[mut {v.name}]"
        elif type.mode == "move" and (mine := [v for v in place.vars if v.type.mode == "move" and v.needs <= needs and v.fails <= fails]) and self.r.random() < 0.6:
            v = self.r.choice(mine)
            place.vars.remove(v)
            vars.append(v)
            takes = f"[move {v.name}]"
        inner = Place(needs, fails, vars)
        params = "x: i64"
        if type.inner:
            g = self.name("g")
            inner.vars.append(Var(g, type.inner, type.inner.needs, type.inner.fails))
            params += f", {g}: {type.inner}"
        body = self.block(inner, 1 if depth > 1 else 2, depth + 1, self.done(does, error))
        text = f"fn{takes}({params}) {{\n{self.entered(id, type.mode != 'move')}{body}}}"
        return self.renamed(text), frozenset(inner.used), frozenset(inner.failed)

    def renamed(self, closure):
        """A closure's number needs a name of its own."""
        return re.sub(r"\bx\b", self.name("x"), closure)

    def shared(self, place):
        """What a closure may use there without listing it."""
        return [v for v in place.vars if v.type.mode in ("", "thing")]

    # ---- calls

    def marked(self, place, text, needs, fails, boxed=False, catch=False):
        """The call with `try`, `await` and `catch` as it needs them."""
        place.used |= needs & place.may
        unmarked = text
        if pauses(needs):
            text = ("await box " if boxed else "await ") + text
            place.used |= {"alloc"} if boxed else set()
            if self.lie("a mark left out"):
                return unmarked + ' catch _ { dbg("~") }' * bool(fails)
        if not fails:
            return text
        if not catch and fails <= place.may_fail and self.r.random() < 0.6:
            place.failed |= fails
            return "try " * (not self.lie("a mark left out")) + text
        return text + self.caught(fails)

    def caught(self, fails):
        """Handles a failure, and tells from its variant whose it is where that is known."""
        if fails <= set(ERRORS) and self.r.random() < 0.6:
            clash = len(fails) == 2 and self.lie("a name that two errors have")
            if clash and self.r.random() < 0.5:
                return ' catch e { match e { both => dbg("~e1"), _ => dbg("~e2") } }'
            arms = [f'{"both" if clash else f"{e}.both"} | {self.r.choice(ERRORS[e][:2])} => dbg("~{e}")' for e in sorted(fails)]
            return f" catch e {{ match e {{ {', '.join(arms)} }} }}"
        return ' catch _ { dbg("~") }'

    def call_var(self, place, v, catch=False, depth=0):
        """Calls what has a name here."""
        # What it is given may lead back to it.
        if v.type.inner and pauses(v.needs) and "alloc" not in place.may:
            return "_ = x"
        args = "x"
        if v.type.inner:
            args += ", " + self.given(Type(v.type.inner.needs, v.type.inner.fails, inner=v.type.inner.inner), place, depth)[0]
        asks = f'dbg("={v.name}")\n' if v.type.mode == "move" else ""
        place.used |= {"alloc"} if v.type.inner and pauses(v.needs) else set()
        return asks + self.marked(place, f"{v.name}({args})", v.needs, v.fails, v.type.pointer, catch)

    def given(self, type, place, depth, boxes=True):
        """An argument for a parameter of this type, which is not open."""
        text, needs, fails, bare = self.value(type, place, type.needs, type.fails, depth, boxes, "what a type allows" if boxes else "a closure in a let")
        return text, needs, fails

    def call(self, place, f, catch=False, depth=0, on=None):
        """A call of a function of the program: its text without marks, and what it does."""
        needs, fails, args = set(f.needs), set(f.fails), ([on] if on else []) + ["x"]
        for name, type in f.params:
            if not type.open:
                args.append(self.given(type, place, depth)[0])
                continue
            waits, may_fail, named = f.given[name]
            may = place.may if named and waits else frozenset(n for n in place.may if not pauses({n})) if named else NONE
            errors = place.may_fail | set(ERRORS) if may_fail else NONE
            where = "what is not named" if not named else "what the giver may not do" if self.r.random() < 0.4 else "what may not fail" if not may_fail and (waits or self.r.random() < 0.5) else "what may not pause"
            text, does, may_err, bare = self.value(type, place, may, errors, depth, True, where)
            if bare:
                needs.add("alloc")
            needs |= does & may
            fails |= may_err & errors
            args.append(text)
        return f"{f.name}({', '.join(args)})", frozenset(needs), frozenset(fails)

    def callable(self, place, kind):
        """Functions that code here may call at all."""
        heap = lambda f: self.whole(f.needs) <= place.may or not f.needs
        return [f for f in self.fns if f.kind == kind and not f.gives and f.needs <= place.may and heap(f) and (f.params or f.object is not None)
                and ("alloc" in place.may or not any(t.open and f.given[n][0] or pauses(t.needs) for n, t in f.params))]

    def on_object(self, place, catch, depth):
        """A call of a method, or of a function that takes an object of any type with it."""
        if not self.objects:
            return "_ = x"
        go, on, impls = self.objects
        near = [v for v in place.vars if isinstance(v, Thing)]
        dyn_too = "alloc" in place.may
        what = self.r.choice(near + ["type", "type"] + ["dyn"] * dyn_too)
        if isinstance(what, Thing):
            return self.method(place, what.name, what.token, go, on, catch, depth)
        which = self.r.randrange(len(impls))
        text, (go_, on_) = f"thing{which}(n: 1)", impls[which]
        if what == "dyn":
            place.used.add("alloc")
            text, go_, on_ = f"dyn[doer]({text})", go, on
        generic = [f for f in self.fns if f.object is not None]
        if generic and self.r.random() < 0.6:
            f = self.r.choice(generic)
            does, errs = set(f.needs), set(f.fails)
            for m, (_, may_fail) in f.object.items():
                real = {"go": go_, "on": on_}[m]
                does |= real.needs
                errs |= real.fails if may_fail else set()
            if not does <= place.may or f.params and "alloc" not in place.may:
                return "_ = x"
            # A `dyn` stands for a type parameter if no method takes a frame that it does not say.
            call, more, err = self.call(place, f, catch, depth, text)
            return self.marked(place, call, more | does, err | errs, catch=catch)
        return self.method(place, text, None, go_, on_, catch, depth, what == "dyn")

    def method(self, place, thing, token, go, on, catch, depth, boxed=False):
        m = self.r.choice([go, on])
        name = "go" if m is go else "on"
        needs, fails = m.needs, m.fails
        if not m.needs <= place.may and not token:
            return "_ = x"
        if token:
            needs = frozenset({("await " if pauses(m.needs) else "") + f"{token}.{name}"}) if m.needs else NONE
            fails = frozenset({f"{token}.{name}"}) if m.fails else NONE
            if not needs <= place.may:
                return "_ = x"
        if "alloc" not in place.may and (boxed or m is on):
            return "_ = x"
        asked = Fn(name, m.params, needs, fails, m.given)
        text, needs, fails = self.call(place, asked, catch, depth, thing)
        return self.marked(place, text, needs, fails, boxed, catch)

    # ---- statements

    def block(self, place, size, depth, first=""):
        lines = []
        # What is called once is called right away, on every path.
        for v in [v for v in place.vars if v.type.mode == "move"]:
            if v in place.vars and (place.named or v.needs):
                once = self.once(place, v, depth)
                lines += place.before + [once]
                place.before = []
        lines += [first] if first else []
        for _ in range(self.r.randrange(1, size + 1)):
            text = self.statement(place, depth)
            lines += place.before + [text]
            place.before, place.lent = [], []
        return "\n".join(lines) + "\n"

    def once(self, place, v, depth):
        place.vars.remove(v)
        # Handed on, or called.
        takers = [f for f in self.fns if f.kind == "fn" and f.object is None and f.needs <= place.may and len(f.params) == 1 and f.params[0][1].mode == "move" and f.params[0][1].open]
        if takers and self.r.random() < 0.5:
            f = self.r.choice(takers)
            waits, may_fail, named = f.given[f.params[0][0]]
            if named and (waits or not pauses(v.needs)) and (may_fail or not v.fails):
                return self.marked(place, f"{f.name}(x, move {v.name})", frozenset(f.needs | v.needs), frozenset(f.fails | v.fails))
        return self.call_var(place, v, depth=depth)

    def statement(self, place, depth):
        ways = [(self.deed, 3), (self.use, 4), (self.pass_on, 7), (self.let, 3), (self.inside, 3), (self.later, 2), (self.task, 2), (self.library, 1), (self.lent, 1), (self.round, 1), (self.thing, 3), (self.out, 1)]
        if depth > 3:
            ways = ways[:2]
        do = self.r.choices([w[0] for w in ways], [w[1] for w in ways])[0]
        return self.deed(place) if do == self.deed else do(place, depth)

    def use(self, place, depth):
        near = [v for v in place.vars if v.type.mode in ("", "mut") and v.needs <= place.may and (not v.type.pointer or not pauses(v.needs) or "alloc" in place.may)]
        if near:
            return self.call_var(place, self.r.choice(near), depth=depth)
        leaves = [f for f in self.plain() if f.needs <= place.may]
        f = self.r.choice(leaves)
        return self.marked(place, f"{f.name}(x)", f.needs, f.fails)

    def pass_on(self, place, depth):
        near = [f for f in self.callable(place, "fn") if f.object is None]
        if not near:
            return self.use(place, depth)
        f = self.r.choice(near)
        call, needs, fails = self.call(place, f, depth=depth)
        return self.marked(place, call, needs, fails)

    def first_calls(self, place):
        """Every function once, so that no lie goes unheard."""
        for f in self.fns:
            if f.gives:
                x = self.name("g")
                yield f"let {x} = {f.name}(x)"
                yield self.call_var(place, Var(x, f.gives, f.gives.needs, f.gives.fails))
            elif f.kind == "fn" and f.object is None:
                text = self.marked(place, *self.call(place, f, depth=1))
                yield from place.before + [text]
                place.before = []
        go, on, impls = self.objects
        for i in range(2 * len(impls)):
            text = self.method(place, f"dyn[doer](thing{i % len(impls)}(n: 1))", None, go, on, False, 1, True)
            yield from place.before + [text]
            place.before = []
        for _ in range(3 if self.plan in ("a value of another type", "a generic error of two types") else 1):
            yield self.out(place, 0)
        for c in self.numbers:
            yield f"_ = {c}"
        for c, t in self.consts:
            x = self.name("g")
            yield f"let {x} = {c}"
            yield self.call_var(place, Var(x, t, t.needs, t.fails))

    def thing(self, place, depth):
        return self.on_object(place, False, depth)

    def let(self, place, depth):
        x, roll, before = self.name("g"), self.r.random(), self.lied
        if roll < 0.6:
            f = self.r.choice(self.plain())
            type = Type(f.needs, f.fails, True)
            text = self.rash(type, "a let") or self.pointer(type, place)
            how = f": {type}" if self.r.random() < 0.5 else ""
            if self.lied == before and self.r.random() < 0.2:
                # Nothing says of what type it is, so it is one that does what either does.
                g = self.r.choice(self.plain())
                text, how = self.r.choice(["if x < 1 {{ {} }} else {{ {} }}", "match x {{ 0 => {}, _ => {} }}"]).format(f.name, g.name), ""
                type = Type(f.needs | g.needs, f.fails | g.fails, True)
        else:
            type = Type(self.effects(place.may & ALL), self.errors())
            text = self.given(type, place, depth, False)[0]
            how = f": {type}"
        place.vars.append(Var(x, type, type.needs, type.fails))
        text = f"let {x}{how} = {text}"
        if self.lied != before and type.needs <= place.may:
            text += "\n" + self.call_var(place, place.vars[-1], depth=depth)
        return text

    def inside(self, place, depth):
        """A block of its own, whose variables end with it."""
        head = self.r.choice(["if x % 2 == 0 {", "if x > 0 {", "for {n} in 0..1 {\n_ = {n}", "{", "match x { 0 => {", "with {n} = held(f: x, n: 1) {\n_ = {n}.n"])
        inner = Place(place.may, place.may_fail, [v for v in place.vars if v.type.mode != "move"], place.named, place.opens)
        body = self.block(inner, 2, depth + 1)
        place.used |= inner.used
        place.failed |= inner.failed
        tail = "}, _ => { _ = x } }" if head.startswith("match") else "}"
        return head.replace("{n}", self.name("_i")).replace("_ = _i", "_ = _i") + "\n" + body + tail

    def later(self, place, depth):
        """What a `defer` does, where no failure may leave it."""
        quiet = lambda n: not (place.opens and pauses(n))
        near = [v for v in place.vars if v.type.mode == "" and v.needs <= place.may and quiet(v.needs) and not v.type.inner and not (v.type.pointer and pauses(v.needs))]
        word = "errdefer" if place.may_fail and self.r.random() < 0.4 else "defer"
        if near and self.r.random() < 0.7:
            v = self.r.choice(near)
            text = self.marked(place, f"{v.name}(x)", v.needs, v.fails, catch=True)
        else:
            f = self.r.choice([f for f in self.plain() if f.needs <= place.may and quiet(f.needs)])
            text = self.marked(place, f"{f.name}(x)", f.needs, f.fails, catch=True)
            if f.fails and self.lie("a failure in a defer"):
                text = "try " + text.split(" catch")[0]
        return f"{word} {text}"

    def task(self, place, depth):
        """One task at a time, so that what happens stays in the order in which it was begun."""
        if not {"suspend", "alloc"} <= place.may:
            return self.pass_on(place, depth)
        n = self.name("n")
        inner = Place(place.may, place.may_fail | set(ERRORS), self.shared(place))
        more = [n for n, _ in DEEDS if not n <= place.may]
        first = self.done(self.r.choice(more)) if more and self.lie("a task") else ""
        body = self.block(inner, 2, depth + 1, first)
        place.used |= inner.used | {"suspend", "alloc"}
        fails = frozenset(inner.failed)
        text = f"nursery {n} {{ spawn({n}, fn() {{\n{body}}}) }}"
        return self.marked(place, text, frozenset({"suspend"}), fails)

    def library(self, place, depth):
        """The functions of the library that take functions."""
        id, n = self.number(), self.name("a")
        if self.r.random() < 0.5:
            may = place.may
            inner = Place(may, NONE, self.shared(place))
            body = self.block(inner, 1, depth + 1)
            place.used |= inner.used
            wait = "await " if pauses(inner.used) else ""
            taker = self.renamed(f"fn(x: move i64) {{\n{self.entered(id, False)}{body}}}")
            return f"let {n} = [x]\n{wait}drain(move {n}, {taker})"
        may = frozenset(e for e in place.may if not pauses({e}))
        inner = Place(may, NONE, self.shared(place))
        body = self.block(inner, 1, depth + 1)
        place.used |= inner.used
        less = self.renamed(f"fn(x: i64, {n}y: i64) {{\n{self.entered(id, False)}{body}x < {n}y }}")
        return f"var {n} = [x, x + 1]\nsort_by(mut {n}, {less})"

    def lent(self, place, depth):
        """What an `access fn` or an `iter fn` opens."""
        near = [(f, k) for k in ("iter", "access") for f in self.callable(place, k)]
        if not near:
            return self.use(place, depth)
        f, kind = self.r.choice(near)
        lied, before = self.lied, len(place.before)
        call, needs, fails = self.call(place, f, depth=depth, catch=True)
        # Nothing was opened when it fails, and then the block has to be left: `try` does.
        if fails and not fails <= place.may_fail:
            # Neither the call nor what was made ready for it is written.
            self.lied = lied
            del place.before[before:]
            return "_ = x"
        place.used |= needs & place.may
        place.failed |= fails
        call = ("try " if fails else "") + ("await " if pauses(needs) else "") + call
        x = self.name("y")
        inner = Place(place.may, place.may_fail, self.shared(place), opens=place.opens)
        body = self.block(inner, 1, depth + 1)
        place.used |= inner.used
        place.failed |= inner.failed
        if kind == "iter":
            return f"for {x} in {call} {{\n_ = {x}\n{body}}}"
        return f"let {x}n = x\nwith {x} = {call.replace('(x', f'({x}n', 1)} {{\n_ = {x}\n{body}}}"

    def out(self, place, depth):
        """A value whose type nothing says until it is there, and a function that says of what type it is."""
        if "alloc" not in place.may:
            return self.use(place, depth)
        place.used.add("alloc")
        type = self.r.choice(list(VALUES))
        twice = "suspend" in place.may and self.lie("a generic error of two types")
        other = self.r.choice([t for t in VALUES if t != type]) if twice or self.lie("a value of another type") else type
        text = OUTS[self.r.choice(["two tasks", "two givers"])] if twice else self.r.choice([t for t in OUTS.values() if "suspend" in place.may or "await" not in t])
        if twice and self.r.random() < 0.5:
            text = text.split(" catch ")[0] + " catch _ { {b} }"
        place.used |= {"suspend"} if "await" in text else set()
        for slot, t in (("{t}", type), ("{o}", other), ("{a}", VALUES[other][0]), ("{b}", VALUES[type][0])):
            text = text.replace(slot, t)
        # A program with a lie looks at it as either type, since nobody knows which one the checker takes it for.
        text, x, seen = text.replace("{n}", self.name()), self.name("y"), f"seen_{self.r.choice([type, other])}"
        roll = self.r.random()
        if roll < 0.3 and text.startswith("called("):
            return f"for {x} in repeated({text[7:]} {{ {seen}({x}) }}"
        if roll < 0.6:
            return f"{seen}({text})"
        if "suspend" in place.may and roll < 0.7:
            place.used.add("suspend")
            text = f"await nursery {self.name('n')} {{ {text} }}"
        return f"let {x} = {text}\n{seen}({x})"

    def round(self, place, depth):
        """A loop over functions."""
        f = self.r.choice(self.plain())
        type = Type(f.needs, f.fails, True)
        g = self.name("g")
        inner = Place(place.may, place.may_fail, self.shared(place) + [Var(g, type, type.needs, type.fails)], opens=place.opens)
        text = f"for {g} in [{self.pointer(type, place)}, {self.rash(type, 'a list') or self.pointer(type, place)}] {{\n{self.block(inner, 1, depth + 1)}}}"
        place.used |= inner.used
        place.failed |= inner.failed
        return text

    # ---- definitions

    def signature(self, id, may_fail, place, given, objects=None):
        """What the function that did all this declares. A lie leaves something out."""
        needs, fails = self.whole(place.used & ALL), frozenset(place.failed & set(ERRORS))
        named = {n: w for n, w in given.items() if n in place.used or f"await {n}" in place.used}
        likes = {n for n, (_, f) in given.items() if f}
        if needs and self.lie("an effect left out"):
            needs -= {self.r.choice(sorted(needs))}
        if fails and self.lie("a failure left out"):
            fails -= {self.r.choice(sorted(fails))}
        if named and self.lie("a parameter left out"):
            named.pop(self.r.choice(sorted(named)))
        written = {n: f"await {n}" if w else n for n, (w, _) in named.items()}
        if any(w for w, _ in named.values()) and self.lie("an await left out"):
            n = self.r.choice(sorted(n for n, (w, _) in named.items() if w))
            written[n] = n
        if likes and self.lie("a failure passed on left out"):
            likes.remove(self.r.choice(sorted(likes)))
        self.signs[id] = (needs, fails, {n: w.startswith("await ") for n, w in written.items()}, likes)
        text = spelled(needs)
        if written:
            text = text[:-1].rstrip() + (", " if needs else " ") + ", ".join(written[n] for n in sorted(written)) + " }"
        return needs, fails, named, failing(fails | likes) + text

    def probes(self, id, how):
        """Asks each open parameter that the signature names who it is."""
        out = ""
        for n, call in how.items():
            waits, fails = self.signs[id][2][n], n in self.signs[id][3]
            out += f'dbg("={n}")\n' + ("await " if waits else "") + call + (" catch _ { }" if fails else "") + "\n"
        return out

    def leaf(self):
        """A function that does things itself."""
        id, name = self.number(), self.name("leaf")
        place = Place(self.effects(), self.errors(), [])
        if not self.fns:
            place = Place(NONE, NONE, [])
        body = "\n".join(self.deed(place) for _ in range(self.r.randrange(1, 4)))
        needs, fails, _, said = self.signature(id, None, place, {})
        self.fns.append(Fn(name, [], needs, fails, {}))
        clause = f"\n    {self.r.choice(['requires', 'audit requires'])} {self.clause}(x) > -9\n" if self.r.random() < 0.3 else ""
        body = f"{clause}{{\n{self.entered(id)}{body}\n}}\n"
        # A number with the name of effects is still a number.
        x = self.r.choice(sorted({"io"} | {n for n in needs if n in ATOMS and n not in ("par", "suspend") and "." not in n})) if self.r.random() < (0.8 if self.plan == "an effect left out" else 0.3) else "x"
        return f"fn {name}({x}: i64) {said} {re.sub(r'\bx\b', x, body)}"

    def counter(self):
        """What clauses call, and the constants. Neither may do a thing that shows."""
        text = ""
        for use in ("clause", "constant"):
            id, name = self.number(), self.name("count")
            does = self.r.choice([{"io.term"}, {"io.clock"}, {"alloc"}] if use == "constant" else [{"io.term"}, {"io.clock"}]) if self.lie(f"a {use} that does more") else NONE
            self.signs[id] = (frozenset(does), NONE, {}, set())
            text += f'fn {name}(x: i64) -> i64 {spelled(does)} {{\ndbg("+{id}")\ndefer dbg("-{id}")\n{self.done(does)}\nx\n}}\n'
            if use == "clause":
                self.clause, self.clause_id = name, id
            else:
                self.numbers.append(self.name("number"))
                text += f"const {self.numbers[0]}: i64 = {name}(1)\n"
        return text

    def constant(self):
        """A constant that holds a function, or holds something with one in it."""
        f = self.r.choice(self.fns)
        type = Type(f.needs, f.fails, True)
        known = [f.name] + [c for c, t in self.consts if (t.needs, t.fails) == (type.needs, type.fails)]
        name, text = self.name("const"), self.rash(type, "a constant") or self.r.choice(known)
        whole, value, part = self.r.choice(CONSTANTS)
        self.consts.append((part.format(c=name, w=f.name), type))
        return f"const {name}: {whole.format(t=type)} = {value.format(v=text, w=f.name)}\n"

    def params(self, place, most=3):
        """Parameters that are functions. For each open one it is settled here whether it may pause and fail."""
        params, given = [], {}
        for _ in range(self.r.randrange(1, most)):
            name, roll, mode = self.name("f"), self.r.random(), self.r.choice(["", "", "", "mut", "move"] if not any(t.mode == "move" for _, t in params) else ["", "mut"])
            if roll < 0.55:
                waits, fails = self.r.random() < 0.4, self.r.random() < 0.4
                inner = Type(self.effects(), self.errors()) if mode == "" and self.r.random() < 0.2 else None
                type = Type(mode=mode, inner=inner, open=True)
                given[name] = (waits, fails)
                place.vars.append(Var(name, type, {f"await {name}" if waits else name}, {name} if fails else NONE))
                place.may |= {f"await {name}" if waits else name}
                place.may_fail |= {name} if fails else NONE
                if waits and self.paired:
                    place.may |= {"alloc"}
            elif roll < 0.7:
                f = self.r.choice(self.plain())
                type = Type(f.needs, f.fails, True)
                place.vars.append(Var(name, type, type.needs, type.fails))
            else:
                type = Type(self.effects(self.r.choice([place.may & ALL, ALL])), self.errors(), mode=mode if mode != "move" else "")
                place.vars.append(Var(name, type, type.needs, type.fails))
            params.append((name, type))
        return params, given

    def function(self, main=False):
        """A function that is given functions, and calls others with functions."""
        id, name = self.number(), "main" if main else self.name("go")
        place = Place(self.effects() if self.r.random() < 0.7 else ALL, NONE if main else self.errors(), [], True)
        if main:
            place.may, self.main = ALL, id
        params, given = ([], {}) if main or self.r.random() < 0.1 else self.params(place)
        generic, thing = "", None
        if self.objects and not main and self.r.random() < 0.3:
            thing = Thing(self.name("o"), self.name("s"))
            generic = f"[{thing.token}: doer]"
            place.vars.append(thing)
            go, on, _ = self.objects
            tokens = {m: ("await " if pauses(s.needs) else "") + f"{thing.token}.{m}" for m, s in (("go", go), ("on", on)) if s.needs}
            place.may |= frozenset(tokens.values())
            place.may_fail |= frozenset(f"{thing.token}.{m}" for m, s in (("go", go), ("on", on)) if s.fails)
        if pauses(place.may) and self.paired:
            place.may |= {"alloc"}
        if main:
            place.vars = []
        first = "\n".join(self.first_calls(place)) if main else "{probes}"
        body = self.block(place, 5 if main else 3, 0, first)
        if thing and pauses(place.used) and self.paired:
            place.used.add("alloc")
        needs, fails, named, said = self.signature(id, None, place, given)
        # Methods are named as they were used, and asked as parameters are.
        methods = {}
        if thing:
            used = {m: tokens[m] for m in tokens if tokens[m] in place.used}
            if used and self.lie("a method left out"):
                used.pop(self.r.choice(sorted(used)))
            errs = {m for m in ("go", "on") if f"{thing.token}.{m}" in place.failed}
            methods = {m: (m in used, m in errs) for m in {**used, **dict.fromkeys(errs)}}
            head, _, tail = said.partition("needs {")
            tail = tail.rstrip(" }").strip()
            said = head + "needs { " + ", ".join([tail] * bool(tail) + sorted(used.values())) + " }" if used or tail else head + "needs {}"
            if errs:
                likes = " | ".join(sorted(f"{thing.token}.{m}" for m in errs))
                said = "fails " + likes + (" | " + said[6:] if said.startswith("fails ") else " " + said)
            for m, t in used.items():
                self.signs[id][2][f"{thing.token}.{m}"] = t.startswith("await ")
            self.signs[id][3].update(f"{thing.token}.{m}" for m in errs)
        probes = ""
        for n, t in params:
            if n in self.signs[id][2] and t.mode != "move":
                inner = ", hush" if t.inner else ""
                probes += self.asked(id, n, f"{n}(-1{inner})")
        for m in sorted(methods):
            if (key := f"{thing.token}.{m}") in self.signs[id][2]:
                iface = {"go": go, "on": on}[m]
                probes += self.asked(id, key, f"{m}({thing.name}, -1{', hush' if m == 'on' else ''})", bool(iface.fails))
        written = ", ".join(([f"{thing.name}: {thing.token}"] if thing else []) + ["x: i64"] + [f"{n}: {t}" for n, t in params])
        f = Fn(name, params, needs, fails, {n: (w, e, n in named) for n, (w, e) in given.items()})
        f.object = {m: h for m, h in methods.items()} if thing else None
        if main:
            return f'fn main() {said} {{\ndbg("+{id}")\ndefer dbg("-{id}")\nfor x in 0..3 {{\n{body}}}\n}}\n'
        self.fns.append(f)
        return f"fn {name}{generic}({written}) {said} {{\n{self.entered(id, not params and not thing)}{body.replace("{probes}", probes)}}}\n"

    def asked(self, id, key, call, fails=False):
        waits = self.signs[id][2][key]
        return f'dbg("={key}")\n' + ("await " if waits else "") + call + (" catch _ { }" if fails or key in self.signs[id][3] else "") + "\n"

    def maker(self):
        """A function that gives one back."""
        id, name = self.number(), self.name("give")
        f = self.r.choice(self.plain())
        type = Type(f.needs, f.fails, True)
        place = Place(NONE, NONE, [])
        less = [g.name for g in self.plain() if g.needs <= type.needs and g.fails <= type.fails]
        first, last = (self.rash(type, "what is given back") or self.r.choice(less + [self.pointer(type, place)]) for _ in range(2))
        self.signs[id] = (NONE, NONE, {}, set())
        self.fns.append(Fn(name, [], NONE, NONE, {}, gives=type))
        return f'fn {name}(x: i64) -> {type} needs {{}} {{\ndbg("+{id}")\ndefer dbg("-{id}")\nif x == 1 {{ return {first} }}\n{last}\n}}\n'

    def opener(self):
        """An `iter fn` or an `access fn` that is given a function. The caller's block runs as if it were not active."""
        id, kind = self.number(), self.r.choice(["iter", "access"])
        name = self.name(kind)
        place = Place(self.effects(), self.errors(), [], True, True)
        params, given = self.params(place, 2)
        params = [(n, t) for n, t in params if t.mode != "move"]
        place.vars = [v for v in place.vars if v.name in dict(params)]
        given = {n: g for n, g in given.items() if n in dict(params)}
        before = self.block(place, 1, 2)
        inner = Place(place.may - {n for n in place.may if pauses({n})}, NONE, place.vars)
        after = self.block(inner, 1, 2)
        place.used |= inner.used
        needs, fails, named, said = self.signature(id, None, place, given)
        self.fns.append(Fn(name, params, needs, fails, {n: (w, e, n in named) for n, (w, e) in given.items()}, kind))
        probes = "".join(self.asked(id, n, f"{n}(-1{', hush' if t.inner else ''})") for n, t in params if n in self.signs[id][2])
        written = ", ".join(["x: i64"] + [f"{n}: {t}" for n, t in params])
        gives = "i64 from x" if kind == "access" else "i64"
        return f'{kind} fn {name}({written}) -> {gives} {said} {{\ndbg("+{id}")\nerrdefer dbg("%{id}")\n{probes}{before}dbg("-{id}")\nyield x\ndbg("+{id}")\n{after}dbg("-{id}")\n}}\n'

    def changer(self):
        """A function that puts another one where one was. Then it is called by whoever lent the place."""
        name, id = self.name("put"), self.number()
        f = self.r.choice(self.plain())
        type = Type(f.needs, f.fails, True)
        place = Place(NONE, NONE, [])
        self.signs[id] = (NONE, NONE, {}, set())
        text = f'fn {name}(p: mut {type}) needs {{}} {{\ndbg("+{id}")\ndefer dbg("-{id}")\nlet x = 0\np = {self.rash(type, "a place that is lent") or self.pointer(type, place)}\n}}\n'
        less = [g for g in self.plain() if g.needs <= type.needs and g.fails <= type.fails]
        if self.lie("a place that allows less") and (other := [g for g in less if (g.needs, g.fails) != (f.needs, f.fails)]):
            text += self.lender(name, self.r.choice(other))
        else:
            text += self.lender(name, f)
        return text

    def keeper(self):
        """A function that changes a parameter which its clauses name, and calls it. Who gives it pays for what was given, so
        only what was got from that, or needs nothing, may be put there."""
        name, id, p, k, put = self.name("keep"), self.number(), self.name("f"), self.name("g"), self.name("put")
        calm = [f for f in self.plain() if not f.fails and not pauses(f.needs)]
        f, quiet = self.r.choice(calm), next(f for f in calm if not f.needs)
        open = self.r.random() < 0.5
        other = self.r.choice([g for g in self.plain() if not pauses(g.needs) and (open or not g.fails)])
        lied = not (other.needs <= f.needs and not other.fails) and self.lie("a named parameter that is changed")
        type = f"fnptr(i64)" if open else f"fnptr(i64) {spelled(f.needs | other.needs)}"
        fails = bool(other.fails) and open
        way = self.r.choice([c for c in CHANGES if lied or "{put}" not in c])
        value = other.name if lied else "was" if "swap" in way else self.r.choice([quiet.name, "was"])
        self.signs[id] = (NONE, NONE, {p: False}, {p} if fails else set())
        text = f"fn {put}({p}: mut {type}) needs {{}} {{ {p} = {value} }}\n" if "{put}" in way else ""
        change = way.format(p=p, k=k, v=value, t="" if open or value == "was" else f": {type}", put=put)
        was = f"let was = {p}\n" if value == "was" else ""
        probe = self.asked(id, p, f"{p}(-1)", fails)
        clauses = f"{f'fails {p} ' if fails else ''}needs {{ {p} }}"
        text += f"fn {name}(x: i64, {p}: move {type}) {clauses} {{\n{self.entered(id, False)}{probe}{was}{change}\n{'try ' if fails else ''}{p}(x)\n}}\n"
        caller, cid = self.name("leaf"), self.number()
        self.signs[cid] = (f.needs, NONE, {}, set())
        self.fns.append(Fn(caller, [], f.needs, NONE, {}))
        return text + f"fn {caller}(x: i64) {spelled(f.needs)} {{\n{self.entered(cid)}{name}(x, {f.name})\n}}\n"

    def lender(self, put, f):
        name, id = self.name("leaf"), self.number()
        type = Type(f.needs, f.fails, True)
        needs = self.whole(f.needs)
        self.signs[id] = (needs, f.fails, {}, set())
        self.fns.append(Fn(name, [], needs, f.fails, {}))
        call = ("try " if f.fails else "") + ("await box " if pauses(f.needs) else "") + "p(x)"
        if pauses(f.needs) and "alloc" not in needs:
            self.fns.pop()
            return ""
        return f"fn {name}(x: i64) {failing(f.fails)}{spelled(needs)} {{\n{self.entered(id)}var p: {type} = {f.name}\n{put}(mut p)\n{call}\n}}\n"

    def show(self):
        """A type that shows itself. Whoever writes the braces says `alloc`, so nothing else may happen."""
        id, needs, error = self.number(), frozenset({"alloc"}), None
        self.signs[id] = (needs, NONE, {}, set())
        more, body = "", ""
        if self.lie("a show that does more"):
            error = self.r.choice([None, None, *sorted(ERRORS)])
            did = NONE if error else frozenset(self.r.choice([n for n, _ in DEEDS if n != {"alloc"}]))
            needs |= did
            # Either its own signature says so, or not even that does.
            more = self.r.choice([failing({error} if error else NONE) + spelled(needs), ""])
            body = self.done(did, error)
        return f"""type shown = struct {{ n: i64 }}
impl show for shown {{ fn show(o: shown, out: mut string) {more or "needs { alloc }"} {{
let x = o.n
{self.entered(id, False)}{body or 'dbg("!alloc")'}
append(mut out, "{{x}}")
}} }}
"""

    def interface(self):
        """An interface with a method that is given a function, and two types that have it."""
        needs = [self.effects(), self.effects()]
        fails = [self.errors(), self.errors()]
        waits, may_fail = self.r.random() < 0.4, self.r.random() < 0.4
        if waits and self.paired:
            needs[1] |= {"alloc"}
        type = Type(open=True)
        go = Fn("go", [], needs[0], fails[0], {})
        on = Fn("on", [("f", type)], needs[1], fails[1], {"f": (waits, may_fail, True)})
        likes = {"f"} if may_fail else set()
        named = spelled(needs[1])[:-1].rstrip() + (", " if needs[1] else " ") + ("await f" if waits else "f") + " }"
        text = f"interface doer {{\nfn go(o: self, x: i64) {failing(fails[0])}{spelled(needs[0])}\nfn on(o: self, x: i64, f: fn(i64)) {failing(fails[1] | likes)}{named}\n}}\n"
        impls = []
        for i in range(2):
            made = []
            for m, takes in ((go, False), (on, True)):
                id = self.number()
                more = [n for n, _ in DEEDS if not n <= m.needs]
                errors = sorted(set(ERRORS) - m.fails)
                extra, error = NONE, None
                if (more or errors) and self.lie("a method that does more"):
                    if not more or errors and self.r.random() < 0.3:
                        error = self.r.choice(errors)
                    else:
                        extra = self.r.choice(more)
                place = Place(m.needs | extra, m.fails | ({error} if error else NONE), [], True)
                place.used |= extra
                place.failed |= {error} if error else NONE
                given = {}
                if takes:
                    place.vars.append(Var("f", type, {"await f" if waits else "f"}, likes))
                    place.may |= {"await f" if waits else "f"}
                    place.may_fail |= likes
                    given = {"f": (waits, may_fail)}
                body = self.block(place, 2, 2, self.done(extra, error))
                # What the interface says of `f`, each `impl` has to say as well.
                if takes:
                    place.used |= {"await f"} | ({"alloc"} if self.paired else set()) if waits else {"f"}
                did, errs, called, said = self.signature(id, None, place, given)
                probes = self.asked(id, "f", "f(-1)") if "f" in self.signs[id][2] else ""
                made.append((id, m.name, said, probes, body, Fn(m.name, m.params, did, errs, {"f": (waits, may_fail, "f" in called)} if takes else {})))
            text += f"type thing{i} = struct {{ n: i64 }}\nimpl doer for thing{i} {{\n"
            for id, name, said, probes, body, _ in made:
                text += f"fn {name}(o: thing{i}, x: i64{', f: fn(i64)' if name == 'on' else ''}) {said} {{\n{self.entered(id)}{probes}{body}}}\n"
            text += "}\n"
            impls.append((made[0][5], made[1][5]))
        self.objects = (go, on, impls)
        return text

    # ---- what a run shows

    def honest(self):
        """Whether it must be accepted."""
        return self.paired and not self.lied

    def broken(self, trace):
        """The first thing in a run that a signature does not allow, if there is one."""
        if self.lied in ALWAYS:
            return f"it was accepted with {self.lied}"
        # Before the first line of `main`, the checker tried its clauses.
        trace = trace[re.search(rf"^\d+:\d+: \+{self.main}$", trace, re.M).start():]
        for type, shown in re.findall(r"^\d+:\d+: #(\w+)\n\d+:\d+: (.*)$", trace, re.M):
            if not re.fullmatch(VALUES[type][1], shown):
                return f"`{shown}` is taken for a `{type}`"
        active, failures, asking = [], [], None
        for word in re.findall(r"^\d+:\d+: ([-+?=!^~%]\S*)$", trace, re.M):
            sign, what = word[0], word[1:]
            # A clause is evaluated before the function that has it can answer.
            clause = what == str(self.clause_id)
            if sign == "+":
                if asking and not clause:
                    active[-1][1].setdefault(asking, int(what))
                active.append((int(what), {}))
            elif sign == "=":
                asking = what
                continue
            elif sign == "?":
                active[-1][1][asking] = int(what)
            elif sign == "!":
                for i, (id, came) in enumerate(active):
                    if id in self.signs and not self.allows(id, came, what, active[i + 1:]):
                        return f"function {id} is active when `{what}` is used, and its signature does not say so"
            elif sign == "^":
                failures.append((what, list(active)))
            elif sign == "~":
                if not failures:
                    return "something was caught and nothing had failed"
                if what not in ("", failures[-1][0]):
                    return f"`{failures[-1][0]}` failed and was taken for `{what}`"
                failures.pop()
            elif sign == "%" and (not active or active[-1][0] != int(what)):
                # An opener that had stopped at its `yield` was not active.
                pass
            elif sign in "-%":
                while active and active[-1][0] != int(what):
                    active.pop()
                if not active:
                    return f"function {what} was left and had not been entered"
                left = active.pop()
                if failures and any(left is a for a in failures[-1][1]) and int(what) in self.signs:
                    error, then = failures[-1]
                    i = next(i for i, a in enumerate(then) if a is left)
                    if not self.fails(left[0], left[1], error, then[i + 1:]):
                        return f"function {what} failed with `{error}`, and its signature does not say so"
            asking = asking if clause else None
        return None

    def allows(self, id, came, effect, above):
        needs, _, named, _ = self.signs[id]
        inside = {a[0] for a in above}
        return effect in needs or any((came.get(n) in inside or n not in came) and (waits or effect != "suspend") for n, waits in named.items())

    def fails(self, id, came, error, above):
        _, fails, _, likes = self.signs[id]
        inside = {a[0] for a in above}
        # One that is named only in `fails` was never asked, and then nobody can tell.
        return error in fails or any(came.get(n, None) in inside or n not in came for n in likes)


class Thing(Var):
    """A value of a type parameter whose bound is the interface."""

    def __init__(self, name, token):
        super().__init__(name, Type(mode="thing"), NONE, NONE)
        self.token = token


if __name__ == "__main__":
    import sys
    p = Program(int(sys.argv[1]))
    print(p.text)
    print("//", p.lied)
