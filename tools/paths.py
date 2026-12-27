"""Functions that lend by a path of fields, for `holes.py`, and callers that reach the same value by other paths.

What a function says `from` is all that its callers hold, so a caller changes what lies outside of it and then looks at
what it was lent. A checker that lets a body give back something wider, or that loses a part of a path on the way, shows
as a false assertion. Now and then a claim is too narrow, or a change overlaps it, which the checker has to refuse.
"""
import re

LIBRARY = """
type leaf = struct { src: string, note: string }
type twin = struct { one: leaf, spare: leaf }
type pane = struct { pair: twin, side: leaf, deep: box[leaf], kept: option[leaf], i: i64, words: vec[string], leaves: vec[leaf] }

fn new_leaf(k: i64) -> leaf needs { alloc } { leaf(src: "src {k}", note: "note {k}") }
fn new_twin(k: i64) -> twin needs { alloc } { twin(one: new_leaf(k), spare: new_leaf(k + 1)) }
fn new_leaves(k: i64) -> vec[leaf] needs { alloc } { [new_leaf(k), new_leaf(k + 1), new_leaf(k + 2)] }
fn new_pane(k: i64) -> pane needs { alloc } {
    pane(pair: new_twin(k), side: new_leaf(k + 2), deep: box(new_leaf(k + 3)), kept: some(new_leaf(k + 4)), i: k, words: ["word {k}", "w"], leaves: new_leaves(k + 5))
}
fn leaf_src(l: leaf) -> str from l.src needs {} { l.src }
fn one_src(t: twin) -> str from t.one.src needs {} { leaf_src(t.one) }
fn one_again(t: twin) -> str from t.one.src needs {} { one_src(t) }
fn pick(p: pane) -> leaf from p.pair needs {} { p.pair.spare }

interface tagged { fn tag(x: self, by: pane) -> str from by.side.src needs {} }
impl tagged for i64 { fn tag(x: i64, by: pane) -> str from by.side.src needs {} { by.side.src } }
fn through[t: tagged](x: t, by: pane) -> str from by.side.src needs {} { tag(x, by) }
"""

# The changes to what is truly referred to where that lies apart from what a mistaken checker might take it to be: a part
# of what `pick` gives, an item of a range, a field behind a name.
SPARE = ['@.pair.spare.src = "p #"', "@.pair.spare = new_leaf(#)", 'append(mut @.pair.spare.note, "+")']
ITEMS = ['@.leaves[1].src = "l #"']

# What makes a text out of a `pane` called `@`: the lines before it, the expression, and what a checker that is right
# takes it to lie in.
FORMS = [
    ([], "trim(@.pair.one.src)", ["pair.one.src"]),
    ([], "@.pair.spare.note", ["pair.spare.note"]),
    ([], "@.side.note", ["side.note"]),
    ([], "@.deep.src", ["deep.src"]),
    ([], "@.words[0]", ["words"]),
    ([], "leaf_src(@.side)", ["side.src"]),
    ([], "leaf_src(@.deep)", ["deep.src"]),
    ([], "one_src(@.pair)", ["pair.one.src"]),
    ([], "one_again(@.pair)", ["pair.one.src"]),
    (["let t = @.pair"], "one_src(t)", ["pair.one.src"]),
    (["let t = @.pair", "let u = t.one"], "u.src", ["pair.one.src"]),
    (["let u = @.pair.one"], "leaf_src(u)", ["pair.one.src"]),
    (["let t = @.pair"], "leaf_src(t.spare)", ["pair.spare.src"]),
    ([], "leaf_src(pick(@))", ["pair"]),
    (["let t = pick(@)"], "leaf_src(t)", ["pair"]),
    (["let t = pick(@)"], "t.note", ["pair"]),
    ([], "leaf_src(@.leaves[0])", ["leaves"]),
    (["let s = @.leaves[1..3]"], "leaf_src(s[0])", ["leaves"]),
    ([], "tag(0, @)", ["side.src"]),
    ([], "through(0, @)", ["side.src"]),
    ([], "match @.kept { some(l) => leaf_src(l), none => \"\" }", ["kept"]),
    ([], "if @.i % 2 == 0 { @.pair.one.src } else { leaf_src(@.deep) }", ["pair.one.src", "deep.src"]),
]
# Places of type `string` that can be lent as `mut`.
PLACES = ["pair.one.src", "pair.one.note", "pair.spare.src", "side.src", "deep.note", "words[1]", "leaves[1].src"]
# A change to a `pane` called `@`, and the places that it changes. `#` is a number used nowhere else.
POKES = [
    ("@.i += 1", ["i"]),
    ('@.pair.one.src = "q #"', ["pair.one.src"]),
    ('append(mut @.pair.one.note, "+")', ["pair.one.note"]),
    ('append(mut @.pair.spare.note, "+")', ["pair.spare.note"]),
    ('@.pair.spare.src = "p #"', ["pair.spare.src"]),
    ("@.pair.one = new_leaf(#)", ["pair.one"]),
    ("@.pair.spare = new_leaf(#)", ["pair.spare"]),
    ("@.pair = new_twin(#)", ["pair"]),
    ('@.side.src = "s #"', ["side.src"]),
    ('@.side.note = "n #"', ["side.note"]),
    ("@.side = new_leaf(#)", ["side"]),
    ('@.deep.src = "d #"', ["deep.src"]),
    ('@.deep.note = "e #"', ["deep.note"]),
    ("@.deep = box(new_leaf(#))", ["deep"]),
    ("@.kept = none", ["kept"]),
    ("@.kept = some(new_leaf(#))", ["kept"]),
    ('@.words = ["v #"]', ["words"]),
    ('push(mut @.words, "more")', ["words"]),
    ('@.leaves[1].src = "l #"', ["leaves"]),
    ('@.leaves[0].src = "k #"', ["leaves"]),
    ("@.leaves = new_leaves(#)", ["leaves"]),
    ("@ = new_pane(#)", [""]),
    ("swap_places(mut @.pair.one, mut @.pair.spare)", ["pair.one", "pair.spare"]),
    ("swap_places(mut @.pair.one, mut @.side)", ["pair.one", "side"]),
    ("eat(move @)\n@ = new_pane(#)", [""]),
]


def overlap(a, b):
    a, b = a.split(".") if a else [], b.split(".") if b else []
    return all(x == y for x, y in zip(a, b))


def covering(w, place):
    """A claim that covers `place`: the place or one that it lies in, and now and then one that does not."""
    parts = place.split("[")[0].split(".")
    if w.r.random() < w.rash:
        return w.r.choice(["side", "pair.one", "pair.one.src", "i", "pair.spare", "deep.note"])
    return ".".join(parts[:w.r.choice([len(parts)] * 4 + list(range(len(parts))))])


def written(claims):
    return ", ".join(f"p.{c}" if c else "p" for c in dict.fromkeys(claims))


def pokes(w, p, claims, sly=()):
    """A few changes, outside of what is claimed unless this program is one that pries. Now and then one of `sly`."""
    if sly and w.r.random() < 0.15:
        w.put(w.r.choice(sly).replace("@", p).replace("#", str(1000 + w.r.randrange(10 ** 6))))
    for _ in range(w.r.randrange(1, 4)):
        prying = w.r.random() < (0.5 if w.early else w.rash)
        apart = [k for k in POKES if prying or not any(overlap(a, c) for a in k[1] for c in claims)]
        if apart:
            for line in w.r.choice(apart)[0].replace("@", p).replace("#", str(1000 + w.r.randrange(10 ** 6))).split("\n"):
                w.put(line)



def statement(w):
    """Lends from a new `pane`, changes it, and compares what was lent with what it was."""
    p, got, was = w.name("g"), w.name("r"), w.name("was")
    w.put(f"var {p} = new_pane({w.r.randrange(100)})")
    kind = w.r.choice(["plain", "plain", "plain", "here", "block", "mut", "access"])
    if kind in ("plain", "here", "block"):
        before, text, inside = w.r.choice(FORMS)
        claims = [covering(w, place) for place in inside]
        lines = renamed(w, [*before, text])
        if kind == "plain":
            of = w.name("lend")
            body = "\n".join("    " + line.replace("@", "p") for line in lines)
            w.made.append(f"fn {of}(p: pane) -> str from {written(claims)} needs {{}} {{\n{body}\n}}")
            w.put(f"let {got} = {of}({p})")
        else:
            claims = inside
            if kind == "here":
                for line in lines[:-1]:
                    w.put(line.replace("@", p))
                w.put(f"let {got}: str = {lines[-1].replace('@', p)}")
            else:
                w.put(f"let {got}: str = if true {{")
                for line in lines:
                    w.put("    " + line.replace("@", p))
                w.put('} else { "" }')
        w.put(f"let {was} = copy {got}")
        sly = SPARE if "pick" in str(lines) or ".spare" in text else ITEMS if ".leaves" in str(lines) else ()
        pokes(w, p, claims, sly)
        w.put(f"assert {got} == {was}")
        return
    place = w.r.choice(PLACES)
    claims, of = [covering(w, place)], w.name("lend")
    if kind == "mut":
        w.made.append(f"fn {of}(p: mut pane) -> mut string from {written(claims)} needs {{}} {{ mut p.{place} }}")
    else:
        w.made.append(f"access fn {of}(p: mut pane) -> mut string from {written(claims)} needs {{}} {{ yield mut p.{place} }}")
        # Its body is still running, with all of the argument.
        claims = [""]
    w.put(f"with mut {got} = {of}(mut {p}) {{")
    w.depth += 1
    w.put(f"let {was} = copy {got}")
    pokes(w, p, claims)
    w.put(f"assert {got} == {was}")
    w.put(f'append(mut {got}, "!")')
    w.depth -= 1
    w.put("}")


def renamed(w, lines):
    """The same lines with names of their own for what they declare."""
    for short in ("t", "u", "s"):
        long = w.name(short)
        lines = [re.sub(rf"(?<![.\w@]){short}(?![\w(])", long, line) for line in lines]
    return lines
