"""Programs that add texts to texts and print them, whose pieces fail, leave, wait, stop, look at the text itself and change each other:
the compiler writes such a piece straight into its place where nobody can tell (src/emit/text.rs). Everything there is to
see is printed after each step, and by what runs when a function is left. Two types show themselves: they append, cut, start
again, read what they wrote, trap, and show each other.
"""
import random

HEAD = """import term
import clock
type rec = struct { name: string, n: i64, tags: vec[string] } derives eq, show
type spot = copy struct { x: i64, at: array[i64, 2] } derives eq, show
type wrong = enum { odd(i64) } derives eq, show
fn risky(n: i64) -> i64 fails wrong needs {} { if n % 3 == 1 { fail odd(n) }
    n }
fn later(n: i64) -> i64 fails wrong needs { suspend, io.clock } { await clock.sleep(ms(n % 3))
    try risky(n) }
fn word_of(n: i64) -> string needs { suspend, io.clock, alloc } { await clock.sleep(ms(1))
    "w{n}, long enough for the heap" }
fn change(s: mut string) -> i64 needs { alloc } { append(mut s, "!")
    len(s) }
fn renew(s: mut string) -> i64 needs { alloc } { s = "new{len(s)}"
    1 }
fn bump(n: mut i64) -> i64 needs {} { n += 1
    n }
fn turn(p: mut spot) -> i64 needs {} { p.at[0] += 1
    p.at[0] }
fn eaten(s: move string) -> i64 needs {} { len(s) }
fn drop_all(v: mut vec[string]) -> i64 needs {} { let n = len(v)
    clear(mut v)
    n }
fn hand(s: str, f: mut fn(str)) needs { f } { f(s) }
fn front(s: str) -> str from s needs {} { s[0..min(len(s), 2)] }
fn twice(s: str) -> string needs { alloc } { "{s}{s}" }
fn first(v: mut vec[string]) -> mut string? from v needs {} { if len(v) == 0 { none } else { some(mut v[0]) } }
access fn opened(r: mut rec) -> mut string from r needs { alloc } { yield mut r.name
    append(mut r.name, "{r.n}{r.tags}") }
"""
# Types with a `show` of their own, and one around them that derives it. `{0}` and `{1}` are what they do.
SHOWN = """type leaf = struct {{ word: string, n: i64 }} derives eq
type limb = struct {{ leaf: leaf, more: vec[leaf], next: option[box[limb]], n: i64 }} derives eq
type wood = struct {{ limb: limb, last: option[leaf] }} derives eq, show
impl show for leaf {{ fn show(x: leaf, out: mut string) needs {{ alloc }} {{
{0}
}} }}
impl show for limb {{ fn show(x: limb, out: mut string) needs {{ alloc }} {{
{1}
}} }}
fn told[t: show](x: t) -> string needs {{ alloc }} {{ "({{x}})" }}
fn say(n: i64) -> i64 needs {{ io.term, alloc }} {{ term.print("  say {{n}}")
    n }}
fn same(a: limb, b: limb) -> i64 needs {{}} {{ assert a.leaf == b.leaf or a.n > 1
    1 }}
fn leaf_of(s: str, n: i64) -> leaf needs {{ alloc }} {{ leaf(word: "{{s}}", n: n) }}
fn limb_of(s: str, n: i64) -> limb needs {{ alloc }} {{
    var more = vec.new[leaf]()
    for i in 0..n % 3 {{ push(mut more, leaf_of(s, i)) }}
    limb(leaf: leaf_of(s, n), more: move more, next: if n % 4 > 1 {{ some(box(limb_of("in", n % 4 - 2))) }} else {{ none }}, n: n)
}}
fn grown(l: mut limb) -> i64 needs {{ alloc }} {{ append(mut l.leaf.word, "+")
    push(mut l.more, leaf_of("new", len(l.more)))
    l.n += 1
    l.n }}
"""
TEXTS = ["s", "a", "b", "r.name", "v[0]", "v[i]", "r.tags[0]"]


class Program:
    def __init__(self, seed):
        self.r, self.names = random.Random(seed), 0
        self.stops, self.waits = self.r.random() < .25, self.r.random() < .7
        fns = [self.function(k) for k in range(2)]
        runs = "\n".join(f"""        term.print("{{catch await f{k}(n)}}")
        for k in 1..5 {{
            let got = catch await nursery m within ms(k) {{ try await f{k}(n) }}
            term.print("{{got}}")
        }}""" for k in range(2))
        shown = SHOWN.format(self.look(['x.word', 'x.n', 'len(x.word)']), self.look(['x.leaf', 'x.more', 'x.next', 'x.n', 'told(x.leaf)', 'x.leaf.word']))
        self.text = HEAD + shown + "".join(fns) + f"fn main() needs {{ suspend, io, par, alloc }} {{\n    for n in 0..5 {{\n{runs}\n    }}\n}}\n"

    def look(self, parts):
        """The body of a `show`. Most only append, since that is what is written in place."""
        r = self.r
        simple = r.random() < .5
        def piece():
            return r.choice(["", ":", "é", "a piece of more than sixteen bytes"]) + "{" + r.choice(parts) + "}"
        def step():
            k = 0 if simple else r.randrange(9)
            if k < 4:
                text = "".join(piece() for _ in range(r.randrange(1, 4)))
                return f'append(mut out, "{text}")'
            return r.choice([
                'out = "{out}{len(out)}"', 'out = ""', 'if len(out) > 9 { out = "{len(out)}" }', 'append(mut out, "{len(out)}")', 
                'if out == "" { append(mut out, "none") }', f'hand("{piece()}", fn[mut out](s: str) {{ append(mut out, s) }})'])
        steps = [step() for _ in range(r.randrange(1, 4))]
        if r.random() < .3:
            steps.insert(r.randrange(len(steps) + 1), "if x.n % 3 == 1 { return }")
        if self.stops:
            steps.insert(r.randrange(len(steps) + 1), r.choice(['append(mut out, "{10 / (x.n - 2)}")', "assert x.n != 3"]))
        return "\n".join("    " + s for s in steps)

    def text_in(self, changed=False):
        return self.r.choice([t for t in self.texts if not changed or t != "b"])

    def number(self):
        r = self.r
        k = r.randrange(16)
        if k < 3:
            return r.choice(["n", "i", "m", "r.n", str(r.randrange(200))])
        if k == 3:
            return f"len({self.text_in()})"
        if k == 4:
            return "bump(mut m)"
        if k == 5:
            return f"{r.choice(['change', 'change', 'renew'])}(mut {self.text_in(True)})"
        if k == 6:
            return f"eaten(copy {self.text_in()})"
        if k == 7:
            return r.choice(["turn(mut p)", "drop_all(mut r.tags)", "drop_all(mut v)" if self.stops else "len(v)"])
        if k == 8:
            return f"try risky({r.choice(['n', 'm', 'i', '3'])})"
        if k in (9, 10):
            return f"risky({r.choice(['n', 'm', 'i', '4'])}) catch _ {{ {r.choice(['7', 'return len(s)', *(['break', 'continue'] if self.loop else []), 'fail odd(m)'])} }}"
        if k == 11 and self.waits:
            return r.choice(["try await later(n)", "try await later(3)", "await later(m) catch _ { 5 }"])
        if k == 12 and self.stops:
            return r.choice(["10 / (n - 3)", "9223372036854775806 + n", "same(l, w.limb)"])
        return "m +% 1"

    def piece(self):
        r, k = self.r, self.r.randrange(26)
        if k < 5:
            return "{" + self.text_in() + "}"
        if k < 7:
            return "{" + r.choice(["r", "v", "r.tags", "o", "p", "p.at", "p.x", "true", "1.5", "len(v) > 1"]) + "}"
        if k == 7:
            return "{front(" + self.text_in() + ")}"
        if k == 8:
            return "{twice(" + self.text_in() + ")}"
        if k == 9:
            return "{if m % 2 == 0 { " + self.text_in() + " } else { " + self.text_in() + " }}"
        if k == 10:
            return "{twice(\"<{" + self.number() + "}{" + self.text_in() + "}>\")}"
        if k == 11 and self.waits:
            return "{await word_of(m)}"
        if k < 14:
            return r.choice(["", "-", ": ", "a piece of more than sixteen bytes", "é"])
        if k == 20:
            return "{" + r.choice(["say(m)", "say(n)", "grown(mut l)", "len(l.more)", f"len(told({r.choice(['l', 'w', 'l.leaf'])}))"]) + "}"
        if k > 20:
            shown = ["l", "l.leaf", "l.more", "l.next", "w", "w.last", "[copy l.leaf]", "some(copy l)", "told(w)", f"leaf_of({self.text_in()}, m % 5)"]
            return "{" + r.choice(shown) + "}"
        return "{" + self.number() + "}"

    def joined(self):
        return '"' + "".join(self.piece() for _ in range(self.r.randrange(1, 6))) + '"'

    def add(self, place):
        return f"append(mut {place}, {self.joined()})"

    def step(self, pad, deep=0):
        r, k = self.r, self.r.randrange(12)
        show = f'{pad}term.print("  {{s}}|{{a}}|{{r}}|{{v}}|{{p}}|{{m}}")'
        cut = "\n".join(f'{pad}if len({t}) > 200 {{ {t} = "cut" }}' for t in ("s", "a", "r.name", "v[0]"))
        if k == 0 and deep < 2:
            before, self.loop, self.names = self.loop, True, self.names + 1
            name = f"k{self.names}"
            inside = self.step(pad + "    ", deep + 1)
            self.loop = before
            return f"{pad}for {name} in 0..{r.randrange(1, 4)} {{\n{inside}\n{pad}}}"
        if k == 1 and deep < 2:
            return f"{pad}if m % 2 == {r.randrange(2)} {{\n{self.step(pad + '    ', deep + 1)}\n{pad}}}"
        if k == 2:
            self.names += 1
            x, texts = f"x{self.names}", self.texts
            self.texts = ["s", "a", "b", x, x]
            line = f"{pad}with mut {x} = {r.choice([f'opened(mut r) {{ {self.add(x)} }}', f'first(mut v) {{ {self.add(x)} }} else {{ }}'])}"
            self.texts = texts
            return f"{line}\n{cut}\n{show}"
        if k == 3 and self.waits:
            return f"""{pad}try await nursery both {{
{pad}    spawn(both, fn[mut a]() {{ append(mut a, "{{n}}{{try await later({r.choice(['n', '3'])})}}{{await word_of(n)}}{{len(a)}}{{a}}") }})
{pad}    for k in 0..2 {{ append(mut s, "{{k}}{{try await later(3)}}{{s}}{{b}}") }}
{pad}}}\n{cut}\n{show}"""
        if k == 4:
            return f"{pad}{r.choice(['s', 'a', 'r.name'])} = {self.joined()}\n{cut}\n{show}"
        if k == 6:
            return f"{pad}term.print({self.joined()})\n{cut}\n{show}"
        if k == 5:
            return f"{pad}let y{pad.count(' ')}{r.randrange(10**6)} = {{\n{pad}    let c = \"c{{s}}\"\n{pad}    {self.add('a')}\n{pad}    append(mut s, \"{{c}}{{eaten(move c)}}\")\n{pad}    1\n{pad}}}\n{cut}\n{show}"
        return f"{pad}{self.add(self.text_in(True) if r.random() < .5 else 's')}\n{cut}\n{show}"

    def function(self, k):
        self.texts, self.loop = TEXTS, False
        steps = "\n".join(self.step("    ") for _ in range(self.r.randrange(2, 7)))
        return f"""fn f{k}(n: i64) -> i64 fails wrong needs {{ suspend, io.clock, io.term, alloc }} {{
    var s = {self.r.choice(['""', '"s"', '"text {n} that is on the heap"'])}
    var a = "a{{n}}"
    let b = "b{{n}}"
    var r = rec(name: "name", n: n, tags: collect(words("t u")))
    var v = collect(words("v{{n}} w x y"))
    var p = spot(x: n, at: [1, 2])
    var l = limb_of(b, n)
    let w = wood(limb: limb_of(a, n + 1), last: some(leaf_of(b, n)))
    let o = if n > 1 {{ some(copy b) }} else {{ none }}
    var m = n
    let i = n % 3
    defer term.print("  d {{s}}|{{a}}|{{r}}|{{v}}|{{m}}")
    errdefer term.print("  e {{s}}|{{a}}|{{r}}|{{v}}|{{m}}")
{steps}
    append(mut s, "{{o}}{{p}}")
    m +% len(s)
}}
"""
