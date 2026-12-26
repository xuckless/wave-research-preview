"""Loops over numbers whose sums and indexes sit at the edge: fuzz.py runs each one with and without a trap in it. The
emitter writes such a loop twice (src/emit/quick.rs), so what counts is where a trap comes, what it says, and what a loop
without one leaves behind.

And loops that fill lists, which get the room for that in front (src/emit/room.rs): each list must hold what it would if it
grew one by one, whatever else a round does.
"""
import random

INTS = {"i8": (-2**7, 2**7 - 1), "i16": (-2**15, 2**15 - 1), "i32": (-2**31, 2**31 - 1), "i64": (-2**63, 2**63 - 1),
        "u8": (0, 2**8 - 1), "u16": (0, 2**16 - 1), "u32": (0, 2**32 - 1), "u64": (0, 2**64 - 1)}
# About a block of 1,024.
SIZES = [0, 1, 2, 5, 40, 1023, 1024, 1025, 1500, 2048, 2100]


class Program:
    """Five loops, of which the argument picks one."""
    def __init__(self, seed):
        self.r = random.Random(seed)
        loops = [self.loop(i) for i in range(5)]
        picks = "\n".join(f"    {'else if' if i else 'if'} n % 5 == {i} {{ run{i}() }}" for i in range(4))
        self.text = "import term\n" + "".join(loops) + f"""fn main(args: vec[string]) needs {{ alloc, io.term }} {{
    let n = with t = parse_i64(args[1]) {{ match t {{ some(x) => if x == 7 {{ 4 }} else {{ x }}, none => 0 }} }}
{picks.replace(chr(10) + '    else', ' else')} else {{ run4() }}
}}
"""

    def number(self, lo, hi):
        n = self.r.choice([0, 1, 2, 3, 3, 7, hi, hi - 1, hi // 2, lo, lo + 1, lo // 2])
        return max(lo, min(hi, n))

    def index(self):
        return self.r.choice(["i", "i", "i", "i + k", "i - k", "k - i", "i * 2", "i * k + 1", "i * (k - i)", "at", "len(c) - 1 - i", "(i + k) - k"])

    def right(self, d):
        """The same, or a number written out, which takes its type from what stands before it."""
        return self.shown(self.number(0, 9)) if self.r.random() < .3 else self.value(d)

    def value(self, d=2):
        """Something of the type of the lists."""
        r, t = self.r, self.ty
        k = r.randrange(11) if d else r.randrange(4)
        if k < 2:
            return "x"
        if k < 4:
            return f"{r.choice('aabc')}[{self.index()}]" if self.over == "range" else "e"
        if k == 4 and self.said:
            return "part"
        if k == 5:
            return f"(if {self.choice(d - 1)} {{ {self.value(d - 1)} }} else {{ {self.value(d - 1)} }})"
        if k == 6 and t != "f64":
            return f"{r.choice(['min', 'max'])}({self.value(d - 1)}, {self.right(d - 1)})"
        if k == 7 and t != "f64":
            return f"({self.value(d - 1)} {r.choice(['/ 3', '% 5', '>> 1', '<< 2', '& 6'])})"
        if k == 8 and t != "f64":
            return f"({self.value(d - 1)} {r.choice(['^', '|', '+%', '-%', '*%'])} {self.right(d - 1)})"
        return f"({self.value(d - 1)} {r.choice('++-*')} {self.right(d - 1)})"

    def choice(self, d=1):
        r = self.r
        one = f"{self.value(d)} {r.choice(['<', '>', '==', '!=', '<='])} {self.right(d)}"
        return f"({one} {r.choice(['and', 'or'])} not ({self.value(0)} < x))" if r.random() < .2 else one

    def step(self):
        r, k = self.r, self.r.randrange(9)
        if k < 3:
            return f"c[{self.index() if self.over == 'range' else 'k'}] {r.choice(['=', '=', '=', '+='])} {self.value()}"
        if k == 3:
            return f"count {r.choice(['+=', '-='])} {r.choice(['1', '1', '3', '4503599627370496', '4503599627370497', '1152921504606846976'])}"
        if k == 4 and self.ty == "i64":
            return f"count {r.choice(['+=', '-='])} {self.value(1)}"
        if k == 4 and self.ty not in ("u64", "f64"):
            return f"count += i64({self.value(1)})"
        if k == 5:
            return f"last {r.choice(['=', '+=', '*=']) if self.ty == 'f64' else '='} {self.value(1)}"
        if k == 6 and self.ty != "f64":
            return f"last = last {r.choice(['^', '+%', '|'])} {self.value(1)}"
        if k == 7 and self.over == "range":
            at = self.index()
            return f"c[{r.choice([at, 'i', 'i + 1'])}] {r.choice(['=', '+='])} c[{r.choice([at, 'i', 'i - 1', 'i - 2', 'i + 1'])}] {r.choice('+-*')} {self.right(1)}"
        return f"if {self.choice()} {{ {self.step()} }}" + (f" else {{ {self.step()} }}" if r.random() < .4 else "")

    def loop(self, i):
        r = self.r
        self.ty, self.over, self.said = t, over, _ = r.choice([*INTS, "i32", "u8", "f64"]), r.choice(["range", "range", "list"]), False
        lo, hi = INTS.get(t, (-8, 8))
        size, k = r.choice(SIZES), r.choice([0, 1, 1, 2, 3, -1, 2**62])
        lines = [f"let at = {r.choice(['i', 'i + 1', 'i * 2 - i', 'k'])}"] if over == "range" else []
        if r.random() < .5:
            lines.append(f"let part = {self.value().replace('[at]', '[i]')}")
            self.said = True
        lines += [self.step() for _ in range(r.randrange(1, 4))]
        ends = [r.choice(["0", "0", "0", "k", "1", "-1"]), r.choice(["len(a)", "len(a)", "len(c)", "len(a) - k", "len(a) + 1", str(size // 2)])]
        head = f"for i in {ends[0]}..{ends[1]}" if over == "range" else f"for e in a"
        if over == "range" and r.random() < .5:
            step = r.choice(["1", "1", "1", "2", "7", "1000", "4611686018427387904", *(["k"] if k > 0 else [])])
            head, after = f"var i = {ends[0]}\n    while i {r.choice(['<', '<', '<='])} {ends[1]}", [f"i += {step}"]
        else:
            after = []
        count = r.choice([0, 0, 5, 2**62 - 1, 2**63 - 1 - r.choice([0, 1, 700, 1024, 3000]), -2**63 + 9])
        lists = "".join(f"""    var {name} = vec.new[{t}]()
    for i in 0..{max(0, size + r.choice([0, 0, 0, 0, 1, 2, -1, size]))} {{ push(mut {name}, if i == {r.randrange(size + 1)} {{ {self.shown(self.number(lo, hi))} }} else {{ {'f64(i % 5)' if t == 'f64' else f'trunc[{t}](i % {r.choice([2, 5, 90])})'} }}) }}
""" for name in "abc")
        body = "\n".join("        " + l for l in lines + after)
        return f"""fn loop{i}(c: mut slice[{t}], a: slice[{t}], b: slice[{t}], x: {t}, k: i64, total: mut i64) -> {t} needs {{}} {{
    var count = total
    var last: {t} = x
    {head} {{
{body}
    }}
    total = count{" +% i" if after else ""}
    last
}}
fn run{i}() needs {{ alloc, io.term }} {{
{lists}    var total: i64 = {count}
    let last = loop{i}(mut c, a, b, {self.shown(self.number(lo, hi))}, {k}, mut total)
    term.print("{{last}} {{total}} {{c}}")
}}
"""

    def shown(self, n):
        return f"{n}.0" if self.ty == "f64" and abs(n) < 100 else str(n)


class Fills:
    """Loops in loops that push to lists of their own, of a struct and of the caller, and do other things with them."""
    LISTS = {"v0": "i64", "v1": "i64", "v2": "string", "v3": "u8", "s.a": "i64", "s.b": "string", "s.below.c": "part", "s.below.d": "i64", "out": "i64"}

    def __init__(self, seed):
        self.r, self.names = random.Random(seed), 0
        fills = "".join(f"""fn fill{i}(n: i64, s: mut sheet, out: mut vec[i64]) -> i64 needs {{ alloc }} {{
    var v0: vec[i64] = [{', '.join('5' * self.r.randrange(4))}]
    var v1 = vec.new[i64]()
    var v2 = vec.new[string]()
    var v3 = vec.new[u8]()
    var sum = 0
{self.block(1, ['n'])}
    append(mut s.a, v0)
    append(mut s.below.d, v1)
    sum += len(v3) + len(v2)
    for t in v2 {{ push(mut s.b, copy t) }}
    for x in v3 {{ sum = (sum *% 31) +% i64(x) }}
    sum
}}
""" for i in range(3))
        calls = "\n".join(f'    term.print("{{fill{i}(n, mut s, mut out)}} {{len(out)}} {{out[0..min(len(out), 30)]}}")' for i in range(3))
        self.text = f"""import term

type part = struct {{ n: i64, t: string }} derives show
type under = struct {{ c: vec[part], d: vec[i64] }}
type sheet = struct {{ a: vec[i64], b: vec[string], below: under }}

fn more(v: mut vec[i64], x: i64) needs {{ alloc }} {{ for i in 0..x & 3 {{ push(mut v, i) }} }}

{fills}
fn main(args: vec[string]) needs {{ alloc, io.term }} {{
    let n = unwrap_or(parse_i64(args[1]), 0) & 15
    var s = sheet(a: [], b: [], below: under(c: [], d: []))
    var out: vec[i64] = [1]
{calls}
    term.print("{{len(s.a)}} {{len(s.b)}} {{len(s.below.c)}} {{len(s.below.d)}}")
    for v in [copy s.a, copy s.below.d] {{ term.print("{{v[0..min(len(v), 50)]}} {{v[max(len(v) - 50, 0)..len(v)]}}") }}
    term.print("{{s.b[0..min(len(s.b), 50)]}} {{s.below.c[0..min(len(s.below.c), 50)]}}")
}}
"""

    def number(self, known):
        r = self.r
        return r.choice([*known, *known, str(r.randrange(9)), f"({r.choice(known)} & {r.choice([1, 3, 7])})", f"len({r.choice(list(self.LISTS))})"])

    def push(self, known, to=None):
        to = to or self.r.choice(list(self.LISTS))
        n = self.number([k for k in known])
        return f"push(mut {to}, " + {"i64": n, "u8": f"u8({n} & 127)", "string": f'"t{{{n}}}"', "part": f'part(n: {n}, t: "p")'}[self.LISTS[to]].replace(f"len({to})", "sum") + ")"

    def loop(self, depth, known):
        r = self.r
        self.names += 1
        i, low = f"at{self.names}", r.choice(["0", "0", "0", "1", "-3", "n"])
        head, first = f"for {i} in {low}..{r.choice(['n', 'n', '4', '5', '9', '17', '2', known[-1], 'len(v0) & 15'])}", []
        if r.random() < .15:
            ty = r.choice(["u8", "i8", "u64", "i64"])
            hi = {"u8": 255, "i8": 127, "u64": 2**64 - 1, "i64": 2**63 - 1}[ty]
            head, first = f"for {i}x in {ty}({hi - r.choice([0, 1, 4, 9])})..{hi}", [f"let {i} = i64({i}x & 15)"]
        elif r.random() < .15:
            head = f"for {i} in [3, 1, 4, 1, 5]"
        inside = "\n".join(["    " * (depth + 1) + f for f in first] + [self.block(depth + 1, [*known, i])])
        return f"{head} {{\n{inside}\n{'    ' * depth}}}"

    def block(self, depth, known):
        r, lines = self.r, []
        # Often one list alone, as in most programs.
        few = r.sample(list(self.LISTS), r.choice([1, 1, 2, 3]))
        for _ in range(r.randrange(1, 5)):
            k, to = r.randrange(16), r.choice(few)
            if depth < 4 and (k < 3 or depth == 1):
                lines.append(self.loop(depth, known))
            elif k < 10:
                lines.append(self.push(known, to))
            elif k == 10:
                a, b = (self.push(known, r.choice([to, to, *few])) for _ in range(2))
                lines.append(f"if {self.number(known)} % 3 {r.choice(['==', '<'])} 1 {{ {a} }}" + (f" else {{ {b} }}" if r.random() < .7 else ""))
            elif k == 11:
                a, b = (self.push(known, r.choice([to, to, *few])) for _ in range(2))
                lines.append(f"match {self.number(known)} & 3 {{ 0 => {{ {a} }}, 1 | 2 => {{ {b} }}, _ => {{ {r.choice([a, b, 'sum += 1'])} }} }}")
            elif k == 12:
                lines.append(r.choice([f"clear(mut {to})", f"if len({to}) > {r.choice([0, 3, 8])} {{ _ = pop(mut {to}) }}", f"sum += len({to})",
                                       "more(mut v0, sum)", "v1 = vec.new[i64]()", "v0 = replace(mut v1, replace(mut s.a, vec.new[i64]()))", "s.a = replace(mut out, [7])"]))
            elif k == 13:
                lines.append(f"sum = (sum *% 7) +% {self.number(known)}")
            elif k == 14 and depth > 1:
                lines.append(f"if {self.number(known)} == {r.randrange(12)} {{ {r.choice(['break', 'continue', 'return sum'])} }}")
            elif k == 15 and r.random() < .3:
                lines.append(f"assert {self.number(known)} != {r.choice([6, 8, 11, 16])}")
        return "\n".join("    " * depth + l for l in lines or [self.push(known)])
