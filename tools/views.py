"""Programs for `holes.py` that put views into what is built of them: `catch`, the `ok` that a caught view or a written
type gives its type, lists, and branches between these. One text is then changed while the value is still there. That is
refused exactly when the value holds that text, so a value that holds too little is an accepted program that reads what
was freed.

Some change an argument of a call by a later one instead, which is refused exactly when the argument is lent."""
import random

TEXTS = 3
DEPTH = 3
# What a call may be given and a later argument change: the type of the parameter, how it is made and lent, the change,
# what reads it, and whether it is lent, which no copy is.
ARGUMENTS = [
    ("i64", "5", "x", "x += 1", "a", False),
    ("small", "small(n: 5)", "x", "x.n += 1", "a.n", False),
    ("array[i64, 2]", "[5, 6]", "x", "x[0] += 1", "a[0]", True),
    ("large", "large(at: [5, 6])", "x", "x.at[0] += 1", "a.at[0]", True),
    ("string", '"a text {5}"', "x", 'for i in 0..50 {{ append(mut x, "more and more {{i}}") }}', "len(a)", True),
    ("str", '"a text {5}"', "x", 'for i in 0..50 {{ append(mut x, "more and more {{i}}") }}', "len(a)", True),
    ("str", '"a text {5}"', "x[2..]", 'for i in 0..50 {{ append(mut x, "more and more {{i}}") }}', "len(a)", True),
    ("vec[i64]", "vec.new[i64]()", "x", "for i in 0..50 {{ push(mut x, i) }}", "len(a)", True),
    ("mut vec[i64]", "vec.new[i64]()", "mut x", "for i in 0..50 {{ push(mut x, i) }}", "len(a)", True),
]
# The type as it is written, by the kind.
WRITTEN = {"str": "str", "result": "result[str, err]"}


def written(kind):
    return WRITTEN[kind] if isinstance(kind, str) else f"array[{written(kind[1])}, 2]"


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.sources = set()
        self.count = 0
        if self.r.random() < 0.25:
            self.argument()
            return
        kind = self.r.choice(["result", ("list", "result"), ("list", "str"), ("list", ("list", "result"))])
        typed = self.r.random() < 0.3
        value = self.value(kind, DEPTH, typed)
        changed = self.r.randrange(TEXTS)
        self.pries = changed in self.sources
        texts = [f'    var t{i} = "a text that is long enough for the heap {i}"' for i in range(TEXTS)]
        self.text = "\n".join([
            "import term",
            "type err = enum { bad }",
            "fn view_of(s: str) -> str from s fails err { s }",
            "fn main() needs { io.term, alloc } {",
            *texts,
            "    var n = 0",
            f"    for round in 0..2 {{",
            f"        let v{': ' + written(kind) if typed else ''} = {value}",
            f'        for i in 0..50 {{ append(mut t{changed}, "more and more {{i}}") }}',
            *("        " + line for line in self.read(kind, "v")),
            "    }",
            '    term.print("{n}")',
            "}",
            "",
        ])

    def argument(self):
        ty, made, lent, change, read, self.pries = self.r.choice(ARGUMENTS)
        self.text = "\n".join([
            "import term",
            "type small = copy struct { n: i64 }",
            "type large = copy struct { at: array[i64, 2] }",
            f"fn changed(x: mut {'string' if ty == 'str' else ty.removeprefix('mut ')}) -> i64 needs {{ alloc }} {{",
            "    " + change.format(),
            "    0",
            "}",
            f"fn taken(a: {ty}, n: i64) -> i64 {{ {read} + n }}",
            "fn main() needs { io.term, alloc } {",
            f"    var x = {made}",
            f'    term.print("{{taken({lent}, changed(mut x))}}")',
            "}",
            "",
        ])

    def name(self):
        self.count += 1
        return f"w{self.count}"

    def value(self, kind, depth, typed):
        """An expression of `kind`. Without `typed` it has to say its type itself, which an `ok` alone does not."""
        if depth and self.r.random() < 0.4:
            way = self.r.randrange(3)
            # A `let` has no type from around it.
            first, second = self.value(kind, depth - 1, typed and way < 2), self.value(kind, depth - 1, True)
            if way == 0:
                return f"if round == 0 {{ {first} }} else {{ {second} }}"
            if way == 1:
                return f"match round {{ 0 => {first}, _ => {second} }}"
            name = self.name()
            return f"{{\n            let {name} = {first}\n            if round == 1 {{ {name} }} else {{ {second} }}\n        }}"
        if kind == "str":
            if self.r.random() < 0.2:
                return '"lasting"[0..]'
            i = self.r.randrange(TEXTS)
            self.sources.add(i)
            return self.r.choice([f"t{i}[0..]", f"t{i}[2..9]"])
        if kind == "result":
            inner = self.value("str", max(depth - 1, 0), True)
            return f"ok({inner})" if typed and self.r.random() < 0.6 else f"catch view_of({inner})"
        return f"[{self.value(kind[1], max(depth - 1, 0), typed)}, {self.value(kind[1], max(depth - 1, 0), True)}]"

    def read(self, kind, place):
        if kind == "str":
            return [f"n += len({place})"]
        if kind == "result":
            name = self.name()
            return [f"match {place} {{", f"    ok({name}) => {{ n += len({name}) }},", "    err(_) => { },", "}"]
        return [line for i in range(2) for line in self.read(kind[1], f"{place}[{i}]")]
