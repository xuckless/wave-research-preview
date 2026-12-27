"""Programs for `holes.py` that put views into what is built of them: `catch`, the `ok` that a caught view gives its type,
lists, and branches between these. One text is then changed while the value is still there. That is refused exactly when
the value holds that text, so a value that holds too little is an accepted program that reads what was freed."""
import random

TEXTS = 3
DEPTH = 3


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.sources = set()
        self.count = 0
        kind = self.r.choice(["result", ("list", "result"), ("list", "str"), ("list", ("list", "result"))])
        value = self.value(kind, DEPTH, False)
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
            f"        let v = {value}",
            f'        for i in 0..50 {{ append(mut t{changed}, "more and more {{i}}") }}',
            *("        " + line for line in self.read(kind, "v")),
            "    }",
            '    term.print("{n}")',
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
