"""Random programs for `fuzz.py` that hand functions that wait to each other: closures, names, pointers and what several
tasks call at once. Each signature says `alloc` or does not. The checker refuses those that promise too much. In the others
a compiled program stops when a call that waits takes its frame from the heap and no signature said so."""
import random

HEAD = """import clock
import term

fn nap(x: i64) needs { suspend, io } {
    await clock.sleep(ms(x))
    term.print("nap")
}
fn rest(x: i64) needs { suspend, io, alloc } { await clock.sleep(ms(x % 3)) }
fn both(f: fn(i64), g: fn(i64)) needs { await f, await g } {
    await f(1)
    await g(2)
}
iter fn some_of(f: fn(i64)) -> i64 needs { await f } {
    for i in 0..2 {
        await f(i)
        yield i
    }
}

"""


# What a function value needs: `alloc` too, not that, or what only the caller knows.
MORE, LESS, OPEN = "needs { suspend, io, alloc }", "needs { suspend, io }", ""


class Program:
    """It keeps to the rules for effects, so that a refusal is nearly always about where a frame lies."""

    def __init__(self, seed):
        self.r, self.count = random.Random(seed), 0
        # How often a signature says `alloc`, and what the functions need that are given to functions that are given.
        self.often = self.r.choice([0.3, 0.6, 0.9])
        self.given = self.needs()
        self.made = []
        text = "".join(self.function() for _ in range(self.r.randrange(1, 4)))
        lines = self.block([], MORE, 3, 1)
        self.text = HEAD + text + "fn main() needs { suspend, io, alloc } {\n" + "\n".join(lines) + "\n}\n"

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def needs(self):
        return MORE if self.r.random() < self.often else LESS

    def type(self, kind, needs):
        return f"fn({'i64' if kind == 'plain' else 'fn(i64) ' + self.given}) {needs}"

    def function(self):
        """One that is given functions, some of an open type, and that may call those before it."""
        seen = []
        for _ in range(self.r.randrange(1, 4)):
            kind = self.r.choice(["plain", "plain", "taking"])
            seen.append((self.name("f"), kind, OPEN if kind == "plain" and self.r.random() < 0.3 else self.needs()))
        needs = self.needs()
        body = self.block(seen, needs, 2, 1)
        name = self.name("go")
        self.made.append((name, [(kind, needs) for _, kind, needs in seen], needs))
        params = ", ".join(f"{x}: {self.type(kind, needs)}" for x, kind, needs in seen)
        names = "".join(f", await {x}" for x, _, needs in seen if needs == OPEN)
        return f"fn {name}({params}) {needs[:-2]}{names} }} {{\n" + "\n".join(body) + "\n}\n\n"

    def value(self, seen, kind, needs, may, depth):
        """A function of this kind for one that allows `needs`, where the code around it has `may`."""
        within = may if needs == OPEN else needs
        known = [x for x, k, n in seen if k == kind and (n in (LESS, within) or n == OPEN == needs)]
        roll = self.r.random()
        if known and roll < 0.6:
            return self.r.choice(known)
        if kind == "plain" and roll < 0.7:
            return "rest" if within == MORE and self.r.random() < 0.5 else "nap"
        if roll < 0.75 and depth < 3:
            return f"if true {{ {self.value(seen, kind, needs, may, depth + 1)} }} else {{ {self.value(seen, kind, needs, may, depth + 1)} }}"
        x = self.name("x")
        inner = [s for s in seen if needs == OPEN or s[2] != OPEN] + ([(x, "plain", self.given)] if kind == "taking" else [])
        body = "\n".join(self.block(inner, within, 1, depth + 1)) if depth < 4 else "await nap(1)"
        return f"fn({x}: {'i64' if kind == 'plain' else 'fn(i64) ' + self.given}) {{\n{body}\n}}"

    def call(self, seen, may, depth):
        roll = self.r.random()
        value = lambda kind, needs: self.value(seen, kind, needs, may, depth)
        known = [s for s in seen if s[2] != MORE or may == MORE]
        if known and roll < 0.5:
            x, kind, _ = self.r.choice(known)
            return f"await {x}({'1' if kind == 'plain' else value('plain', self.given)})"
        made = [m for m in self.made if m[2] == LESS or may == MORE]
        if made and roll < 0.8:
            name, kinds, _ = self.r.choice(made)
            return f"await {name}({', '.join(value(kind, needs) for kind, needs in kinds)})"
        if roll < 0.9:
            return f"await both({value('plain', OPEN)}, {value('plain', OPEN)})"
        return f"for {self.name('_i')} in await some_of({value('plain', OPEN)}) {{\n{self.call(seen, may, depth + 1) if depth < 3 else 'await nap(1)'}\n}}"

    def block(self, seen, may, size, depth):
        seen, out = list(seen), []
        for _ in range(self.r.randrange(1, size + 1)):
            roll = self.r.random()
            if roll < 0.15:
                kind, needs = self.r.choice(["plain", "taking"]), may
                value, x = self.value(seen, kind, needs, may, depth), self.name("g")
                out.append(f"let {x}: {self.type(kind, needs)} = {value}")
                seen.append((x, kind, needs))
            elif may == MORE and roll < 0.2:
                p = self.name("p")
                out += [f"let {p} = nap", f"await both({p}, {self.value(seen, 'plain', OPEN, may, depth)})"]
            elif may == MORE and depth < 3 and roll < 0.55:
                n = self.name("n")
                spawns = [f"spawn({n}, fn() {{\n{self.call(seen, may, depth + 1)}\n}})" for _ in range(self.r.randrange(1, 3))]
                out += [f"await nursery {n} {{", *spawns, self.call(seen, may, depth + 1), "}"]
            else:
                out.append(self.call(seen, may, depth))
        # One that never waits takes no `await`.
        return out + ["await nap(1)"] * out[-1].startswith("let ")
