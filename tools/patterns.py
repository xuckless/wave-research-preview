"""Programs that change what was matched inside the arm, for `holes.py`, and check what the names of the pattern say.

A value is held in an arm only if a name there refers to it, so the generator knows what each program is worth. An
honest one changes a value only where no name refers to it: it must be accepted, and each name must still say what was
there when the arm began, interpreted and compiled. A program that pries changes it under a name that does refer, and
must be refused.
"""
import random

LIBRARY = """
import clock
type cells = copy struct { at: array[i64, 3] }
type small = copy struct { n: i64, m: i64 }
type mark = enum { blank, count(i64), flag(bool), spot(small), words(string), row(cells), two(i64, string), both(i64, i64), nest(option[i64], i64) }
type key = id
type shelf = struct { at: mark, list: vec[mark], boxed: box[mark], maybe: option[mark], kept: store[key, mark], word: string, code: i64 }

fn new_shelf() -> shelf needs { alloc } { shelf(at: blank, list: [], boxed: box blank, maybe: none, kept: store.new(), word: "word", code: 0) }
fn at_of(s: shelf) -> mark from s.at needs {} { s.at }
"""

# The value of a variant made with the number `#`, and the patterns that take it: what each name then says, and which of
# the names refer to the value. A name that is a copy holds nothing.
SHAPES = [
    ("count(#)", [("count(n)", ["n == #"], []), ("count(_)", [], []), ("count(#)", [], []), ("count(n) | both(n, _)", ["n == #"], [])]),
    ("flag(true)", [("flag(b)", ["b"], []), ("flag(true)", [], [])]),
    ("spot(small(n: #, m: 7))", [("spot(p)", ["p.n == #", "p.m == 7"], [])]),
    ('words("w #")', [("words(w)", ['w == "w #"'], ["w"]), ("words(_)", [], []), ('words("w #")', [], [])]),
    ("row(cells(at: [1, #, 3]))", [("row(c)", ["c.at[1] == #"], ["c"]), ("row(_)", [], [])]),
    ('two(#, "t #")', [("two(n, w)", ["n == #", 'w == "t #"'], ["w"]), ("two(n, _)", ["n == #"], []), ("two(_, w)", ['w == "t #"'], ["w"]), ("two(#, _)", [], [])]),
    ("both(#, 8)", [("both(a, b)", ["a == #", "b == 8"], []), ("both(#, b)", ["b == 8"], [])]),
    ("nest(some(#), 9)", [("nest(some(a), b)", ["a == #", "b == 9"], []), ("nest(_, b)", ["b == 9"], []), ("nest(some(_), _)", [], [])]),
]

# What can be matched: how it is written, what puts the value `@` there, the pattern around that of the value, whether
# `match mut` can reach it, and the changes that reach what was matched.
ANEW = ["@ = new_shelf()", "clear(mut @)"]
SUBJECTS = [
    ("s.at", "s.at = @", "{}", True, ["s.at = blank", "s.at = count(999)", 's.at = words("zzz")']),
    ("s.list[0]", "s.list = [@]", "{}", True, ["s.list = []", "for _ in 0..40 { push(mut s.list, blank) }", 's.list = [words("zzz")]', "s.list[0] = blank"]),
    ("s.boxed", "s.boxed = box @", "{}", True, ["s.boxed = box blank", 's.boxed = box words("zzz")']),
    ("s.maybe", "s.maybe = some(@)", "some({})", True, ["s.maybe = none", "s.maybe = some(count(999))"]),
    ("s.kept[first]", "let first = add(mut s.kept, @)", "{}", True, ["for _ in 0..40 { _ = add(mut s.kept, blank) }", "s.kept[first] = blank"]),
    ("at_of(s)", "s.at = @", "{}", False, ["s.at = blank", 's.at = words("zzz")']),
]


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.lines, self.count, self.pries = [], 0, False
        # At most one place of a program does what is refused, so that nothing else can be why.
        may_pry = self.r.random() < 0.4
        functions, calls = [], []
        for i in range(self.r.randrange(2, 9)):
            self.lines, self.pauses = [], self.r.random() < 0.3
            self.scenario(may_pry and not self.pries)
            needs = "alloc, suspend, io.clock" if self.pauses else "alloc"
            functions.append("\n".join([f"fn case{i}() needs {{ {needs} }} {{", "    var s = new_shelf()", *self.lines, "}"]))
            calls.append(f"    {'await ' * self.pauses}case{i}()")
        clear = 'fn clear(s: mut shelf) needs { alloc } {\n    s = new_shelf()\n}'
        main = "\n".join(["fn main() needs { alloc, suspend, io.clock } {", *calls, "}"])
        self.text = "\n".join([LIBRARY, clear, *functions, main]) + "\n"

    def put(self, text, depth=1):
        self.lines.append("    " * depth + text)

    def change(self, changes, subject):
        line = self.r.choice(changes + (ANEW if subject != "at_of(s)" else []))
        return line.replace("@", "s")

    def scenario(self, may_pry):
        r = self.r
        subject, setup, around, has_mut, changes = r.choice(SUBJECTS)
        number = r.randrange(100, 999)
        value, patterns = r.choice(SHAPES)
        pattern, says, refers = r.choice(patterns)
        value, pattern, says = value.replace("#", str(number)), " | ".join(around.format(p) for p in pattern.replace("#", str(number)).split(" | ")), [a.replace("#", str(number)) for a in says]
        mode = r.choice(["", "", "", "mut "]) if has_mut else ""
        # With `match mut` every name refers.
        if mode and says:
            refers = says
        # An `if` asks one pattern.
        form = r.choice(["match", "value"] + (["if", "if"] if " | " not in pattern else []))
        self.put(setup.replace("@", value))
        pry = bool(refers) and may_pry and r.random() < 0.6
        self.pries |= pry
        # Under a name that refers only an honest program leaves the value alone. Elsewhere it changes what it likes.
        arm = [] if refers and not pry else [self.change(changes, subject) for _ in range(r.randrange(1, 3))]
        if pry:
            arm = [self.change(changes, subject)]
        # A second change may not go through what the first one took away.
        arm = arm[:1] + [line for line in arm[1:] if "s.kept[first]" not in line and "s.list[0]" not in line]
        if self.pauses and r.random() < 0.7:
            arm.append("await clock.sleep(ms(1))")
        checks = [f"assert {a}" for a in says]
        if form == "value" and says and not refers:
            self.put(f"let got = match {mode}{subject} {{")
            self.put(f"{pattern} => {{", 2)
            for line in arm + checks + ["true"]:
                self.put(line, 3)
            self.put("},", 2)
            self.put("_ => false,", 2)
            self.put("}")
            self.put("assert got")
            return
        ran = f"ran{self.count}"
        self.count += 1
        self.put(f"var {ran} = false")
        # What follows `else`, or stands in an arm with `_`, holds nothing.
        other = [self.change(changes, subject) for _ in range(r.randrange(2))]
        if form == "if":
            self.put(f"if {mode}{subject} is {pattern} {{")
            for line in arm + checks + [f"{ran} = true"]:
                self.put(line, 2)
            if other:
                self.put("} else {")
                for line in other:
                    self.put(line, 2)
            self.put("}")
        else:
            self.put(f"match {mode}{subject} {{")
            self.put(f"{pattern} => {{", 2)
            for line in arm + checks + [f"{ran} = true"]:
                self.put(line, 3)
            self.put("},", 2)
            self.put("_ => {", 2)
            for line in other:
                self.put(line, 3)
            self.put("},", 2)
            self.put("}")
        self.put(f"assert {ran}")
