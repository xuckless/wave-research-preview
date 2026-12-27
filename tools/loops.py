"""Loops at the ends of each width of number, for fuzz.py. The emitter tells Clang of a number that keeps behind such a
loop (`behind` in src/emit.rs), and writes a loop by a `while` twice (src/emit/quick.rs): what is said there must hold where
the numbers are largest and smallest, and the steps of a `while` largest.
"""
import random

WIDTHS = {"i8": (-2**7, 2**7 - 1), "i16": (-2**15, 2**15 - 1), "i32": (-2**31, 2**31 - 1), "i64": (-2**63, 2**63 - 1),
          "u8": (0, 2**8 - 1), "u16": (0, 2**16 - 1), "u32": (0, 2**32 - 1), "u64": (0, 2**64 - 1)}
# About a block of 1,024.
TURNS = [0, 1, 2, 5, 40, 1023, 1024, 1025, 2100]


class Program:
    """Five loops, of which the argument picks one."""
    def __init__(self, seed):
        self.r = random.Random(seed)
        loops = "".join(self.over(i) if self.r.random() < .6 else self.until(i) for i in range(5))
        picks = " else ".join(f"if n % 5 == {i} {{ run{i}() }}" for i in range(4))
        self.text = "import term\n" + loops + f"""fn main(args: vec[string]) needs {{ alloc, io.term }} {{
    let n = unwrap_or(parse_i64(args[1]), 0)
    {picks} else {{ run4() }}
}}
"""

    def over(self, i):
        """A `for` with numbers that grow by one in a turn, or not at all."""
        r = self.r
        t, (lo, hi) = r.choice(list(WIDTHS.items()))
        turns = min(r.choice(TURNS), hi)
        first = r.choice([0, hi - turns, hi - turns - 1, hi - turns, *([2**63 - turns // 2, 2**63 - 1] if t == "u64" else [])])
        first = max(0, min(first, hi - turns))
        start = r.choice([first, first, max(0, first - 1), 0])
        twice = "" if r.random() < .7 else "    if turns > 2 { m += 1 }\n    "
        return f"""fn run{i}() needs {{ alloc, io.term }} {{
    let end: {t} = {first + turns}
    var n: {t} = {start}
    var m: {t} = {start}
    var turns = 0
    var sum = 0
    for i in {first}..end {{
    {twice}    if n % 7 == 3 {{ sum += 2 }} else {{ sum += 1 }}
        n += 1
        turns += 1
    }}
    term.print("{{turns}} {{n}} {{m}} {{sum}}")
}}
"""

    def until(self, i):
        """A `while` over `i64`, with a step that may be far larger than what a block of them spans."""
        r = self.r
        lo, hi = WIDTHS["i64"]
        turns = max(1, r.choice(TURNS))
        step = r.choice([1, 3, 2**40, 2**52, 2**53, 2**62 // turns, (hi - lo) // (turns + 1), (hi - lo) // (turns + 1)])
        first = r.choice([0, lo + 1, hi - turns * step - step, -(turns * step // 2)])
        first = max(lo + 1, min(first, hi - turns * step - step))
        sign = r.choice(["<", "<="])
        return f"""fn run{i}() needs {{ alloc, io.term }} {{
    var i: i64 = {first}
    var turns = 0
    var last = 0
    while i {sign} {first + turns * step - r.choice([0, 1])} {{
        turns += 1
        last = i
        i += {step}
    }}
    term.print("{{turns}} {{last}} {{i}}")
}}
"""
