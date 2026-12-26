"""Compares the modules of the library that are written in Wave with the same work in plain C.

    python3 experiments/library/compare.py [ROUNDS] > experiments/library/compare.out    # after `cargo build --release`

Every pair must print the same results first. A figure is the least of ROUNDS runs, 5 unless said, and the spread is how far
the slowest was above it. C is compiled by the same Clang with the same CPU as `wave build` takes.

What the figures do not say by themselves:
- `queue.c` is a ring as well, and one that only this loop sees, so Clang keeps where it begins in a register.
- `least.c` moves the others into the hole that is left, where Wave swaps.
- `filled.c` takes the room for all before it begins. Its texts come from `malloc`, and those of Wave from its own slabs.
- `fixed` in `words.c` is `snprintf`.
- Wave checks every index and every sum that it cannot prove.
"""
import os, platform, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.path.join(ROOT, "target", "release", "wave")
ROUNDS = int((sys.argv[1:] or [5])[0])
FLAGS = ["-std=gnu11", "-O3", "-w", *(["-march=x86-64-v3"] if platform.machine() in ("x86_64", "AMD64") else [])]
SIZES = [0, 10, 1000, 1000000]
# The program in Wave, the one in C with its flags, and what each is run with.
PAIRS = [
    ("queue", ["queue.c"], SIZES), ("queue_jobs", ["queue_jobs.c"], SIZES),
    ("least", ["least.c"], [10, 1000, 100000]), ("least_jobs", ["-DBIG", "least.c"], [10, 1000, 100000]),
    ("sorted", ["sorted.c"], [1000, 1000000]), ("quotes", ["quotes.c"], [5, 40, 1000]),
    ("words", ["words.c"], [5, 1000, 100000]), ("filled", ["filled.c"], [5, 100, 10000, 1000000]),
]
# How each prints its times in microseconds: by name, at the end, or behind the way of searching.
TIME = re.compile(r"\b(find|merge|dedup|partition|bits|count|chars|valid|hex|fixed|least|quoted|numbers|fractions|spots|texts) (\d+)|^(\d) \d+ (\d+)$|(\d+) us$", re.M)


def run(program, size):
    out = subprocess.run([program, str(size)], check=True, timeout=300, stdout=subprocess.PIPE, text=True).stdout
    times = {m[1] or {"0": "lanes", "1": "bytewise"}.get(m[3], "all"): int(m[2] or m[4] or m[5]) for m in TIME.finditer(out)}
    return times, TIME.sub(lambda m: re.sub(r"\d+( us)?$", "", m[0]), out)


def main():
    print(f"{platform.platform()}, load {os.getloadavg()[0]:.1f}, least of {ROUNDS}, microseconds")
    print(f"{'':12}{'size':>9} {'what':10}{'C':>10}{'spread':>8}{'Wave':>10}{'spread':>8}{'Wave/C':>8}")
    with tempfile.TemporaryDirectory() as folder:
        for name, c, sizes in PAIRS:
            ours, theirs = os.path.join(folder, name), os.path.join(folder, name + "-c")
            subprocess.run([WAVE, "build", os.path.join(HERE, name + ".wave"), "-o", ours], check=True)
            subprocess.run(["clang", *FLAGS, *c, "-o", theirs], check=True, cwd=HERE)
            for size in sizes:
                # In turns, so that whatever else runs slows down both.
                runs = [(run(theirs, size), run(ours, size)) for _ in range(ROUNDS)]
                assert len({said for pair in runs for _, said in pair}) == 1, f"{name} {size}: they do not agree"
                for what in runs[0][0][0]:
                    both = [[pair[i][0][what] for pair in runs] for i in (0, 1)]
                    cells = "".join(f"{min(t):>10}{max(t) / min(t) - 1:>8.0%}" for t in both)
                    print(f"{name:12}{size:>9} {what:10}{cells}{min(both[1]) / min(both[0]):>8.2f}", flush=True)


if __name__ == "__main__":
    main()
