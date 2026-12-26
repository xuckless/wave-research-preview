#!/usr/bin/env python3
"""Times the kernels of `run.py` in Wave, C, Rust and Blood: processor time of a whole process, less what the same
program takes for no rounds, as a ratio to C. RUNS runs of each in turn, median. Everything is built for one processor.
A `-` is a kernel that the language's library has no call for.

    cargo build && python3 experiments/backend/rivals.py [KERNEL...]
    cargo build --release && python3 experiments/backend/rivals.py --build      # how long each takes to build, and the size of what comes out

What stays checked: Wave and Blood overflow, bounds and division; Rust bounds and division, and overflow in the
`checked` column; C nothing.

How to read a row:
- Vectors. C, Wave and Rust add `sum`, `add` and `count` up in vectors; `checked` and Blood do so in none of the three,
  since each step may trap. All have them in `matrix`. Blood's `count_library` is written with vectors by hand.
- `map` and `words`. Blood's Map has no random seed, so whoever chooses the keys can make it slow. The maps of Wave, Rust
  and C are seeded, and `words_secure` is Blood's that is.
- `text`. C is the plain way to write it, a digit at a time into a buffer that grows, and not the fastest one. Blood's
  `text` pushes a text with values in it, and `text_pieces` fills the buffer that its guide names for output.
- `sort` is stable, and `sort_unstable` stands against the same merge sort in C.
- `tuned` is Blood with `--opt 3 --lto thin`, which its guide suggests to try.
"""
import os, platform, shutil, statistics, subprocess, sys, tempfile, time
from pathlib import Path

from clock import once

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent.parent / "tools"))
import cache

WAVE = HERE.parent.parent / "target/debug/wave"
RUNS = 9
CPU = "x86-64-v3" if platform.machine() == "x86_64" else None
CLANG = ["clang", "-O3", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", *([f"-march={CPU}"] if CPU else [])]
RUST = ["rustc", "--edition=2024", "-Copt-level=3", "-Ccodegen-units=1", *([f"-Ctarget-cpu={CPU}"] if CPU else [])]
# How each program is built from its source, which stands last but for the output. Blood builds for x86-64-v3 by itself.
BUILDS = {
    "C": ([*CLANG, "kernels.c"], "kernels.c"),
    "Wave": ([WAVE, "build", "kernels.wave"], "kernels.wave"),
    "Rust": ([*RUST, "kernels.rs"], "kernels.rs"),
    "checked": ([*RUST, "-Coverflow-checks=on", "kernels.rs"], "kernels.rs"),
    "Blood": (["blood", "build"], "blood/src/kernels.blood"),
    "tuned": (["blood", "build", "--opt", "3", "--lto", "thin"], "blood/src/kernels.blood"),
}
# Rounds, and the name of the kernel in C, Wave, Rust and Blood.
ROWS = [
    (2000, "sum", "sum", "sum", "sum"), (2000, "sum", "sum_library", "sum_library", None), (40000, "add", "add", "add", "add"),
    (1000, "count", "count", "count", "count"), (1000, "count", "count_library", "count_library", "count_library"),
    (500, "dot", "dot", "dot", "dot"), (50, "matrix", "matrix", "matrix", "matrix"), (10, "sieve", "sieve", "sieve", "sieve"),
    (10, "heap", "heap", "heap", "heap"), (5, "sort", "sort", "sort", "sort"), (5, "sort", None, "sort_unstable", "sort_unstable"),
    (1000000, "nbody", "nbody", "nbody", "nbody"), (3, "map", "map", "map", "map"), (10, "words", "words", "words", "words"),
    (10, "words", None, None, "words_secure"), (40, "tree", "tree", "tree", "tree"), (100, "store", "store", "store", "store"),
    (50, "text", "text", "text", "text"), (50, "text", "text_pieces", "text_pieces", "text_pieces"), (500, "calc", "calc", "calc", "calc"),
]


def build(name, out, here=HERE, **more):
    command, source = BUILDS[name]
    subprocess.run([*command, "-o", out], check=True, cwd=here / "blood" if source.startswith("blood") else here, stdout=subprocess.DEVNULL, **more)


def seconds(work):
    start = time.perf_counter()
    work()
    return time.perf_counter() - start


def builds(folder):
    """Builds in copies of the sources: from nothing, and once more after a number in `next` has changed."""
    here, wave = Path(folder) / "sources", HERE.parent.parent / "target/release/wave"
    BUILDS["Wave"][0][0] = wave
    print(f"load {os.getloadavg()[0]:.1f} on {os.cpu_count()} cores\n{'':10} {'nothing s':>10} {'a line s':>10} {'KiB':>8}")
    for name, (_, source) in BUILDS.items():
        first, second = [], []
        for turn in range(RUNS):
            shutil.rmtree(here, ignore_errors=True)
            shutil.copytree(HERE, here, ignore=shutil.ignore_patterns(".blood*", "__pycache__"))
            # Blood and Wave keep what they built before, unless their cache is a new one.
            empty = {**os.environ, "XDG_CACHE_HOME": f"{folder}/cache{name}{turn}", "WAVE_CACHE": f"{folder}/cache{name}{turn}"}
            first.append(seconds(lambda: build(name, f"{folder}/{name}", here, env=empty)))
            text = (here / source).read_text()
            assert text.count("12345)") == 1
            (here / source).write_text(text.replace("12345)", "12347)"))
            second.append(seconds(lambda: build(name, f"{folder}/{name}", here, env=empty)))
        print(f"{name:10} {statistics.median(first):10.2f} {statistics.median(second):10.2f} {os.path.getsize(f'{folder}/{name}') / 1024:8.0f}", flush=True)
    parts = {"check": [wave, "check", "kernels.wave"], "to C": [wave, "build", "kernels.wave", "-o", f"{folder}/k.c"], "Clang": [*CLANG, "-w", f"{folder}/k.c", "-lm", "-o", f"{folder}/k"]}
    for name, command in parts.items():
        print(f"{name:10} {statistics.median(seconds(lambda: subprocess.run(command, check=True, cwd=HERE, stdout=subprocess.DEVNULL)) for _ in range(RUNS)):10.3f}")


def run(folder, wanted):
    for name in BUILDS:
        build(name, f"{folder}/{name}")
    print(f"load {os.getloadavg()[0]:.1f} on {os.cpu_count()} cores")
    print(f"{'kernel':14} {'C ms':>8}" + "".join(f"{name:>9}" for name in BUILDS if name != "C") + "   middle half of Wave")
    for rounds, c, wave, rust, blood in ROWS:
        row = wave or rust or blood
        if wanted and row not in wanted:
            continue
        kernels = {"C": c, "Wave": wave, "Rust": rust, "checked": rust, "Blood": blood, "tuned": blood}
        kernels = {name: kernel for name, kernel in kernels.items() if kernel}
        times, said = {name: [] for name in kernels}, {}
        for _ in range(RUNS):
            for name, kernel in kernels.items():
                whole, said[name] = once(f"{folder}/{name}", kernel, str(rounds))
                times[name].append(whole - once(f"{folder}/{name}", kernel, "0")[0])
        base = statistics.median(times["C"])
        cells = "".join(f"{statistics.median(times[name]) / base:9.2f}" if name in times else f"{'-':>9}" for name in BUILDS if name != "C")
        low, _, high = statistics.quantiles((t / base for t in times.get("Wave", [base] * RUNS)), n=4)
        # `words_secure` gives a sum of its own.
        wrong = [name for name, (whole, part) in said.items()
                 if row != "words_secure" and (whole != said["C"][0] or abs(part - said["C"][1]) > 1e-9 * abs(said["C"][1]))]
        print(f"{row:14} {base:8.1f}{cells}   {low:.2f} to {high:.2f}" + (f"  results differ: {wrong}" if wrong else ""), flush=True)
    print(f"load {os.getloadavg()[0]:.1f}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        builds(folder) if sys.argv[1:] == ["--build"] else run(folder, sys.argv[1:])
