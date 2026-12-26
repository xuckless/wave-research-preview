"""Tries what a library on top of `par for` would give: library.wave, and the same with rayon.

    python3 experiments/par/library.py [THREADS… TASKS…] > experiments/par/library.out       # after `cargo build --release`

Milliseconds, the best of the rounds of three starts. `one` is the way without other threads.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
THREADS = [int(n) for n in sys.argv[1:] if n.isdigit()] or [1, 2, 4, 8]
TASKS = [a for a in sys.argv[1:] if not a.isdigit()]
# The task in Wave, that of rayon, the lengths, and how many rounds.
ROWS = [
    ("sort", "sort", [10_000, 100_000, 1_000_000, 8_000_000]),
    ("sort_joined", "sort", [1_000_000]),
    ("sort_text", "sort_text", [10_000, 100_000, 1_000_000]),
    ("sort_joined_text", "sort_text", [100_000, 1_000_000]),
    ("map", "map", [10_000, 100_000, 1_000_000, 8_000_000]),
    ("map_pieces", "map", [1_000_000]),
    ("map_heavy", "map_heavy", [1_000, 10_000, 100_000]),
    ("map_text", "map_text", [10_000, 1_000_000]),
    ("map_pieces_text", "map_text", [10_000, 1_000_000]),
    ("keep", "keep", [10_000, 1_000_000, 8_000_000]),
    ("sum", "sum", [10_000, 100_000, 1_000_000, 8_000_000]),
    ("sum_pieces", "sum", [10_000, 100_000, 1_000_000, 8_000_000]),
    ("keep_pieces", "keep", [10_000, 1_000_000]),
    ("fold_text", "fold_text", [10_000, 1_000_000]),
]


def do(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=300).stdout


def load():
    return " ".join(f"{x:.1f}" for x in os.getloadavg())


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    wave, rust = os.path.join(at, "wave"), os.path.join(at, "rust")
    do("cargo", "build", "--release", "--offline", "-j", "2", "--manifest-path", os.path.join(HERE, "rust", "Cargo.toml"), "--target-dir", rust)
    do(WAVE, "build", os.path.join(HERE, "library.wave"), "-o", wave + ".c")
    for n in THREADS:
        # As in work.py.
        do("clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
           "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_CORES={n}", wave + ".c", "-lm", "-o", f"{wave}{n}")
    print(f"{'':30}" + "".join(f"{n:>9}" for n in ["one", *THREADS]) + f"      load {load()}")
    for task, other, lengths in ROWS:
        if TASKS and task not in TASKS:
            continue
        for n in lengths:
            rounds, came = str(max(3, min(60, 3_000_000 // n))), {}
            for name, ways in [
                (task, [[f"{wave}{THREADS[0]}", task, str(n), rounds, "one"], *([f"{wave}{k}", task, str(n), rounds] for k in THREADS)]),
                ("  rayon", [[os.path.join(rust, "release", "library"), other, str(n), rounds, str(k)] for k in [0, *THREADS]]),
            ]:
                row = []
                for k, way in enumerate(ways):
                    runs = [do(*way).split() for _ in range(3)]
                    came[name, k] = runs[0][1]
                    row.append(min(int(r[0]) for r in runs) / 1000)
                print(f"{name:20}{n:>10}" + "".join(f"{t:>9.3f}" for t in row), flush=True)
            # The sum of parts is another one than that of one after the other, and the same for all threads.
            same = {v for (_, k), v in came.items() if k or not task.startswith("sum")}
            assert len(same) == 1, came
    print("load at the end", load())
