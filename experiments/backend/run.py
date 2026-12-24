#!/usr/bin/env python3
"""Times each kernel as a whole process: Wave through `wave build`, and C with the same Clang flags. Seven runs, median.

    cargo build && python3 experiments/backend/run.py
"""
import statistics, subprocess, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = ["-O3", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops"]
# Kernel in Wave, the same in C, rounds
ROWS = [("sum", "sum", 2000), ("sum_library", "sum", 2000), ("dot", "dot", 500), ("dot_library", "dot", 500),
        ("sort", "sort", 5), ("sort", "qsort", 5), ("words", "words", 10), ("calc", "calc", 500)]

with tempfile.TemporaryDirectory() as folder:
    wave, c = f"{folder}/wave", f"{folder}/c"
    subprocess.run([HERE.parent.parent / "target/debug/wave", "build", HERE / "kernels.wave", "-o", wave], check=True)
    subprocess.run(["clang", *FLAGS, HERE / "kernels.c", "-o", c], check=True)

    def once(command):
        start = time.perf_counter()
        out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
        return time.perf_counter() - start, out

    print(f"{'Wave':12} {'C':6} {'rounds':>6} {'Wave ms':>9} {'C ms':>9} {'ratio':>6}")
    for ours, theirs, rounds in ROWS:
        a, b = [], []
        for _ in range(7):
            a.append(once([wave, ours, str(rounds)]))
            b.append(once([c, theirs, str(rounds)]))
        x, y = (statistics.median(t for t, _ in runs) * 1000 for runs in (a, b))
        same = float(a[0][1].split()[0]) == float(b[0][1].split()[0]) and abs(float(a[0][1].split()[1]) - float(b[0][1].split()[1])) <= 1e-9 * abs(float(b[0][1].split()[1]))
        print(f"{ours:12} {theirs:6} {rounds:6} {x:9.1f} {y:9.1f} {x / y:6.2f}{'' if same else '  results differ: ' + a[0][1].strip() + ' and ' + b[0][1].strip()}")
