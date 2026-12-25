#!/usr/bin/env python3
"""Times each kernel as a whole process: Wave through `wave build`, and C with the same Clang flags. Nine runs of each in
turn, median. `alone` leaves out what the same program takes for no rounds, which is to make the numbers or the text, and
stands with the middle half of its nine ratios.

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

    def once(*command):
        start = time.perf_counter()
        out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
        return (time.perf_counter() - start) * 1000, [float(n) for n in out.split()]

    print(f"{'Wave':12} {'C':6} {'rounds':>6} {'Wave ms':>9} {'C ms':>9} {'ratio':>6} {'alone':>6}  middle half")
    for ours, theirs, rounds in ROWS:
        runs = [[once(program, kernel, str(n)) for program, kernel in ((wave, ours), (c, theirs)) for n in (rounds, 0)] for _ in range(9)]
        x, x0, y, y0 = (statistics.median(run[i][0] for run in runs) for i in range(4))
        low, _, high = statistics.quantiles(((a[0] - x0) / (b[0] - y0) for a, _, b, _ in runs), n=4)
        (whole, part), (c_whole, c_part) = runs[0][0][1], runs[0][2][1]
        same = whole == c_whole and abs(part - c_part) <= 1e-9 * abs(c_part)
        print(f"{ours:12} {theirs:6} {rounds:6} {x:9.1f} {y:9.1f} {x / y:6.2f} {(x - x0) / (y - y0):6.2f}  {low:.2f} to {high:.2f}{'' if same else f'  results differ: {whole} {part} and {c_whole} {c_part}'}")
