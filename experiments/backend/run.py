#!/usr/bin/env python3
"""Times each kernel by the processor time of a whole process: Wave through `wave build`, and C with the same Clang flags.
Nine runs of each in turn, median. `alone` leaves out what the same program takes for no rounds, which is to make the
numbers or the text, and stands with the middle half of its nine ratios. `scalar` is the same for C without vector code, so a row in which it is large
compares vectors with vectors. On x86-64 all three are built for one processor: the one that Wave takes by itself, or CPU.

    cargo build && python3 experiments/backend/run.py [--cpu CPU] [KERNEL...]
"""
import argparse, os, platform, statistics, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = ["-O3", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops"]
TIMEOUT = 60
options = argparse.ArgumentParser()
options.add_argument("--cpu", default="x86-64-v3" if platform.machine() == "x86_64" else None)
options.add_argument("kernels", nargs="*")
options = options.parse_args()
# Kernel in Wave, the same in C, rounds. A `_library` row uses a library function where C has a loop.
ROWS = [("sum", "sum", 2000), ("sum_library", "sum", 2000), ("add", "add", 40000), ("count", "count", 1000),
        ("count_library", "count", 1000), ("dot", "dot", 500), ("dot_library", "dot", 500), ("matrix", "matrix", 50),
        ("sieve", "sieve", 10), ("heap", "heap", 10), ("sort", "sort", 5), ("sort", "qsort", 5), ("nbody", "nbody", 1000000),
        ("map", "map", 3), ("words", "words", 10), ("tree", "tree", 40), ("store", "store", 100), ("text", "text", 50),
        ("text_pieces", "text", 50), ("calc", "calc", 500)]

with tempfile.TemporaryDirectory() as folder:
    wave, c, scalar = f"{folder}/wave", f"{folder}/c", f"{folder}/scalar"
    subprocess.run([HERE.parent.parent / "target/debug/wave", "build", HERE / "kernels.wave", "-o", wave, *(["--cpu", options.cpu] if options.cpu else [])], check=True)
    for out, more in ((c, []), (scalar, ["-fno-vectorize", "-fno-slp-vectorize"])):
        subprocess.run(["clang", *FLAGS, *([f"-march={options.cpu}"] if options.cpu else []), *more, HERE / "kernels.c", "-o", out], check=True)

    def once(*command):
        # `ulimit` stops a run that hangs, and the shell gives way to the program.
        run = subprocess.Popen(["sh", "-c", f'ulimit -t {TIMEOUT}; exec "$@"', "sh", *command], stdout=subprocess.PIPE, text=True)
        out = run.stdout.read()
        _, status, used = os.wait4(run.pid, 0)
        run.returncode = os.waitstatus_to_exitcode(status)
        if run.returncode:
            sys.exit(f"{command} ended with {run.returncode}")
        return (used.ru_utime + used.ru_stime) * 1000, [float(n) for n in out.split()]

    print(f"load {os.getloadavg()[0]:.1f} on {os.cpu_count()} cores" + (f", built for {options.cpu}" if options.cpu else ""))
    print(f"{'Wave':13} {'C':6} {'rounds':>7} {'Wave ms':>9} {'C ms':>9} {'ratio':>6} {'alone':>6}  {'middle half':12}  {'scalar':>6}")
    for ours, theirs, rounds in ROWS:
        if options.kernels and ours not in options.kernels:
            continue
        runs = [[once(program, kernel, str(n)) for program, kernel in ((wave, ours), (c, theirs), (scalar, theirs)) for n in (rounds, 0)] for _ in range(9)]
        x, x0, y, y0, z, z0 = (statistics.median(run[i][0] for run in runs) for i in range(6))
        low, _, high = statistics.quantiles(((a[0] - x0) / (b[0] - y0) for a, _, b, *_ in runs), n=4)
        (whole, part), (c_whole, c_part) = runs[0][0][1], runs[0][2][1]
        same = whole == c_whole and abs(part - c_part) <= 1e-9 * abs(c_part)
        print(f"{ours:13} {theirs:6} {rounds:7} {x:9.1f} {y:9.1f} {x / y:6.2f} {(x - x0) / (y - y0):6.2f}  {low:.2f} to {high:.2f}  {(z - z0) / (y - y0):6.2f}{'' if same else f'  results differ: {whole} {part} and {c_whole} {c_part}'}", flush=True)
    print(f"load {os.getloadavg()[0]:.1f}")
