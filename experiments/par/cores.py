#!/usr/bin/env python3
"""How much a server gains from more threads: examples/cores.wave on 1, 2, 4 and 8 of them, asked by visit.c.

  python3 experiments/par/cores.py [ROUNDS]     the best of ROUNDS, or 3, of two seconds each. cores.out has what came out

64 connections on 127.0.0.1, from 4 threads of the visitors, which want cores as well. `cargo build` comes first.
"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))

with tempfile.TemporaryDirectory() as room:
    server, visit = os.path.join(room, "server"), os.path.join(room, "visit")
    subprocess.run([WAVE, "build", os.path.join(ROOT, "examples", "cores.wave"), "-o", server], check=True)
    subprocess.run(["clang", "-O3", "-pthread", os.path.join(HERE, "visit.c"), "-o", visit], check=True)
    print(f"load {os.getloadavg()[0]:.1f}, {os.cpu_count()} cores")
    best = {}
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3):
        for threads in (1, 2, 4, 8):
            with subprocess.Popen([server, str(threads)], stdout=subprocess.PIPE, text=True) as s:
                try:
                    port = s.stdout.readline().split()[1]
                    said = subprocess.run([visit, port, "64", "4", "2"], capture_output=True, text=True, check=True, timeout=30).stdout.strip()
                finally:
                    s.kill()
            best[threads] = max(best.get(threads, said), said, key=lambda t: int(re.match(r"\d+", t)[0]))
    for threads, said in best.items():
        print(f"{threads} threads: {said}")
