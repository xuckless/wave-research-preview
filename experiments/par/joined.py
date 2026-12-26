"""From how much on several threads pay for `parallel.joined`, and what they give: joined.wave.

    python3 experiments/par/joined.py [THREADS…] > experiments/par/joined.out        # after `cargo build --release`

Microseconds, the least and the greatest of five starts that take turns, each of which gives its median. `append` is a loop over `append_moved`, `alone` is `joined` without
other threads, and the rest is with so many, however little there is.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import cache

WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
THREADS = [int(n) for n in sys.argv[1:]] or [2, 4, 8, 16]
# How much there is in KiB, and in lists of which size.
ROWS = [(256, 32), (512, 32), (1024, 32), (2048, 32), (4096, 32), (16384, 32), (65536, 32), (65536, 256), (65536, 2048), (65536, 16384), (65536, 1)]


def do(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=300).stdout


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    do(WAVE, "build", os.path.join(HERE, "joined.wave"), "-o", f"{at}/joined.c")
    ways = {"append": ("one", 1, "0"), "alone": ("joined", 1, "INT64_MAX"), **{str(n): ("joined", n, "0") for n in THREADS}}
    for name, (_, cores, worth) in ways.items():
        # As in work.py.
        do("clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
           "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_CORES={cores}", f"-DWAVE_WORTH={worth}", f"{at}/joined.c", "-lm", "-lpthread", "-o", f"{at}/{name}")
    print(f"{'KiB in all, each':20}" + "".join(f"{n:>14}" for n in ways) + f"      load {os.getloadavg()[0]:.1f}")
    for kib, size in ROWS:
        got = {n: [] for n in ways}
        for _ in range(5):
            for n in ways:
                got[n].append(do(f"{at}/{n}", ways[n][0], str(kib), str(size), str(max(5, min(300, 200_000 // kib)))).split())
        assert len({came for runs in got.values() for _, came in runs}) == 1
        print(f"{kib:>10}{size:>10}" + "".join(f"{f'{min(t) / 1000:.0f}..{max(t) / 1000:.0f}':>14}" for t in ([int(t) for t, _ in runs] for runs in got.values())), flush=True)
    print(f"load at the end {os.getloadavg()[0]:.1f}")
