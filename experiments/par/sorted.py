"""What `parallel.sort`, `parallel.keep` and `parallel.map` take as a whole, beside a loop or `sort` on one thread: sorted.wave.

    python3 experiments/par/sorted.py [THREADS…] > experiments/par/sorted.out        # after `cargo build --release`

Microseconds, the least and the greatest of five starts that take turns, each of which gives its median.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import cache

WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
THREADS = [int(n) for n in sys.argv[1:]] or [1, 2, 3, 4, 8]
ROWS = [(task, n) for task, lengths in {
    "sort texts": [1000, 4000, 15_999, 16_000, 32_000, 64_000, 1_000_000],
    "sort pairs": [4000, 16_000, 32_000, 64_000, 1_000_000],
    "sort numbers": [4000, 64_000, 1_000_000, 8_000_000],
    "keep": [1000, 16_000, 64_000, 1_000_000, 8_000_000],
    "map to texts": [1000, 16_000, 32_000, 64_000, 1_000_000],
}.items() for n in lengths]


def do(*command):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=300).stdout


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    do(WAVE, "build", os.path.join(HERE, "sorted.wave"), "-o", f"{at}/sorted.c")
    for n in THREADS:
        # As in work.py.
        do("clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
           "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_CORES={n}", f"{at}/sorted.c", "-lm", "-lpthread", "-o", f"{at}/{n}")
    ways = {"one": ("one", THREADS[0]), **{str(n): ("parallel", n) for n in THREADS}}
    print(f"{'':24}" + "".join(f"{n:>16}" for n in ways) + f"      load {os.getloadavg()[0]:.1f}")
    for task, count in ROWS:
        got = {n: [] for n in ways}
        for _ in range(5):
            for n, (way, threads) in ways.items():
                got[n].append(do(f"{at}/{threads}", task, way, str(count), str(max(3, min(301, 1_000_000 // count)))).split())
        assert len({came for runs in got.values() for _, came in runs}) == 1
        print(f"{task:14}{count:>10}" + "".join(f"{f'{min(t) / 1000:.0f}..{max(t) / 1000:.0f}':>16}" for t in ([int(t) for t, _ in runs] for runs in got.values())), flush=True)
    print(f"load at the end {os.getloadavg()[0]:.1f}")
