"""From which size on pages of 2 MiB are worth it on Linux, and what they cost: pages.wave.

    python3 experiments/pages/pages.py > experiments/pages/pages.out        # after `cargo build --release`

Milliseconds and MB at most, each the median of five starts, which take turns. `never` is the runtime without them.
"""
import os, resource, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import cache
WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
SIZES = {"never": "SIZE_MAX", **{f"{m} MiB": f"((size_t){m}<<20)" for m in (2, 4, 8, 32)}}
# So many numbers of 8 bytes, and how many rounds.
ROWS = [(task, n, rounds) for task in ("ahead", "growing", "isolate", "copy", "sort") for n, rounds in ((100_000, 400), (400_000, 200), (700_000, 100), (1_500_000, 50), (8_000_000, 15))] + [("rooms", 100, 9)]


def run(*command):
    """What it says, and the most memory that it had, in MB."""
    with tempfile.TemporaryFile("w+") as out:
        child = subprocess.Popen(command, stdout=out)
        _, status, used = os.wait4(child.pid, 0)
        assert status == 0, command
        out.seek(0)
        return out.read().split(), used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    subprocess.run([WAVE, "build", os.path.join(HERE, "pages.wave"), "-o", f"{at}/pages.c"], check=True)
    for k, size in enumerate(SIZES.values()):
        # As in experiments/par/work.py.
        subprocess.run(["clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
                        "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_HUGE={size}", f"{at}/pages.c", "-lm", "-lpthread", "-o", f"{at}/pages{k}"], check=True)
    try:
        print("the system says:", open("/sys/kernel/mm/transparent_hugepage/enabled").read().strip(), "| defrag:", open("/sys/kernel/mm/transparent_hugepage/defrag").read().strip())
    except OSError:
        print("no such pages here")
    print(f"{'':20}" + "".join(f"{s:>16}" for s in SIZES) + f"      load {os.getloadavg()[0]:.1f}")
    for task, n, rounds in ROWS:
        got = {k: [] for k in range(len(SIZES))}
        for _ in range(5):
            for k in got:
                got[k].append(run(f"{at}/pages{k}", task, str(n), str(rounds)))
        assert len({said[1] for runs in got.values() for said, _ in runs}) == 1, task
        row = [(statistics.median(int(said[0]) for said, _ in runs) / 1000, statistics.median(most for _, most in runs)) for runs in got.values()]
        print(f"{task:10}{n:>10}" + "".join(f"{ms:>10.2f}{most:>6.0f}" for ms, most in row), flush=True)
    print(f"load at the end {os.getloadavg()[0]:.1f}")
