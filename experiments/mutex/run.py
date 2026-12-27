"""What a mutex costs: `mutex` of Wave, `pthread_mutex_t` of C and `sync.Mutex` of Go, each around one addition.

  python3 experiments/mutex/run.py [CPUS]     CPUS as for taskset, four of them; 0,2,4,6 if it is not said

`cargo build` comes first. The three run in turns, so that what else the machine does meets all of them.
"""
import os, platform, re, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
RUNS = 15
CPUS = sys.argv[1] if sys.argv[1:] else "0,2,4,6"


def said(*command, **more):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=300, **more).stdout.strip()


with tempfile.TemporaryDirectory() as into:
    built = {name: os.path.join(into, name) for name in ["wave", "c", "go"]}
    said(WAVE, "build", os.path.join(HERE, "mutex.wave"), "-o", built["wave"])
    said("clang", "-O3", os.path.join(HERE, "pthread.c"), "-lpthread", "-o", built["c"])
    said("go", "build", "-o", built["go"], os.path.join(HERE, "mutex.go"))
    took = {name: [] for name in built}
    before = os.getloadavg()[0]
    for _ in range(RUNS):
        for name, program in built.items():
            took[name].append([int(n) / 1000 for n in said("taskset", "-c", CPUS, program, env={**os.environ, "GOMAXPROCS": "4"}).split()])
    print(f"{platform.system()} on {platform.machine()}, four CPUs, load {before:.0f} before and {os.getloadavg()[0]:.0f} after")
    clang = re.search(r"clang version [0-9.]+", said("clang", "--version")).group()
    print(f"{clang}, {re.search(r'go[0-9.]+', said('go', 'version')).group()}")
    print(f"ns for one lock, addition and unlock; the middle of {RUNS} runs, and the least and the most")
    for name, runs in took.items():
        free, four = zip(*runs)
        print(f"{name:5}" + "".join(f"  {what} {statistics.median(v):6.1f} ({min(v):.1f} to {max(v):.1f})" for what, v in [("free", free), ("four threads", four)]))
