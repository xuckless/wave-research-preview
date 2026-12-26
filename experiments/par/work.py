"""Runs work.wave, work.c, work.go and rust/ on 1, 2, 4, 6 and 10 threads, one program at a time.

    python3 experiments/par/work.py > experiments/par/work.out       # after `cargo build --release`, some minutes

Each figure is the best of three starts, each the best of 15 rounds, and all must find the same.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import cache

WAVE = os.path.join(HERE, "..", "..", "target", "release", "wave")
THREADS = [1, 2, 4, 6, 10]
KERNELS = ["sum", "scale", "product", "uneven", "empty1", "empty10", "empty1000"]


def do(*command, **more):
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=600, **more).stdout


with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
    c, go, wave = (os.path.join(at, n) for n in ("c", "go", "wave"))
    do("clang", "-O3", "-std=gnu11", os.path.join(HERE, "work.c"), "-o", c)
    do("go", "build", "-o", go, os.path.join(HERE, "work.go"), env={**os.environ, "GOFLAGS": "-mod=mod", "GOPROXY": "off"})
    do("cargo", "build", "--release", "--offline", "-j", "2", "--manifest-path", os.path.join(HERE, "rust", "Cargo.toml"), "--target-dir", os.path.join(at, "rust"))
    do(WAVE, "build", os.path.join(HERE, "work.wave"), "-o", wave + ".c")
    for n in THREADS:
        # As `wave build` has it, but for the number of cores.
        do("clang", "-O3", "-std=gnu11", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536",
           "-mllvm", "-enable-constraint-elimination=false", f"-DWAVE_CORES={n}", wave + ".c", "-lm", "-o", f"{wave}{n}")
    programs = {"C": lambda k, n: [c, k, n], "Go": lambda k, n: [go, k, n], "Rust, rayon": lambda k, n: [os.path.join(at, "rust", "release", "work"), k, n], "Wave": lambda k, n: [wave + n, k]}
    print("Milliseconds, and nanoseconds for one empty loop; load", " ".join(f"{x:.1f}" for x in os.getloadavg()))
    for kernel in KERNELS:
        print(f"\n{kernel:13}" + "".join(f"{n:>10}" for n in THREADS))
        came = {}
        for language, command in programs.items():
            row = []
            for n in THREADS:
                runs = [do(*command(kernel, str(n))).split() for _ in range(3)]
                came[language, n] = float(runs[0][2])
                row.append(min(int(r[1]) for r in runs))
            print(f"{language:13}" + "".join(f"{t:>10}" if kernel.startswith("empty") else f"{t / 1000:>10.2f}" for t in row), flush=True)
        assert len({f"{x:g}" for x in came.values()}) == 1, came
    print("\nload at the end", " ".join(f"{x:.1f}" for x in os.getloadavg()))
