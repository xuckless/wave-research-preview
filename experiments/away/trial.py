#!/usr/bin/env python3
"""What `await isolate.run` costs on examples/server.wave, and what it would with more or less time for the first start.

    cargo build && python3 experiments/away/trial.py [SECONDS]     PLACES is how many helpers there are, or one fewer than cores
"""
import ctypes, os, re, shutil, statistics, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.append(str(ROOT / "tools"))
import cache
WAVE = ROOT / "target" / "debug" / "wave"
SECONDS = float((sys.argv[1:] or [4])[0])
PLACES = int(os.environ.get("PLACES", max(1, os.cpu_count() - 1)))
SHORT = 64  # connections
RUNS = 7
# How long the work may take where it begins, in microseconds. None: all of its time, as without `await`.
WAYS = {"no await": None, "0.2 ms": 200, "1 ms": 1000, "5 ms": 5000}

SPINS = '''
// Work of so many rounds, or without an end for 0.
fn spins(rounds: i64) -> http.reply needs { alloc } {
    var size = 7
    var left = rounds
    while size != 0 {
        size = size * 3 % 1_000_003
        left -= 1
        if left == 0 { return http.text(200, "done\\n") }
    }
    http.text(200, "{size}")
}
'''
# The work of examples/server.wave that goes into an isolate.
PAGE = "fn page(m: http.message, s: settings) -> http.reply needs { alloc } {\n"
# Puts another time in the place of FIRST_TRY in src/away.h, on the way to the real `clang`.
CLANG = """#!/bin/sh
case " $* " in
*" - "*) sed 's/FIRST_TRY = 200000 /FIRST_TRY = %d /' | exec %s -DWAVE_CORES=%d "$@" ;;
*) exec %s "$@" ;;
esac
"""


def told(args, **more):
    p = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=300, **more)
    if p.returncode: sys.exit(f"{' '.join(map(str, args))}\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
    return p.stdout


def once(text, old, new):
    assert text.count(old) == 1, (text.count(old), old)
    return text.replace(old, new)


def server(room, name, first):
    into = room / re.sub(r"\W", "_", name)
    into.mkdir()
    text = (ROOT / "examples" / "server.wave").read_text().split("// ---- Tests")[0]
    text = once(text, PAGE, SPINS + "\n" + PAGE + "    if starts_with(http.path(m.head), \"/spin/\") { return spins(unwrap_or(parse_i64(http.path(m.head)[6..len(http.path(m.head))]), 0)) }\n")
    if first is None: text = once(text, "await isolate.run(", "isolate.run(")
    clang = shutil.which("clang")
    (into / "clang").write_text(CLANG % ((first or 0) * 1000, clang, PLACES + 1, clang))
    (into / "clang").chmod(0o755)
    (into / "server.wave").write_text(text)
    # The cache of all others does not see what this `clang` changes, and may give one the objects of another.
    told([WAVE, "build", into / "server.wave", "-o", into / "server"], env={**os.environ, "PATH": f"{into}:{os.environ['PATH']}", "WAVE_CACHE": str(into / "cache")})
    return into / "server"


class Server:
    def __init__(self, program):
        self.p = subprocess.Popen([program], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        self.port = self.p.stdout.readline().split()[1]

    def __enter__(self): return self
    def __exit__(self, *_): self.p.kill(), self.p.wait()

    def threads(self):
        """The seconds that each thread has worked, those of the busiest first."""
        if sys.platform == "linux":
            rows = [(t / "stat").read_text().rsplit(")", 1)[1].split() for t in Path(f"/proc/{self.p.pid}/task").iterdir()]
            return sorted(((int(r[11]) + int(r[12])) / os.sysconf("SC_CLK_TCK") for r in rows), reverse=True)
        rows = re.findall(r"(\d+):(\d+\.\d+)\s+(\d+):(\d+\.\d+)", told(["ps", "-M", "-p", self.p.pid]))
        return sorted((60 * int(a) + float(b) + 60 * int(c) + float(d) for a, b, c, d in rows), reverse=True)

    def instructions(self):
        """How many it has done so far, those of the system for it included. Only macOS tells without more ado."""
        if sys.platform != "darwin": return 0
        told = (ctypes.c_uint64 * 64)()
        assert not ctypes.CDLL(None).proc_pid_rusage(self.p.pid, 4, ctypes.byref(told))
        return told[2 + 29]

    def asked(self, load, seconds, short, short_rate, long=0, long_rate=0, path="/"):
        lines = told([load, self.port, seconds, short, short_rate, long, long_rate, path]).splitlines()
        return [[float(x) for x in l.split()] for l in lines]


def main():
    room = Path(tempfile.mkdtemp(prefix="wave-away-"))
    try:
        load = room / "load"
        told(["clang", "-O2", HERE / "load.c", "-lpthread", "-o", load])
        made = {name: server(room, name, first) for name, first in WAYS.items()}

        print(f"## Short requests alone, {SHORT} connections that ask again at once\n")
        print("| Work | Requests a second | Instructions for each, on macOS | Busiest thread | The next one, which for a server with a time limit is that for deadlines |\n|---|---|---|---|---|")
        # In turns, and the middle of them: a machine may have two speeds for the same program, and the best run catches either.
        rows = {name: [] for name in WAYS}
        for _ in range(RUNS):
            for name in WAYS:
                with Server(made[name]) as s:
                    (count, bad, *_), _ = s.asked(load, SECONDS, SHORT, 0)
                    assert not bad, bad
                    rows[name].append((count / SECONDS, s.instructions() / count, *[t / SECONDS for t in (s.threads() + [0])[:2]]))
        for name in WAYS:
            rate, each, first, second = map(statistics.median, zip(*rows[name]))
            print(f"| {name} | {rate:,.0f} | {each:,.0f} | {first:.1%} | {second:.2%} |", flush=True)

        with Server(made["no await"]) as s:
            _, (_, _, one, *_) = s.asked(load, 0.3, 0, 0, 1, 0, "/spin/1000000")
        rounds = int(1_000_000 * 10 / one)
        print(f"\n## 5,000 short requests a second, and beside them long ones of 10 ms ({rounds:,} rounds)\n")
        print("| Long ones | Work | Short: middle | Slowest hundredth | Slowest | Long: middle | Slowest hundredth | Failed |\n|---|---|---|---|---|---|---|---|")
        for share in [0, 1, 10]:
            for name in WAYS:
                with Server(made[name]) as s:
                    a, b = s.asked(load, SECONDS, SHORT, 5000, SHORT if share else 0, 50 * share, f"/spin/{rounds}")
                print(f"| {share}% | {name} | {a[2]:.2f} ms | {a[3]:.2f} | {a[5]:.1f} | {b[2]:.1f} | {b[3]:.1f} | {a[1] + b[1]:.0f} |", flush=True)

        print("\n## 12 connections that ask for endless work again and again, and 1,000 short requests a second\n")
        print("| Work | Short: middle | Slowest hundredth | Slowest |\n|---|---|---|---|")
        for name in WAYS:
            with Server(made[name]) as s: a, _ = s.asked(load, max(SECONDS, 3), SHORT, 1000, 12, 0, "/spin/0")
            print(f"| {name} | {a[2]:.2f} ms | {a[3]:.2f} | {a[5]:.1f} |", flush=True)

        print(f"\n## {PLACES} helpers, endless work on some connections, and 20 good requests of 10 ms a second\n")
        print("| Endless at once | Good ones: middle | Slowest hundredth | Slowest |\n|---|---|---|---|")
        for many in sorted({PLACES // 2, PLACES, PLACES + 1, 2 * PLACES, 3 * PLACES}):
            with Server(made["1 ms"]) as s:
                bad = subprocess.Popen([load, s.port, str(max(SECONDS, 3)), "0", "0", str(many), "0", "/spin/0"], stdout=subprocess.DEVNULL)
                time.sleep(0.6)
                _, b = s.asked(load, max(SECONDS, 3) - 1, 0, 0, 16, 20, f"/spin/{rounds}")
                bad.wait()
            print(f"| {many} | {b[2]:.0f} ms | {b[3]:.0f} | {b[5]:.0f} |", flush=True)
    finally: shutil.rmtree(room)


if __name__ == "__main__": main()
