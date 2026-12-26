#!/usr/bin/env python3
"""What `await isolate.run` would cost, tried on examples/http.wave before the language has it.

    cargo build && python3 experiments/away/trial.py [SECONDS]     PLACES is how many helpers there are, or one for each core

The server is one thread of tasks. Work begins in an isolate there, and if that ends too late it begins again on another
thread, through C that waits. So what is measured has a call back from C and a copy of the answer more than it would have.
"""
import ctypes, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.append(str(ROOT / "tools"))
import cache
WAVE = ROOT / "target" / "debug" / "wave"
SECONDS = float((sys.argv[1:] or [4])[0])
PLACES = int(os.environ.get("PLACES", os.cpu_count()))
SHORT = 64  # connections
# How long the work may take where it begins, in microseconds. None: all of its time, as today. 0: it begins on the other thread.
WAYS = {"today": None, "always away": 0, "0.2 ms": 200, "1 ms": 1000, "5 ms": 5000}

SPINS = '''
// Work of so many rounds, or without an end for 0.
fn spins(rounds: i64) -> reply needs { alloc } {
    var size = 7
    var left = rounds
    while size != 0 {
        size = size * 3 % 1_000_003
        left -= 1
        if left == 0 { return plain(fine, "done\\n") }
    }
    plain(fine, "{size}")
}
'''
AWAY = '''
extern "c" fn in_place(f: fnptr(slice[u8], mut slice[u8]) -> i64, path: slice[u8], n: i64, out: mut slice[u8], room: i64) -> i64 needs { suspend, ffi }
    requires n <= len(path) and room <= len(out)

extern fn elsewhere(path: slice[u8], out: mut slice[u8]) -> i64 needs { io.clock, alloc } {
    let name = unwrap_or(string.from_bytes(path), "")
    let r = request(method: "GET", path: move name, headers: [], body: [], stays: true)
    let got = isolate.run(mb(16), ms(500), page, r, answer) catch _ { written(plain(broken, "a mistake of ours\\n"), true, true) }
    for i in 0..len(got) { out[i] = got[i] }
    len(got)
}

fn away(r: request) -> vec[u8] needs { suspend, io.clock, alloc, ffi } {
    var out: vec[u8] = []
    for _ in 0..512 { push(mut out, 0) }
    let n = await in_place(elsewhere, bytes(r.path), len(r.path), mut out[0..512], 512)
    copy out[0..n]
}
'''
FIRST = "isolate.run(mb(16), {within}, page, r, how) catch e {{ if e == too_late {{ await away(r) }} else {{ written(plain(broken, \"a mistake of ours\\n\"), r.stays, true) }} }}"

# Wave can only say whole milliseconds. What comes behind MARK is microseconds, which a `clang` in front of the real one sees to.
MARK = "777777"
CLANG = """#!/bin/sh
case " $* " in
*" - "*) sed 's/__builtin_mul_overflow(%s\\([0-9]*\\), INT64_C(1000000)/__builtin_mul_overflow(\\1, INT64_C(1000)/g' | exec %s "$@" ;;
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
    text = (ROOT / "examples" / "http.wave").read_text().split("// ---- Tests")[0]
    text = once(text, "fn answer(r: request) -> reply needs { alloc } {\n", SPINS + "\nfn answer(r: request) -> reply needs { alloc } {\n    if starts_with(r.path, \"/spin/\") { return spins(unwrap_or(parse_i64(r.path[6..len(r.path)]), 0)) }\n")
    if first is not None:
        body = "await away(r)" if first == 0 else FIRST.format(within=f"ms({MARK}{first})")
        text = re.sub(r"(-> vec\[u8\] needs \{) (io.clock, alloc \} \{\n)    isolate\.run\(.*\n", lambda m: f"{m[1]} suspend, ffi, {m[2]}    {body}\n", text, count=1)
        text = once(text, "let out = answered(r, answer)", "let out = await answered(r, answer)")
        for f in ["converse", "session", "serve", "main"]: text = re.sub(rf"(fn {f}\(.*needs \{{)", r"\1 ffi,", text)
        text += AWAY
        for f in ["own.c", "own.h"]: (into / f).write_text((HERE / f).read_text())
        (into / "wave.toml").write_text('[c]\nlibrary = "c"\nheaders = ["own.h"]\nsources = ["own.c"]\n')
    (into / "http.wave").write_text(text)
    told([WAVE, "build", into / "http.wave", "-o", into / "http"], env={**os.environ, "PATH": f"{room}:{os.environ['PATH']}"})
    return into / "http"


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
        (room / "clang").write_text(CLANG % (MARK, shutil.which("clang"), shutil.which("clang")))
        (room / "clang").chmod(0o755)
        load = room / "load"
        told(["clang", "-O2", HERE / "load.c", "-lpthread", "-o", load])
        made = {name: server(room, name, first) for name, first in WAYS.items()}

        print(f"## Short requests alone, {SHORT} connections that ask again at once\n")
        print("| Work | Requests a second | Instructions for each, on macOS | Busiest thread | The next one, which for a server with a time limit is that for deadlines |\n|---|---|---|---|---|")
        for name in WAYS:
            # Turns, since the machine does not stay as it is.
            rows = []
            for _ in range(3):
                with Server(made[name]) as s:
                    (count, bad, *_), _ = s.asked(load, SECONDS, SHORT, 0)
                    assert not bad, bad
                    rows.append((count / SECONDS, s.instructions() / count, *[t / SECONDS for t in (s.threads() + [0])[:2]]))
            best = max(rows)
            print(f"| {name} | {best[0]:,.0f} | {best[1]:,.0f} | {best[2]:.1%} | {best[3]:.2%} |", flush=True)

        with Server(made["today"]) as s:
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
            # 64 threads wait for C, and those that wait for a place are among them.
            if many > 48: continue
            with Server(made["1 ms"]) as s:
                bad = subprocess.Popen([load, s.port, str(max(SECONDS, 3)), "0", "0", str(many), "0", "/spin/0"], stdout=subprocess.DEVNULL)
                time.sleep(0.6)
                _, b = s.asked(load, max(SECONDS, 3) - 1, 0, 0, 16, 20, f"/spin/{rounds}")
                bad.wait()
            print(f"| {many} | {b[2]:.0f} ms | {b[3]:.0f} | {b[5]:.0f} |", flush=True)
    finally: shutil.rmtree(room)


if __name__ == "__main__": main()
