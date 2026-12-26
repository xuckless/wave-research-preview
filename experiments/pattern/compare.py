#!/usr/bin/env python3
"""`pattern` against Go's `regexp`, also linear, and Python's `re`, which is not: milliseconds, the best of five
runs, and for Python, which takes seconds for some, those of one.

    python3 experiments/pattern/compare.py [WHAT]

WHAT is written into the first line, such as the commit. `cargo build --release` comes first, or WAVE names another `wave`.
Both texts are made here: `log`, 200,000 lines from a seed, the same everywhere, and `code`, the files of `src` and SPEC.md, over
and over up to 20 MB, which change with the commit. All three have to find the same.
"""
import os, platform, random, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "release", "wave"))

ALL = ["error", "alpha|update|failed", r"[0-9]{4}-[0-9]{2}-[0-9]{2}", r"([0-9]{4})-([0-9]{2})-([0-9]{2})", "(?i)error", r"[a-z]+ing\b", "(?m)^.*failed.*$", r"(\w+)=(\d+)", "(?:[a-zA-Z]+[ .])+[0-9]{8}"]
LINES = ["error", r"^[0-9]{4}-[0-9]{2}-[0-9]{2}", r"^([0-9]{4})-([0-9]{2})-([0-9]{2}) ([^ ]+)", r"(\w+)\[(\d+)\]:", r"^(\S+) (\S+) (\w+) (\w+)\[(\d+)\]: (.*)$", "alpha|update|failed", "^.*failed.*$", r"\bport (\d+)$"]


def a_log(lines):
    dice = random.Random(1)
    # Only `random()` gives the same in each version of Python.
    pick = lambda of: of[int(dice.random() * len(of))]
    number = lambda low, high: low + int(dice.random() * (high - low))
    words = "the update of package alpha beta is waiting for a lock and then loading its index from cache while another task goes on reading writing checking size time path user group mode state".split()
    out = []
    for i in range(lines):
        body = " ".join(pick(words) for _ in range(number(4, 18)))
        kind = dice.random()
        body += f" size={number(1, 10**6)}" if kind < 0.3 else f" error {number(1, 99)} failed" if kind < 0.33 else f" port {number(1024, 65536)}" if kind < 0.4 else ""
        out.append(f"2031-{1 + i * 12 // lines:02}-{number(1, 29):02} {number(0, 24):02}:{number(0, 60):02}:{number(0, 60):02} {pick(['north', 'south', 'east'])} {pick(['worker', 'store', 'gate', 'planner'])}[{number(100, 99999)}]: {body}")
    return "\n".join(out) + "\n"


def the_code():
    files = [os.path.join(ROOT, "SPEC.md")] + sorted(os.path.join(at, f) for at, _, fs in os.walk(os.path.join(ROOT, "src")) for f in fs if f.endswith((".rs", ".wave", ".h")))
    text = "".join(open(f, encoding="utf-8").read() for f in files)
    return text * (1 + 20_000_000 // len(text))


def python(how, text, patterns):
    lines = text.split("\n")[:-1]
    for p in patterns:
        made, start, found = re.compile(p, re.ASCII), time.perf_counter(), 0
        for l in [text] if how == "all" else lines:
            for m in made.finditer(l) if how == "all" else filter(None, [made.search(l)]):
                found += 1 + m.end() - m.start()
        yield found, (time.perf_counter() - start) * 1000


def main():
    with tempfile.TemporaryDirectory() as folder:
        wave, go = os.path.join(folder, "wave"), os.path.join(folder, "go")
        subprocess.run([WAVE, "build", os.path.join(HERE, "times.wave"), "-o", wave], check=True)
        env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off"}
        subprocess.run([shutil.which("go"), "build", "-o", go, os.path.join(HERE, "times.go")], check=True, env=env, cwd=folder)
        version = subprocess.run(["go", "env", "GOVERSION"], check=True, capture_output=True, text=True, env=env).stdout.strip()
        print(f"{' '.join(sys.argv[1:])} {platform.system()} {platform.machine()}, {version}, Python {platform.python_version()}")
        for name, text, how, patterns in [("log", a_log(200_000), "all", ALL), ("code", the_code(), "all", ALL), ("log", a_log(200_000), "lines", LINES)]:
            path = os.path.join(folder, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            print(f"\n{name}, {len(text.encode()) / 1e6:.0f} MB, {'all matches' if how == 'all' else 'the first match in each line'}\n{'':46}{'Wave':>9}{'Go':>9}{'Python':>9}")
            ran = [[l.split() for l in subprocess.run([p, how, path, *patterns], check=True, capture_output=True, text=True).stdout.splitlines()] for p in (wave, go)]
            for p, a, b, (found, ms) in zip(patterns, *ran, python(how, text, patterns)):
                # Places are bytes in the first two and characters in Python.
                differ = "" if a[0] == b[0] and (int(a[0]) == found or not text.isascii()) else f"  they differ: {a[0]} {b[0]} {found}"
                print(f"{p:46}{int(a[1]) / 1000:9.1f}{int(b[1]) / 1000:9.1f}{ms:9.1f}{differ}", flush=True)


main()
