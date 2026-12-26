"""Processor time of each program with so many rounds, less that with none: the median of RUNS in turns, on one processor.

    cargo build --release && experiments/formats/build.sh FOLDER
    python3 experiments/formats/run.py FOLDER [KIND]...    # values, pieces, write, unpack, pack; all of them if none is said

A program that is not there is left out, and said to be.
"""
import os, shutil, statistics, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = 5
# Seconds that the rounds of one run take at least, or nearly.
LEAST = 0.35
LINUX = sys.platform == "linux"
PINNED = ["taskset", "-c", os.environ.get("CPU", "2")] if LINUX else []

OURS, SYSTEM, RUST, DIGITS, ZLIB_RS, GO = (["bin/" + name] for name in ("ours", "system", "rust", "rust-raw", "rust-zlibrs", "go"))
NODE, BUN, PYTHON = ["node", HERE + "/script.js"], ["bun", HERE + "/script.js"], ["python3", HERE + "/script.py"]
# By what is measured: who does it, with which program, what that calls it, and at which level it packs.
WHO = {
    "values": [
        ("ours", OURS, "values", ""), ("yyjson", SYSTEM, "values", ""), ("yyjson, digits kept", SYSTEM, "valuesraw", ""), ("serde_json", RUST, "values", ""),
        ("serde_json, digits kept", DIGITS, "values", ""), ("Go", GO, "values", ""), ("node", NODE, "values", ""), ("bun", BUN, "values", ""), ("Python", PYTHON, "values", ""),
    ],
    "pieces": [("ours", OURS, "pieces", ""), ("serde_json, passed over", RUST, "pieces", ""), ("Go, tokens", GO, "pieces", "")],
    "write": [
        ("ours", OURS, "write", ""), ("yyjson", SYSTEM, "write", ""), ("serde_json", RUST, "write", ""), ("serde_json, digits kept", DIGITS, "write", ""),
        ("Go", GO, "write", ""), ("node", NODE, "write", ""), ("bun", BUN, "write", ""), ("Python", PYTHON, "write", ""),
    ],
    "unpack": [
        ("ours", OURS, "unpack", ""), ("libdeflate", SYSTEM, "unpack", ""), ("zlib of the system", SYSTEM, "z_unpack", ""), ("miniz_oxide", RUST, "unpack", ""),
        ("zlib-rs", ZLIB_RS, "unpack", ""), ("Go", GO, "unpack", ""),
    ],
    "pack": [("ours", OURS, "pack", "")] + [
        (f"{name} {level}", program, what, str(level))
        for name, program, what, levels in [
            ("libdeflate", SYSTEM, "pack", (1, 6)), ("zlib of the system", SYSTEM, "z_pack", (1, 6, 9)), ("miniz_oxide", RUST, "pack", (1, 6)),
            ("zlib-rs", ZLIB_RS, "pack", (6,)), ("Go", GO, "pack", (1, 6)),
        ]
        for level in levels
    ],
}
JSON = [name + ".json" for name in ("numbers", "short", "long", "deep", "mix", "small")]
DATA = ["text", "program", "json", "random"]
FILES = {"values": JSON, "pieces": JSON, "write": JSON, "unpack": [name + ".gz" for name in DATA], "pack": DATA}


def used(who, file, rounds):
    """The seconds of the processor, the most memory in MB, and what it says at the end."""
    _, program, what, level = who
    p = subprocess.Popen([*PINNED, *program, what, "d/" + file, str(rounds), *([level] if level else [])], stdout=subprocess.PIPE)
    said = p.stdout.read()
    _, p.returncode, used = os.wait4(p.pid, 0)
    if p.returncode: sys.exit(f"{who[0]} fails at {what} {file}")
    # In KB on Linux and in bytes on macOS.
    return used.ru_utime + used.ru_stime, used.ru_maxrss / (1 << (10 if LINUX else 20)), int(said.split()[-1])


def round_of(who, file, rounds): return (used(who, file, rounds)[0] - used(who, file, 0)[0]) / rounds


def enough(who, file):
    rounds = 1
    while (took := round_of(who, file, rounds) * rounds) < LEAST * 0.6: rounds = max(rounds * 2, min(rounds * 200, int(rounds * LEAST / max(took, 1e-3))))
    return rounds


def measure(kind, file):
    size = os.path.getsize("d/" + file.removesuffix(".gz"))
    print(f"\n{kind} {file.removesuffix('.json').removesuffix('.gz')}, {size:,} bytes")
    there = [who for who in WHO[kind] if shutil.which(who[1][0])]
    rounds = {who: enough(who, file) for who in map(lambda w: (w[0], tuple(w[1]), *w[2:]), there)}
    times = {who: [] for who in rounds}
    for turn in range(RUNS):
        for who in list(rounds)[:: 1 if turn % 2 else -1]: times[who].append(round_of(who, file, rounds[who]))
    ours = statistics.median(next(iter(times.values())))
    for who, all_of in times.items():
        middle, (_, before, _), (_, after, says) = statistics.median(all_of), used(who, file, 0), used(who, file, 1)
        print(f"  {who[0]:26}{size / middle / 1e6:9.0f} MB/s{ours / middle:7.2f} of ours  spread {(max(all_of) - min(all_of)) / middle * 100:3.0f}%{after - before:8.0f} MB{says:12,}", flush=True)


def main():
    os.chdir(sys.argv[1])
    missing = sorted({who[0].split(",")[0].rstrip(" 169") for rows in WHO.values() for who in rows if not shutil.which(who[1][0])})
    if missing: print("not there:", ", ".join(missing))
    for kind in sys.argv[2:] or WHO:
        for file in FILES[kind]: measure(kind, file)


if __name__ == "__main__":
    main()
