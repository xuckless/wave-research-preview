"""Races examples/search.wave, search.c, `rg` and `bgrep`, all built for one processor, with the spread of many runs.

    python3 experiments/search/race.py BGREP [CPU]     # after `cargo build --release`; CPU is x86-64-v3, or native

`bgrep` is a program of the language Blood (github.com/anomalyco/blood, apps/bgrep). Build it for the same processor:
`BLOOD_CPU=x86-64-v3 blood build bgrep.main --release`, which is what it does by default. Clang, and so Wave and C, would
take the oldest x86-64 by default. `rg` is as it is installed: it chooses its vector code while it runs.

The programs take turns in a random order, print into a pipe that is read at once, and must all print the same lines. All
read every file, hidden or not, ignored or not, and no settings; `bgrep` keeps nothing of one search for the next.
Otherwise it is as compare.py says.
"""
import os, platform, random, statistics, subprocess, sys, tempfile, time

import compare
from compare import FREQUENT, RARE, RG, THREADS

ROUNDS = 11
QUIET = {**os.environ, "BGREP_NO_CACHE": "1"}


def once(command):
    """What it prints, milliseconds, and those of all cores."""
    start = time.perf_counter()
    run = subprocess.Popen(command, stdout=subprocess.PIPE, env=QUIET)
    out = run.stdout.read()
    _, status, used = os.wait4(run.pid, 0)
    taken = time.perf_counter() - start
    run.stdout.close()
    assert os.waitstatus_to_exitcode(status) == 0, command
    return out, taken * 1000, (used.ru_utime + used.ru_stime) * 1000


def raced(run, what, where, cold):
    wanted = sorted(once(run["C"](1, what, where))[0].splitlines())
    got = {(name, n): [] for name in run for n in THREADS}
    for _ in range(ROUNDS):
        for name, n in random.sample(list(got), len(got)):
            if cold: compare.forget(where)
            out, *took = once(run[name](n, what, where))
            assert sorted(out.splitlines()) == wanted, (name, n)
            got[name, n].append(took)
    print(f"{f'{where}, {what!r}, {len(wanted)} lines' + ', not in memory' * cold:52}" + "".join(f"{n:>22}" for n in THREADS))
    for name in run:
        cells = []
        for n in THREADS:
            times, work = zip(*got[name, n])
            subprocess.run(["/usr/bin/time", "-f", "%M", "-o", "memory", *run[name](n, what, where)], check=True, stdout=subprocess.DEVNULL, env=QUIET)
            cells.append(f"{statistics.median(times):.0f} [{min(times):.0f}-{max(times):.0f}] ({statistics.median(work):.0f}) {int(open('memory').read()) >> 10}")
        print(f"{name:52}" + "".join(f"{c:>22}" for c in cells), flush=True)
    print()


def main(bgrep, cpu="x86-64-v3"):
    bgrep = os.path.abspath(bgrep)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
        count, small, large = compare.files(at)
        run = compare.programs(at, [f"-march={cpu}"])
        run["bgrep"] = lambda n, what, where: [bgrep, *RG[1:], "--no-cache", "-j", str(n), what, where]
        os.chdir(at)
        print(f"{count} files with {small / 1e6:.0f} MB, and one file with {large / 1e6:.0f} MB; {platform.system()} {platform.machine()}, {os.cpu_count()} cores, built for {cpu}, load", " ".join(f"{x:.1f}" for x in os.getloadavg()))
        print(f"Milliseconds, the middle of {ROUNDS} runs, [least-most], then (all cores together), then MB at most\n")
        for where in ["tree", "file"]:
            for what in [RARE, FREQUENT]: raced(run, what, where, False)
        raced(run, RARE, "tree", True)
        print("load at the end", " ".join(f"{x:.1f}" for x in os.getloadavg()))


if __name__ == "__main__":
    main(*sys.argv[1:])
