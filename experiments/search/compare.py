"""Compares examples/search.wave with search.c, `rg` and `grep`, in time, work of all cores and peak memory.

    python3 experiments/search/compare.py > experiments/search/compare.out       # after `cargo build --release`, about a minute

Every program must print the same lines first, in the same order where it keeps one. Then each figure is the least of
ROUNDS runs, with the files in the memory of the system already. On Linux the tree is searched once more with none of its
bytes there, while names and folders stay, so TMPDIR has to be on a disk. `search.c` takes the same steps as the Wave program.

What the figures do not say by themselves:
- The number of cores is that of the threads that search. The Wave program lists folders, and opens and reads files, on
  helper threads, up to 64 whatever that number is, so on a tree of small files its first column is no run on one core. On
  Linux it goes to them with a file only if that is not in memory.
- On Linux a program starts with the peak memory of whoever starts it, so `/usr/bin/time`, which is small, tells that.
- `rg` looks for a rare byte of the text with vector code made by hand, and counts lines only up to a line that it shows.
  The two others count every line of a long file. C uses `memchr`, and Wave what is in `str_find` of src/runtime.h. `rg` searches one file on one thread.
- `rg` alone prints a tree in no order. With `--sort path` it does, on one thread.
- GNU grep stops at the first line when nobody reads it, so it prints into a pipe.
- `grep` has one thread, and turns bytes into characters of the language that is set.
"""
import glob, hashlib, os, platform, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.path.join(ROOT, "target", "release", "wave")
DRIVER = os.path.join(ROOT, "vendor", "libratev")
# The files that are searched are those of this commit, many times.
COMMIT, COPIES, ROUNDS = "09868ba", 10, 3
THREADS = [1, 2, 4, 8, os.cpu_count()]
RARE, FREQUENT = "source of truth", "return"
# As `wave build` has it, but for the number of cores.
FLAGS = ["-std=gnu11", "-O3", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536", "-mllvm", "-enable-constraint-elimination=false"]
RG = ["rg", "--no-ignore", "--no-config", "-F", "-n", "--with-filename", "--no-heading", "--color", "never"]


def do(*command, **more):
    return subprocess.run(command, check=True, timeout=120, stdout=subprocess.PIPE, **more).stdout


def files(at):
    pack = os.path.join(at, "pack")
    do("git", "-C", ROOT, "archive", "-o", pack, COMMIT)
    for i in range(COPIES):
        os.makedirs(os.path.join(at, "tree", f"copy{i}"))
        do("tar", "-xf", pack, "--exclude", ".*", "-C", os.path.join(at, "tree", f"copy{i}"))
    paths = [p for p in sorted(glob.glob(os.path.join(at, "tree", "**"), recursive=True)) if os.path.isfile(p) and not os.path.islink(p)]
    size = 0
    with open(os.path.join(at, "file"), "wb") as one:
        for _ in range(5):
            for p in paths:
                data = open(p, "rb").read()
                if b"\0" not in data:
                    size += one.write(data)
    return len(paths), sum(map(os.path.getsize, paths)), size


def programs(at, cpu=[]):
    """Builds them, with flags of the compiler that say for which processor."""
    c, wave = os.path.join(at, "c"), os.path.join(at, "wave")
    do("clang", *cpu, "-O3", "-std=gnu11", os.path.join(HERE, "search.c"), "-lpthread", "-o", c)
    do(WAVE, "build", os.path.join(ROOT, "examples", "search.wave"), "-o", wave + ".c")
    parts = ["common", "socket", "posix", "version", *(["epoll", "uring"] if sys.platform == "linux" else ["kqueue"])]
    do("clang", *cpu, "-std=gnu11", "-O3", "-w", "-c", *(os.path.join(DRIVER, p + ".c") for p in parts), cwd=at)
    for n in THREADS:
        do("clang", *cpu, *FLAGS, f"-DWAVE_CORES={n}", wave + ".c", *(os.path.join(at, p + ".o") for p in parts), "-lm", "-lpthread", "-o", f"{wave}{n}")
    return {"Wave": lambda n, what, where: [f"{wave}{n}", what, where], "C": lambda n, what, where: [c, str(n), what, where],
            "rg": lambda n, what, where: [*RG, "-j", str(n), what, where]}


def forget(where):
    """Leaves nothing of these files in the memory of the system."""
    os.sync()
    for folder, _, names in os.walk(where):
        for name in names:
            f = os.open(os.path.join(folder, name), os.O_RDONLY | os.O_NOFOLLOW) if not os.path.islink(os.path.join(folder, name)) else None
            if f is not None:
                os.posix_fadvise(f, 0, 0, os.POSIX_FADV_DONTNEED)
                os.close(f)


def measured(command, rounds, cold=None):
    """Seconds, seconds of all cores, and MB."""
    runs = []
    for _ in range(rounds):
        if cold:
            forget(cold)
        start = time.perf_counter()
        run = subprocess.Popen(command, stdout=subprocess.DEVNULL)
        _, status, used = os.wait4(run.pid, 0)
        assert os.waitstatus_to_exitcode(status) == 0, command
        runs.append((time.perf_counter() - start, used.ru_utime + used.ru_stime, used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)))
    seconds, work, memory = [min(r) for r in zip(*runs)]
    if sys.platform == "linux":
        if cold:
            forget(cold)
        subprocess.run(["/usr/bin/time", "-f", "%M", "-o", "memory", *command], check=True, timeout=120, stdout=subprocess.DEVNULL)
        memory = int(open("memory").read()) / (1 << 10)
    return seconds, work, memory


def main():
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as at:
        count, small, large = files(at)
        run = programs(at)
        os.chdir(at)
        print(f"{count} files with {small / 1e6:.0f} MB, and one file with {large / 1e6:.0f} MB; {platform.system()} {platform.machine()}, {os.cpu_count()} cores, load", " ".join(f"{x:.1f}" for x in os.getloadavg()))
        print("Milliseconds, then (all cores together), then MB at most")
        for where in ["tree", "file"]:
            for name, what in [("rare", RARE), ("frequent", FREQUENT)]:
                sorted_rg, grep = [*RG, "--sort", "path", what, where], ["sh", "-c", "/usr/bin/grep -rnHIF \"$@\" | cat", "sh", what, where]
                wanted = do(*run["C"](THREADS[-1], what, where))
                for n in THREADS:
                    assert do(*run["Wave"](n, what, where)) == wanted, n
                assert do(*sorted_rg) == wanted
                assert sorted(do(*run["rg"](THREADS[-1], what, where)).split(b"\n")) == sorted(do(*grep).split(b"\n")) == sorted(wanted.split(b"\n"))
                print(f"\n{where}, {name}, {wanted.count(b'\n')} lines{'':8}" + "".join(f"{n:>22}" for n in THREADS))
                for language, command in run.items():
                    row = [measured(command(n, what, where), ROUNDS) for n in THREADS]
                    print(f"{language:30}" + "".join(f"{f'{t * 1000:.0f} ({all * 1000:.0f}) {m:.0f}':>22}" for t, all, m in row), flush=True)
                for name, command, rounds in [("rg --sort path, one thread", sorted_rg, 2), ("grep, one thread", grep, 1)]:
                    t, all, m = measured(command, rounds)
                    print(f"{name:30}{f'{t * 1000:.0f} ({all * 1000:.0f}) {m:.0f}':>22}", flush=True)
        if sys.platform == "linux":
            print(f"\ntree, rare, not in memory{'':5}" + "".join(f"{n:>22}" for n in THREADS))
            for language, command in run.items():
                row = [measured(command(n, RARE, "tree"), ROUNDS, "tree") for n in THREADS]
                print(f"{language:30}" + "".join(f"{f'{t * 1000:.0f} ({all * 1000:.0f}) {m:.0f}':>22}" for t, all, m in row), flush=True)
        print("\nload at the end", " ".join(f"{x:.1f}" for x in os.getloadavg()))


if __name__ == "__main__":
    main()
