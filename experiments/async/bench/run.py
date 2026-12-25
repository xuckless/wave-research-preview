#!/usr/bin/env python3
"""Measures the rivals of Wave's tasks: TCP echo, a small HTTP server, and tasks without io. Each number is the median
of several runs, taken in turn so that a slow spell of the computer falls on all of them. macOS and Linux. See README.md.

    python3 experiments/async/bench/run.py [--full] [--tasks] [--wave BINARY] > experiments/async/bench/run.out
"""
import argparse, json, os, platform, re, resource, select, shutil, signal, statistics, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
CLANG = ["clang", "-O3", "-Wall", "-Wextra"]
# name, tool it needs, how it is built, where it is run from, the flags as printed
PROGRAMS = [
    ("load", "clang", [*CLANG, HERE / "load.c", "-o", BUILD / "load"], HERE, "clang -O3"),
    ("c", "clang", [*CLANG, HERE / "server.c", "-o", BUILD / "server-c"], HERE, "clang -O3"),
    ("go", "go", ["go", "build", "-p", "2", "-o", BUILD / "server-go", "."], HERE / "go", "go build"),
    ("tokio", "cargo", ["cargo", "build", "-j", "2", "--locked", "--release", "--target-dir", BUILD / "rust"],
     HERE / "rust", "cargo build --release"),
]
BINARIES = {"load": BUILD / "load", "c": BUILD / "server-c", "go": BUILD / "server-go", "tokio": BUILD / "rust/release/server"}
# server, setting. `one`: one thread runs everything, as Wave's tasks do. `all`: the default on every core.
SERVERS = [("c", "one"), ("go", "one"), ("tokio", "one"), ("wave", "one"), ("c", "all"), ("go", "all"), ("tokio", "all")]
# mode, what it does, how many of what the time is for, and the sum it must say
TASKS = [("spawn", "spawn and join 1,000,000 tasks, 10,000 at a time", 1_000_000, "task", 1_000_000 * 999_999 // 2),
         ("channel", "1,000,000 numbers through a channel of 128, from one task to another", 1_000_000, "number", 1_000_000 * 999_999 // 2),
         ("wait", "100,000 tasks that each wait once, 400 at a time", 100_000, "task", 100_000),
         ("crowd", "100,000 tasks that each wait once, all at the same time", 100_000, "task", 100_000)]
WITH_TASKS = ("go", "tokio", "wave")
FORMS = {  # runs, warm up ms, measured ms, connections, sizes in bytes
    False: (3, 50, 150, [1, 64, 256], [64, 4096, 65536]),
    True: (7, 500, 2000, [1, 64, 256, 1000], [64, 4096, 65536]),
}
GENERATOR_THREADS = 4
TIMEOUT = 60  # seconds, for any one server or load run
MAC = sys.platform == "darwin"
MAXRSS = 1 if MAC else 1024  # the bytes that one of `ru_maxrss` stands for


def free_memory():
    """In percent."""
    if MAC:
        said = subprocess.run(["memory_pressure", "-Q"], capture_output=True, text=True, timeout=TIMEOUT).stdout
        free = re.search(r"free percentage: (\d+)%", said)
        return int(free[1]) if free else 100
    kib = dict(re.findall(r"^(\w+): +(\d+) kB", Path("/proc/meminfo").read_text(), re.M))
    return 100 * int(kib["MemAvailable"]) // int(kib["MemTotal"])


def wait_for_memory():
    """Waits while less than a fifth of memory is free."""
    while (free := free_memory()) < 20:
        print(f"waiting: {free}% of memory is free", file=sys.stderr)
        time.sleep(10)


def stop(process):
    """Stops a process that we started and returns what it used."""
    for sign in (signal.SIGTERM, signal.SIGKILL):
        os.kill(process.pid, sign)
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                process.returncode = status
                return usage
            time.sleep(0.001)
    raise RuntimeError("a process would not stop")


def line(process):
    if not select.select([process.stdout], [], [], TIMEOUT)[0]:
        raise RuntimeError("no answer in time")
    said = process.stdout.readline()
    if not said:
        process.wait(timeout=TIMEOUT)
        raise RuntimeError((process.stderr.read() if process.stderr else "") .strip() or "ended without an answer")
    return said


def exchange(binary, serve, setting, load, size, connections, threads, warm, measure):
    """One server, one load run. The server is stopped as soon as the numbers are out."""
    server = subprocess.Popen([binary, serve, setting], stdout=subprocess.PIPE, text=True)
    generator, usage = None, None
    try:
        port = int(line(server))
        generator = subprocess.Popen(
            [BINARIES["load"], *map(str, (port, server.pid, load, size, connections, threads, warm, measure))],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        result = json.loads(line(generator))
        usage = stop(server)
        if generator.wait(timeout=TIMEOUT):
            raise RuntimeError(generator.stderr.read().strip())
        result["peak_mib"] = usage.ru_maxrss * MAXRSS / 2**20
        return result
    finally:
        if usage is None and server.returncode is None:
            stop(server)
        if generator and generator.poll() is None:
            generator.kill()
            generator.wait()


def task(binary, mode, count, sum):
    started = time.monotonic()
    process = subprocess.Popen([binary, mode, "one"], stdout=subprocess.PIPE, text=True)
    usage = None
    try:
        # Whoever says the sum alone gets the time of the whole process, start and all.
        *seconds, total = line(process).split()
        seconds = seconds or [time.monotonic() - started]
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = status
        if status or int(total) != sum:
            raise RuntimeError(f"wrong sum {total}")
        return {"ns": float(seconds[0]) * 1e9 / count, "cpu_ms": (usage.ru_utime + usage.ru_stime) * 1e3, "peak_mib": usage.ru_maxrss * MAXRSS / 2**20}
    finally:
        if usage is None and process.returncode is None:
            stop(process)


def build(wave, wanted):
    """The programs that can be run, and prints why the others cannot."""
    BUILD.mkdir(exist_ok=True)
    ready = {}
    for name, tool, command, folder, _ in PROGRAMS:
        if name not in wanted:
            continue
        if not shutil.which(tool):
            print(f"{name}: skipped, {tool} is not installed")
            continue
        wait_for_memory()
        done = subprocess.run(command, cwd=folder, capture_output=True, text=True, timeout=600)
        if done.returncode:
            print(f"{name}: skipped, it did not build:")
            print("\n".join(done.stderr.replace(str(Path.home()), "~").splitlines()[-5:]))
        else:
            ready[name] = BINARIES[name]
    if wave:
        ready["wave"] = Path(wave).resolve()
    else:
        print("wave: skipped, no binary yet (--wave BINARY)")
    return ready


def describe():
    def first(*command):
        return subprocess.run(command, capture_output=True, text=True, timeout=TIMEOUT).stdout.split("\n")[0] if shutil.which(command[0]) else "not installed"

    memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") / 2**30
    system = f"macOS {platform.mac_ver()[0]}" if MAC else f"Linux {platform.release()}"
    print(f"{system}, {platform.machine()}, {os.cpu_count()} cores, {memory:.0f} GiB")
    print(f"{first('clang', '--version')}; {first('go', 'version')}; {first('rustc', '--version')}")
    locked = dict(re.findall(r'name = "(tokio|hyper)"\nversion = "([^"]+)"', (HERE / "rust/Cargo.lock").read_text()))
    print(f"tokio {locked.get('tokio')}, hyper {locked.get('hyper')}")
    print("flags: " + ", ".join(f"{name}: {flags}" for name, *_, flags in PROGRAMS))


def table(head, rows):
    rows = [row + [""] * (len(head) - len(row)) for row in rows]
    widths = [max(len(str(row[i])) for row in [head, *rows]) for i in range(len(head))]
    for row in [head, *rows]:
        print("  ".join(str(cell).ljust(w) if i < 2 else str(cell).rjust(w) for i, (cell, w) in enumerate(zip(row, widths))).rstrip())


def measure(cells, runs, once):
    """`once` for every cell, `runs` times over. A cell that fails keeps the reason instead."""
    results = {cell: [] for cell in cells}
    for _ in range(runs):
        for cell in cells:
            if isinstance(results[cell], str):
                continue
            try:
                wait_for_memory()
                results[cell].append(once(cell))
            except (RuntimeError, ValueError, OSError, subprocess.TimeoutExpired) as failure:
                results[cell] = f"failed: {failure}"
    return results


def median(results, key):
    return statistics.median(result[key] for result in results)


def spread(results, key):
    values = [result[key] for result in results]
    return f"{100 * (max(values) - min(values)) / statistics.median(values):.0f}%"


def main():
    options = argparse.ArgumentParser()
    options.add_argument("--full", action="store_true", help="more runs, longer windows, and 1,000 connections")
    options.add_argument("--tasks", action="store_true", help="only the tests without io, which leave the network alone")
    options.add_argument("--wave", metavar="BINARY", help="Wave's program, run as the others are")
    options = options.parse_args()
    runs, warm, window, connections, sizes = FORMS[options.full]

    os.nice(10)  # everything started from here inherits it
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    if soft < 4096:  # this process and its children only
        resource.setrlimit(resource.RLIMIT_NOFILE, (min(4096, hard) if hard != resource.RLIM_INFINITY else 4096, hard))

    started, before = time.monotonic(), os.getloadavg()
    print(f"{'full' if options.full else 'quick'} form: median of {runs} runs" + ("" if options.tasks else f", {window} ms measured after {warm} ms of warm up"))
    print(f"load before: {before[0]:.1f} {before[1]:.1f} {before[2]:.1f}")
    if before[0] > os.cpu_count() / 4:
        print("MEASURED ON A BUSY COMPUTER. A trial only: repeat on an idle one before quoting any number.")
    describe()
    ready = build(options.wave, WITH_TASKS if options.tasks else BINARIES)
    servers = [(name, setting) for name, setting in SERVERS if name in ready]
    failed, retries = [], 0

    def threads(count):
        return min(count, GENERATOR_THREADS)

    if "load" in ready and "c" in ready:
        try:
            exchange(ready["c"], "wrong", "one", "echo", 64, 1, 1, warm, window)
            sys.exit("the load generator accepted a spoiled echo; nothing it says can be trusted")
        except RuntimeError as failure:
            if "wrong bytes echoed" not in str(failure):
                raise
        print("\nchecked first: a server that spoils one byte of an echo is refused")

    if "load" in ready:
        cases = [("echo", size, count) for size in sizes for count in connections] + [("http", 0, count) for count in connections]
        cells = [(case, server) for case in cases for server in servers]

        def once(cell):
            (load, size, count), (name, setting) = cell
            return exchange(ready[name], load, setting, load, size, count, threads(count), warm, window)

        results = measure(cells, runs, once)
        head = ["server", "cores", "requests/s", "spread", "p50 us", "p99 us", "server CPU: cores", "us/request", "peak MiB", "generator"]
        for case in cases:
            load, size, count = case
            print(f"\n{load}, {f'{size} B messages, ' if size else ''}{count} connection{'s' if count > 1 else ''}")
            rows = []
            for name, setting in servers:
                got = results[case, (name, setting)]
                if isinstance(got, str):
                    failed.append(f"{load} {size} {count}, {name} {setting}, {got}")
                    rows.append([name, setting, "failed"])
                    continue
                retries += sum(result["retries"] for result in got)
                rows.append([name, setting, f"{median(got, 'rate'):,.0f}", spread(got, "rate"), f"{median(got, 'p50_us'):.0f}",
                             f"{median(got, 'p99_us'):.0f}", f"{median(got, 'server_cores'):.2f}", f"{median(got, 'cpu_us'):.1f}",
                             f"{median(got, 'peak_mib'):.1f}", f"{100 * median(got, 'busiest'):.0f}%"]
                            + ([f"{got[0]['reply_bytes']} B"] if load == "http" else []))
            table(head + (["reply"] if load == "http" else []), rows)

        print("\nis the generator the limit? the same servers, more generator threads")
        cells = [(size, name, setting, count) for size in (sizes[0], sizes[-1]) for name, setting in servers
                 if name == "c" for count in (2, 4, 8)]
        results = measure(cells, runs, lambda c: exchange(ready[c[1]], "echo", c[2], "echo", c[0], 64, c[3], warm, window))
        rows = []
        for size, name, setting, count in cells:
            got = results[size, name, setting, count]
            if isinstance(got, str):
                failed.append(f"generator check {size} {count}, {name} {setting}, {got}")
                rows.append([name, setting, size, count, "failed"])
                continue
            retries += sum(result["retries"] for result in got)
            rows.append([name, setting, size, count, f"{median(got, 'rate'):,.0f}", f"{100 * median(got, 'busiest'):.0f}%",
                         f"{median(got, 'server_cores'):.2f}"])
        table(["server", "cores", "bytes", "threads", "requests/s", "busiest thread", "server cores"], rows)

    for mode, what, count, unit, total in TASKS:
        print(f"\n{what}, one core")
        names = [name for name in WITH_TASKS if name in ready]
        results = measure(names, runs, lambda name: task(ready[name], mode, count, total))
        rows = []
        for name in names:
            got = results[name]
            if isinstance(got, str):
                failed.append(f"{mode}, {name}, {got}")
                rows.append([name, "one", "failed"])
            else:
                rows.append([name, "one", f"{median(got, 'ns'):.0f}", spread(got, "ns"), f"{median(got, 'cpu_ms'):.0f}",
                             f"{median(got, 'peak_mib'):.1f}"])
        table(["program", "cores", f"ns per {unit}", "spread", "CPU ms", "peak MiB"], rows)

    after = os.getloadavg()
    print(f"\nconnections opened a second time: {retries}. failed cells: {len(failed)}.")
    for failure in failed:
        print(f"  {failure}")
    print(f"load after: {after[0]:.1f} {after[1]:.1f} {after[2]:.1f}. took {time.monotonic() - started:.0f} s.")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
