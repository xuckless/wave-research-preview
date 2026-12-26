#!/usr/bin/env python3
"""`await par for` against Go, tokio and C with epoll: naps, and examples/cores.wave with the same server in the others.

  python3 experiments/par/server/compare.py [ROUNDS]     5 rounds, a quarter of an hour. compare.out has what came out

For Linux, with Go, Cargo and Clang; `cargo build --release` comes first. Cargo may fetch tokio. The servers get the CPUs
of SERVERS and visit.c those of VISITORS, so set both for the machine: ours has two threads on each of CPUs 0-15.
"""
import os, re, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "release", "wave"))
SERVERS = {1: "0", 4: "0,2,4,6", 8: "0,2,4,6,8,10,12,14", 20: "0-19"}
VISITORS, VISITOR_THREADS, CONNECTIONS, SECONDS = "20-27", "8", "64", "2"
# Whose program, and which driver of libratev it is to take.
WHO = {"Wave": ("wave", None), "Wave, epoll": ("wave", "epoll"), "Go": ("go", None), "tokio": ("tokio", None), "C": ("c", None)}
# One request in so many has 50 times the work, and on how many threads each kind is served.
KINDS = {"even": ([], [1, 4, 8, 20]), "one in 50 has 50 times the work": (["50"], [4, 8, 20])}


def build(room):
    def run(*command, cwd=HERE, **env):
        subprocess.run(command, cwd=cwd, check=True, env={**os.environ, **env}, stdout=subprocess.DEVNULL)

    for name in ("naps", "serve"):
        run("clang", "-O3", "-march=x86-64-v3", "-pthread", name + ".c", "-o", f"{room}/{name}-c")
        run("go", "build", "-o", f"{room}/{name}-go", name + ".go", GOAMD64="v3")
    run("cargo", "build", "-q", "--release", cwd=os.path.join(HERE, "rust"), RUSTFLAGS="-Ctarget-cpu=x86-64-v3", CARGO_TARGET_DIR=f"{room}/rust")
    for name in ("naps", "serve"):
        os.rename(f"{room}/rust/release/{name}", f"{room}/{name}-tokio")
    run(WAVE, "build", "naps.wave", "--cpu", "x86-64-v3", "-o", f"{room}/naps-wave")
    run(WAVE, "build", f"{ROOT}/examples/cores.wave", "--cpu", "x86-64-v3", "-o", f"{room}/serve-wave")
    run("clang", "-O3", "-pthread", f"{HERE}/../visit.c", "-o", f"{room}/visit")


def started(room, what, who, threads):
    program, driver = WHO[who]
    env = {**os.environ, **({"RATEV_BACKEND": driver} if driver else {})}
    args = [str(threads)] if (what, program) == ("serve", "wave") else []
    return subprocess.Popen(["taskset", "-c", SERVERS[threads], f"{room}/{what}-{program}", *args], stdout=subprocess.PIPE, text=True, env=env)


def naps(room, rounds):
    print("4,000 naps of 1 ms, 16 at once for each thread. ms: the best of 5 loops, and the first")
    for threads in SERVERS:
        print(f"{threads} threads, at best {4000 / 16 / threads:.1f}")
        for who in WHO:
            loops = [[int(x) / 1000 for x in started(room, "naps", who, threads).communicate()[0].split()] for _ in range(rounds)]
            print(f"  {who:12}{statistics.median(map(min, loops)):8.1f}{statistics.median(l[0] for l in loops):8.1f}", flush=True)


def visited(room, who, threads, more):
    with started(room, "serve", who, threads) as server:
        try:
            port = server.stdout.readline().split()[1]
            said = subprocess.run(["taskset", "-c", VISITORS, f"{room}/visit", port, CONNECTIONS, VISITOR_THREADS, SECONDS, *more], capture_output=True, text=True, check=True, timeout=60).stdout
            most = re.search(r"VmHWM:\s+(\d+)", open(f"/proc/{server.pid}/status").read())[1]
        finally:
            server.kill()
    numbers = [float(x) for x in re.findall(r"(\d+) (?:answers|us)", said)]
    return [*numbers, int(most) / 1024]


def servers(room, rounds):
    for kind, (more, counts) in KINDS.items():
        times = ["middle", "99th", *(["slowest", "99th of the short"] if more else [])]
        print(f"\n{kind}: answers a second, the median, least and most of {rounds}; medians of {', '.join(times)} in us, and of the most memory in MiB")
        for threads in counts:
            print(f"{threads} threads")
            got = {who: [] for who in WHO}
            for k in range(rounds):
                order = list(WHO)
                for who in order[k % len(order):] + order[:k % len(order)]:
                    got[who].append(visited(room, who, threads, more))
            for who, runs in got.items():
                answers, *rest = zip(*runs)
                rest = [statistics.median(x) for x in rest]
                print(f"  {who:12}{statistics.median(answers):9.0f}{min(answers):9.0f}{max(answers):9.0f}  " + "".join(f"{x:8.0f}" for x in rest[:-1]) + f"{rest[-1]:7.1f}", flush=True)


if __name__ == "__main__":
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    with tempfile.TemporaryDirectory() as room:
        build(room)
        print(f"load {os.getloadavg()[0]:.1f}, {os.cpu_count()} threads of the machine")
        naps(room, rounds)
        servers(room, rounds)
