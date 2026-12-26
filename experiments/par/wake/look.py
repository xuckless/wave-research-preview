#!/usr/bin/env python3
"""A trial: may a thread that has nothing left to do look at its inbox for some microseconds more before it sleeps?

  python3 experiments/par/wake/look.py [ROUNDS]     look.wave with 0, 1, 2 and 5 us of looking. The least of ROUNDS, or 5

It puts the looking into a copy of the C. `cargo build` comes first. look.out has what came out, and why it was left out.
"""
import os, re, resource, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
FLAGS = ["-std=gnu11", "-O3", "-w", "-fno-strict-aliasing", "-fno-finite-loops", "-ffp-contract=off"]
BEFORE = "  bool rests = !x->timers.len && !x->io.out;\n"
LOOK = """  for (int64_t until = wave_clock() + LOOK; wave_clock() < until;) {
    for (int i = 0; i < 16; i++) if (atomic_load_explicit(&x->inbox, memory_order_relaxed)) { wave_read_notes(x); return; }
  }
"""
PARTS = ["common", "socket", "posix", "version", *(["epoll", "uring"] if sys.platform == "linux" else ["kqueue"])]

with tempfile.TemporaryDirectory() as room:
    text = os.path.join(room, "look.c")
    subprocess.run([WAVE, "build", os.path.join(HERE, "look.wave"), "-o", text], check=True)
    c = open(text).read()
    assert c.count(BEFORE) == 1
    subprocess.run(["clang", *FLAGS, "-c", *(os.path.join(ROOT, "vendor", "libratev", p + ".c") for p in PARTS)], cwd=room, check=True)
    driver = [os.path.join(room, p + ".o") for p in PARTS]
    least, rounds = {}, int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for us in (0, 1, 2, 5):
        source = c.replace(BEFORE, BEFORE + LOOK) if us else c
        subprocess.run(["clang", *FLAGS, f"-DLOOK={us * 1000}", "-x", "c", "-", "-x", "none", *driver, "-lm", "-o", os.path.join(room, str(us))], input=source, text=True, check=True)
    for _ in range(rounds):
        for us in (0, 1, 2, 5):
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            out = subprocess.run([os.path.join(room, str(us))], capture_output=True, text=True, check=True, timeout=60).stdout
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            row = [int(n) for n in re.findall(r"(\d+) ns", out)] + [round((after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime) * 1000)]
            least[us] = [min(a, b) for a, b in zip(least.get(us, row), row)]
print(f"load {os.getloadavg()[0]:.1f}, least of {rounds} rounds")
print("steps of work           0             1,000            10,000       processor time")
print("            there and back  relay   the same two      the same two      of it all")
for us, (a, b, c, d, e, f, cpu) in least.items():
    print(f"look {us} us {a:10} ns {b:5} ns {c:6} ns {d:5} ns {e:6} ns {f:6} ns {cpu:8} ms")
