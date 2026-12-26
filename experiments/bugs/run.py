#!/usr/bin/env python3
"""Runs every bug program and compares what happens with the table below. Exits 1 on any difference.

    cargo build -j 2 && python3 experiments/bugs/run.py > experiments/bugs/run.out

Each program runs in a new temporary copy of its folder. A Wave program that runs is run twice, interpreted and compiled
with `--sanitize`, and both must stop the same way and print the same. At most two jobs run at once, and every program
has a timeout.
"""
import os, re, resource, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent.parent / "tools"))
import cache

WAVE = HERE.parent.parent / "target/debug/wave"
JOBS = 2
TRAPPED = 101

# What a row expects, by its first word:
#   refused CODE      `check` refuses it, and CODE is the first error
#   later             E0001 for a feature of a later version, before the rest is checked
#   checks            accepted; not run
#   runs TEXT         exit 0 and TEXT in the output, interpreted and compiled, with the same output
#   trap TEXT         a trap whose message holds TEXT, interpreted and compiled
#   compiled TEXT     only compiled (it calls C): TEXT in what it prints, whatever the exit
#   timed leaks|flat  compiled, and timed with a guess wrong at the first and at the last byte
#   c SAN TEXT        C compiled with Clang and SAN (address, thread, none); TEXT in what it prints
#   rust TEXT         safe Rust; TEXT in what it prints
# The class is what the row shows about the bug: refused, trap, signature, survives, later, fixed or evidence.
ROWS = [
    ("heartbleed", "bug.c", "c address heap-buffer-overflow", "evidence"),
    ("heartbleed", "bug.wave", "trap 3..1003 is outside a length of 7", "trap"),
    ("heartbleed", "bug_reused.wave", "runs reply: hi=hunter2!!", "survives"),
    ("heartbleed", "bug_ffi.wave", "refused E0802", "refused"),
    ("heartbleed", "bug_ffi_vacuous.wave", "refused E0802", "refused"),
    ("heartbleed", "bug_ffi_weak.wave", "compiled AddressSanitizer: stack-buffer-overflow", "survives"),
    ("heartbleed", "fixed.wave", "runs lying: false, honest: 5 bytes", "fixed"),
    ("baron_samedit", "bug.c", "c address heap-buffer-overflow", "evidence"),
    ("baron_samedit", "bug.wave", "trap index 3 is outside a length of 3", "trap"),
    ("baron_samedit", "bug_buf.wave", "trap `push` on a full `buf` of 2", "trap"),
    ("baron_samedit", "fixed.wave", "runs ab\\", "fixed"),
    ("libwebp", "bug.c", "c address heap-buffer-overflow", "evidence"),
    ("libwebp", "bug.wave", "trap index 256 is outside a length of 256", "trap"),
    ("libwebp", "bug_vec.wave", "runs table of 384 entries; the code 1xxxxxxx decodes as 1", "survives"),
    ("libwebp", "fixed.wave", "runs bad: none, good: some(256)", "fixed"),
    ("binder_uaf", "bug.c", "c address heap-use-after-free", "evidence"),
    ("binder_uaf", "bug.wave", "trap this handle is stale", "trap"),
    ("binder_uaf", "bug_reused.wave", "trap this handle is stale", "trap"),
    ("binder_uaf", "bug_ref.wave", "refused E0201", "refused"),
    ("binder_uaf", "bug_held.wave", "refused E0312", "refused"),
    ("binder_uaf", "fixed.wave", "runs cleaned up, 0 threads left", "fixed"),
    ("double_free", "bug.c", "c address attempting double-free", "evidence"),
    ("double_free", "bug.wave", "refused E0214", "refused"),
    ("double_free", "bug_close.wave", "refused E0214", "refused"),
    ("double_free", "bug_pool.wave", "trap this handle is stale", "trap"),
    ("double_free", "fixed.wave", "runs raster of 4", "fixed"),
    ("realloc_iterator", "bug.c", "c address heap-use-after-free", "evidence"),
    ("realloc_iterator", "bug.wave", "refused E0312", "refused"),
    ("realloc_iterator", "bug_for.wave", "refused E0312", "refused"),
    ("realloc_iterator", "bug_entry.wave", "refused E0312", "refused"),
    ("realloc_iterator", "bug_index.wave", "runs charged cat", "survives"),
    ("realloc_iterator", "fixed.wave", "runs 42", "fixed"),
    ("stale_handle", "bug.c", "c none length of the text: 2147483647", "evidence"),
    ("stale_handle", "bug.wave", "trap this handle is stale", "trap"),
    ("stale_handle", "bug_wrong_pool.wave", "runs guest is admin: true", "survives"),
    ("stale_handle", "bug_store.wave", "runs z", "survives"),
    ("stale_handle", "bug_store_types.wave", "refused E0110", "refused"),
    ("stale_handle", "fixed.wave", "runs the text is gone", "fixed"),
    ("stagefright", "bug.c", "c address heap-buffer-overflow", "evidence"),
    ("stagefright", "bug.wave", "trap 357913942 * 12 does not fit in `u32`", "trap"),
    ("stagefright", "bug_wrap.wave", "trap `push` on a full `buf` of 0", "trap"),
    ("stagefright", "bug_trunc.wave", "trap `push` on a full `buf` of 1", "trap"),
    ("stagefright", "bug_signed.wave", "trap a `buf` cannot hold -56 values", "trap"),
    ("stagefright", "fixed.wave", "runs none and some(120)", "fixed"),
    ("uninit_leak", "bug.c", "c none hunter2", "evidence"),
    ("uninit_leak", "bug.wave", "refused E0105", "refused"),
    ("uninit_leak", "bug_var.wave", "refused E0002", "refused"),
    ("uninit_leak", "bug_buf.wave", "trap index 2 is outside a length of 2", "trap"),
    ("uninit_leak", "bug_reused.wave", "runs to guest: ok pw=hunter2", "survives"),
    ("uninit_leak", "fixed.wave", "runs to guest: ok", "fixed"),
    ("null_deref", "bug.c", "c address SEGV on unknown address", "evidence"),
    ("null_deref", "bug.wave", "refused E0110", "refused"),
    ("null_deref", "bug_c.wave", "compiled `getenv` gave back null, and its result is no `option`", "trap"),
    ("null_deref", "fixed.wave", "runs none some(host)", "fixed"),
    ("dirtycow", "bug.c", "c thread data race", "evidence"),
    ("dirtycow", "bug.wave", "refused E0312", "refused"),
    ("dirtycow", "bug_par.wave", "refused E0710", "refused"),
    ("dirtycow", "fixed.wave", "runs original 0, own 82", "fixed"),
    ("await_race", "bug.c", "c thread balance -60", "evidence"),
    ("await_race", "bug.wave", "refused E0312", "refused"),
    ("await_race", "bug_spawn_check.wave", "refused E0312", "refused"),
    ("await_race", "bug_owner.wave", "runs balance -60", "survives"),
    ("await_race", "bug_file.wave", "runs took 160 of 200, balance 120", "survives"),
    ("await_race", "bug_atomic.wave", "runs took 160 of 100, balance 20", "survives"),
    ("await_race", "fixed.wave", "runs balance 20", "fixed"),
    ("toctou_symlink", "bug.c", "c none read the secret through a link [1-9]", "evidence"),
    ("toctou_symlink", "bug.wave", "runs read the secret through a link [1-9]", "survives"),
    ("toctou_symlink", "bug_folder.wave", "runs read the secret through a link [1-9]", "survives"),
    ("toctou_symlink", "fixed.wave", "runs read the secret through a link 0 times, and the files", "fixed"),
    ("deadlock", "bug.c", "c none deadlocked: still waiting after 2 s", "evidence"),
    ("deadlock", "bug.wave", "trap `recv` at 9:29; senders are held by task 2", "trap"),
    ("deadlock", "bug_kept_sender.wave", "trap senders are held by the main task", "trap"),
    ("deadlock", "bug_lock.wave", "later", "later"),
    ("deadlock", "fixed.wave", "runs sum 3", "fixed"),
    ("regresshion", "bug.c", "c none heap corrupted after", "evidence"),
    ("regresshion", "bug.wave", "later", "later"),
    ("regresshion", "fixed.wave", "runs Timeout before authentication", "fixed"),
    ("log4shell", "bug.wave", "refused E0502", "refused"),
    ("log4shell", "bug_declared.wave", "runs [info] // The logger declares", "signature"),
    ("log4shell", "bug_net.wave", "checks", "signature"),
    ("log4shell", "fixed.wave", "runs [info] ${file:bug.wave}", "fixed"),
    ("path_traversal", "bug.c", "c none served: pw=hunter2", "evidence"),
    ("path_traversal", "bug.wave", "runs served: pw=hunter2", "survives"),
    ("path_traversal", "bug_command.wave", "refused E0110", "refused"),
    ("path_traversal", "bug_shell.wave", "runs pw=hunter2", "survives"),
    ("path_traversal", "fixed.wave", "runs served: denied, denied, welcome", "fixed"),
    ("path_traversal", "fixed_command.wave", "runs hello you; cat secret.txt", "fixed"),
    ("goto_fail", "bug.c", "c none forged signature: accepted", "evidence"),
    ("goto_fail", "bug.wave", "refused E0123", "refused"),
    ("goto_fail", "bug_ignored.wave", "refused E0115", "refused"),
    ("goto_fail", "bug_discarded.wave", "runs forged signature accepted: true", "survives"),
    ("goto_fail", "bug_swallowed.wave", "refused E0115", "refused"),
    ("goto_fail", "bug_ignored_failure.wave", "runs forged signature accepted: true", "survives"),
    ("goto_fail", "fixed.wave", "runs forged signature: err(bad_signature)", "fixed"),
    ("xz_backdoor", "bug.c", "c none attacker key accepted", "evidence"),
    ("xz_backdoor", "bug.wave", "refused E0502", "refused"),
    ("xz_backdoor", "bug_declared.wave", "checks", "signature"),
    ("xz_backdoor", "bug_ffi.wave", "checks", "signature"),
    ("xz_backdoor", "fixed.wave", "runs 4 bytes", "fixed"),
    ("deep_recursion", "bug.c", "c address stack-overflow", "evidence"),
    ("deep_recursion", "bug.wave", "trap the stack is full", "trap"),
    ("deep_recursion", "bug.rs", "rust has overflowed its stack", "evidence"),
    ("deep_recursion", "fixed.wave", "runs deep: none, shallow: some(2)", "fixed"),
    ("timing_leak", "bug.c", "c none the time leaks the prefix", "evidence"),
    ("timing_leak", "bug.wave", "timed leaks", "survives"),
    ("timing_leak", "fixed.wave", "timed flat", "fixed"),
]

# Started beside a program, for as long as it runs.
HELPERS = {("toctou_symlink", file): "swap" for file in ("bug.wave", "bug_folder.wave", "fixed.wave")}
SANITIZERS = {"address": ["-fsanitize=address"], "thread": ["-fsanitize=thread"], "none": []}


# These start other programs, which none can that runs with a seed.
UNSEEDED = [("path_traversal", "bug_shell.wave"), ("path_traversal", "fixed_command.wave")]


def run(cmd, cwd, timeout=60, seed={"WAVE_SEED": "0"}):
    try:
        p = subprocess.run(["nice"] + cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, env={**os.environ, **seed})
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", "", ""


def found(pattern, text):
    return re.search(re.escape(pattern).replace(r"\[1\-9\]", "[1-9]"), text) is not None


def with_helper(row, cwd, job):
    name = HELPERS.get(row[:2])
    if not name:
        return job()
    sys.path.insert(0, str(cwd))
    stop = __import__(name).start(str(cwd))
    try:
        return job()
    finally:
        stop()
        sys.path.remove(str(cwd))
        sys.modules.pop(name, None)


def wave_run(row, cwd, args):
    """Interpreted, then compiled with sanitizers: tasks in the same order, on simulated time. Returns (exit, output) of each."""
    file = row[1]
    order, seed = ([], {}) if row[:2] in UNSEEDED else (["--seed", "0"], {"WAVE_SEED": "0"})
    i = with_helper(row, cwd, lambda: run([str(WAVE), "run", *order, file] + args, cwd, seed=seed))
    b = run([str(WAVE), "build", file, "-o", "prog", "--sanitize"], cwd, 120)
    if b[0] != 0:
        return i, ("build failed", b[1] + b[2])
    c = with_helper(row, cwd, lambda: run(["./prog"] + args, cwd, seed=seed))
    return i, c


def timed(cwd, file):
    b = run([str(WAVE), "build", file, "-o", "prog"], cwd, 120)
    if b[0] != 0:
        return None
    # The time the program itself takes, since waiting for a core would hide the leak. Turn about, so that other work on
    # the computer slows both alike. Linux only guesses how a short time divides between the program and the system.
    def used():
        r = resource.getrusage(resource.RUSAGE_CHILDREN)
        return r.ru_utime + r.ru_stime
    best = {}
    for _ in range(9):
        for name, guess in (("early", "x" + "s" * 3999), ("late", "s" * 3999 + "x")):
            before = used()
            subprocess.run(["./prog", guess], cwd=cwd, timeout=60)
            best[name] = min(best.get(name, 60), used() - before)
    return best["late"] / best["early"]


def judge(row, cwd):
    """What happened, in words, and whether it is what the row expects."""
    folder, file, expect, _ = row
    kind, _, rest = expect.partition(" ")
    if kind == "c":
        san, _, text = rest.partition(" ")
        b = run(["clang", "-g", "-O0", "-w", file, "-o", "prog"] + SANITIZERS[san], cwd, 120)
        if b[0] != 0:
            return "does not compile", False
        code, out, err = run(["./prog"], cwd, 15)
        return f"exit {code}", found(text, out + err)
    if kind == "rust":
        b = run(["rustc", "-O", file, "-o", "prog"], cwd, 120)
        code, out, err = run(["./prog"], cwd, 15) if b[0] == 0 else ("no build", "", "")
        return f"exit {code}", found(rest, out + err)
    code, out, err = run([str(WAVE), "check", file], cwd)
    said = out + err
    first = re.search(r": (E\d{4}) ", said)
    if kind in ("refused", "later", "checks"):
        got = first.group(1) if first else ("accepted" if code == 0 else f"exit {code}")
        if kind == "refused":
            return got, code != 0 and got == rest
        if kind == "checks":
            return got, code == 0
        return got, got == "E0001"
    if code != 0:
        return f"refused {first.group(1) if first else code}", False
    if kind == "timed":
        ratio = timed(cwd, file)
        if ratio is None:
            return "does not build", False
        return f"{ratio:.1f}x slower when the guess is right longer", (ratio > 3) == (rest == "leaks")
    if kind == "compiled":
        b = run([str(WAVE), "build", file, "-o", "prog", "--sanitize"], cwd, 120)
        code, out, err = run(["./prog"], cwd) if b[0] == 0 else ("no build", "", "")
        return f"compiled: exit {code}", found(rest, out + err)
    (icode, iout, ierr), (ccode, cout, *cerr) = wave_run(row, cwd, [])
    cerr = cerr[0] if cerr else ""
    want = 0 if kind == "runs" else TRAPPED
    where = iout if kind == "runs" else ierr
    cwhere = cout if kind == "runs" else cerr
    # Interpreted and compiled runs agree on how they stop; output agrees except where races decide it.
    same = icode == ccode and (iout == cout or row[:2] in HELPERS)
    ok = icode == want and found(rest, where) and found(rest, cwhere) and same
    return f"interpreted exit {icode}, compiled exit {ccode}{'' if same else ', and they differ'}", ok


def one(row):
    with tempfile.TemporaryDirectory(prefix="wave-bugs-") as tmp:
        cwd = Path(tmp) / row[0]
        shutil.copytree(HERE / row[0], cwd)
        try:
            return judge(row, cwd)
        except Exception as e:  # a broken row is a difference too
            return f"error: {e}", False


def main():
    if not WAVE.exists():
        sys.exit("build the compiler first: cargo build -j 2")
    with ThreadPoolExecutor(JOBS) as pool:
        results = list(pool.map(one, ROWS))
    wrong, classes = 0, {}
    print(f"{'program':<38} {'class':<10} {'expected':<46} what happened")
    for (folder, file, expect, cls), (got, ok) in zip(ROWS, results):
        wrong += not ok
        classes[cls] = classes.get(cls, 0) + 1
        print(f"{folder + '/' + file:<38} {cls:<10} {expect[:46]:<46} {got}{'' if ok else '   <-- DIFFERENT'}")
    print()
    print("rows per class: " + ", ".join(f"{k} {v}" for k, v in sorted(classes.items())))
    print(f"{len(ROWS) - wrong} of {len(ROWS)} as expected")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
