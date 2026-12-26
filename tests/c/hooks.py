#!/usr/bin/env python3
"""Runs hooks.c, which tests src/hook.h on its own: as programs have it, and under the sanitizers. Then it plants mistakes in
hook.h, each of which must be noticed by the row and the build that stand beside it. The programs in `hook/` run under the
thread sanitizer too, and with mistakes in the C that `wave` makes of them.

    cargo build && python3 tests/c/hooks.py
"""
import os, shutil, signal, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import alarm, cache

SOURCE = ROOT / "src"
DRIVER = ROOT / "vendor/libratev"
WAVE = Path(os.environ.get("WAVE") or ROOT / "target/debug/wave")
FLAGS = ["-std=gnu11", "-O2", "-g", "-w", "-fno-strict-aliasing"]
# With WAVE_CHECKED each block is one of `malloc`, so that the sanitizer sees what is used after it was freed.
BUILDS = {"plain": [], "address": ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-DWAVE_CHECKED"], "thread": ["-fsanitize=thread", "-DWAVE_CHECKED"]}
USED = "C called this while its context was in use, or after the call was over that lent it"
KIND = "C called this with the number of a hook that has another state"
# The rows of hooks.c and the trap that each ends with.
ROWS = {
    **dict.fromkeys(["in_turn", "many", "at_once", "crowded", "worn_out", "swapped", "forked", "copied", "late", "lent_well"]),
    "never": "the program has ended, and C is still inside a handler of a closed `hook` after 5 seconds",
    "lent_late": USED, "lent_twice": USED, "made_up": USED, "lent_other": KIND,
    "lent_elsewhere": "C called this on another thread than that of the call that lent its context",
    "lent_kept": "C came back, and is still inside a function that it was lent a context for",
}
# Threads that are forked away are none that the sanitizer knows, and a crowd takes it a minute.
NOT_IN = {("thread", "forked"), ("thread", "copied"), ("thread", "crowded")}

COMES_IN = "word + how, memory_order_acquire, memory_order_relaxed)"
FREES = "    h->drop(h->state);\n    wave_free(h->state, 1, h->size);\n"
# What it is, the text of hook.h, that with the mistake, and the build and the row that notice it.
MISTAKES = [
    ("a child goes on with the free places that it sees", "  atomic_store(&wave_hooks.free, 0);\n", "", "plain", "copied"),
    ("a child goes on in a chunk that others were taking from", "chunks ? chunks * HOOK_CHUNK : 1", "atomic_load(&wave_hooks.used)", "plain", "forked"),
    ("a child uses what another thread may have been changing", "(word & ~(uint64_t)HOOK_OPEN) + TOGETHER", "word", "plain", "forked"),
    ("a child frees what another thread may have been changing", "(word & ~(uint64_t)HOOK_OPEN) + TOGETHER", "word & ~(uint64_t)HOOK_OPEN", "plain", "forked"),
    ("a child is refused what it has lent itself", "      if (word & HOOK_OPEN && !h->size && pthread_equal(h->lender, pthread_self())) continue;\n", "", "plain", "forked"),
    ("a child waits for what is never freed", "  atomic_store(&wave_hooks.states, 0);\n", "", "plain", "forked"),
    ("whoever comes in does not wait for what others did", COMES_IN, COMES_IN.replace("acquire", "relaxed"), "thread", "many"),
    ("the state is in place after the hook is open", "word | HOOK_OPEN, memory_order_release)", "word | HOOK_OPEN, memory_order_relaxed)", "thread", "many"),
    ("who leaves does not tell what it did", "atomic_fetch_sub_explicit(&h->word, how, memory_order_acq_rel)", "atomic_fetch_sub_explicit(&h->word, how, memory_order_acquire)", "thread", "many"),
    ("the last one out does not see what the others did", "atomic_fetch_sub_explicit(&h->word, how, memory_order_acq_rel)", "atomic_fetch_sub_explicit(&h->word, how, memory_order_release)", "thread", "at_once"),
    ("who closes does not see what the others did", "~(uint64_t)HOOK_OPEN, memory_order_acq_rel)", "~(uint64_t)HOOK_OPEN, memory_order_relaxed)", "thread", "at_once"),
    ("the generation is not looked at", "HOOK_GENERATION(word) != HOOK_GENERATION(number) || ", "", "plain", "in_turn"),
    ("a place keeps its generation", "HOOK_GENERATION(word) + 1;", "HOOK_GENERATION(word);", "plain", "in_turn"),
    ("a closed hook lets them in", "|| !(word & HOOK_OPEN) ", "", "plain", "in_turn"),
    ("two change it at once", "(how == ALONE ? HOOK_HELD : HOOK_ALONE)", "(how == ALONE ? HOOK_TOGETHER : HOOK_ALONE)", "plain", "in_turn"),
    ("one changes it while others read", "(how == ALONE ? HOOK_HELD : HOOK_ALONE)", "HOOK_ALONE", "plain", "in_turn"),
    ("one reads it while another changes it", "(how == ALONE ? HOOK_HELD : HOOK_ALONE)", "(how == ALONE ? HOOK_HELD : 0)", "plain", "in_turn"),
    ("looking and coming in are two steps", "while (!atomic_compare_exchange_weak_explicit(&h->word, &word, word + how, memory_order_acquire, memory_order_relaxed));", "while (0);\n  atomic_fetch_add(&h->word, how);", "address", "many"),
    ("more come in than the word can count", "    if (UNLIKELY((word & HOOK_TOGETHER) == HOOK_TOGETHER)) return NULL;\n", "", "plain", "crowded"),
    ("it is freed when it is closed, whoever is inside", "  if (word & HOOK_HELD) return true;\n", "", "address", "in_turn"),
    ("who leaves a closed hook frees nothing", "  if (UNLIKELY(!(word & (HOOK_OPEN | HOOK_HELD)))) wave_hook_last(h, HOOK_SLOT(number), word);\n", "", "plain", "in_turn"),
    ("each one who leaves frees it", "if (UNLIKELY(!(word & (HOOK_OPEN | HOOK_HELD))))", "if (UNLIKELY(!(word & HOOK_OPEN)))", "address", "at_once"),
    ("the state is freed twice", FREES, FREES + FREES, "address", "in_turn"),
    ("the memory of the state is never given back", "    wave_free(h->state, 1, h->size);\n", "", "address", "in_turn"),
    ("the state is not dropped", "    h->drop(h->state);\n", "", "plain", "in_turn"),
    ("the free list takes one for another", "((first >> SLOT_BITS) + 1) << SLOT_BITS | slot", "(first >> SLOT_BITS) << SLOT_BITS | slot", "plain", "swapped"),
    ("a place is used again after its last generation", "if (next < UINT64_C(1) << (64 - SLOT_BITS))", "if (true)", "plain", "worn_out"),
    ("the program does not wait for a handler", "atomic_load(&wave_hooks.states); looks++", "false; looks++", "plain", "late"),
    ("a handler takes any state", "if (h && UNLIKELY(h->kind != kind))", "if (false)", "plain", "lent_other"),
    ("a context is used after the call", 'if (UNLIKELY(wave_hook_shut((uint64_t)number)))', 'if (false)', "plain", "lent_late"),
    ("a context is used by two", "wave_handler_enter(number, kind, ALONE, at)", "wave_handler_enter(number, kind, TOGETHER, at)", "plain", "lent_twice"),
    ("a context is used on any thread", "if (UNLIKELY(!pthread_equal(h->lender, pthread_self())))", "if (false)", "plain", "lent_elsewhere"),
    ("nobody asks whether C is still inside", "if (UNLIKELY(wave_hook_shut((uint64_t)number)))", "if (wave_hook_shut((uint64_t)number), false)", "plain", "lent_kept"),
]

# The same for the C of a program in `hook/`: the program, what it is told to do, what it ends with otherwise, and how it is
# built.
IN_A_PROGRAM = [
    ("a handler does not give the state back", "wave_hook_leave(hook, (uint64_t)id, ALONE);\n", "", "hook", "", 0),
    ("nobody knows that C may still wake a task", "if (sends) wave_hook_sends(1);", "", "hook", "", 0),
    ("the hook lets C wait", "if (UNLIKELY(!hook)) return (-1);", "while (!hook) hook = wave_handler_enter(id, 0, ALONE, 0);", "hook", "", 0),
    ("a handler does not know the stack that C gave it", "(t, wave_depth_here(), state", "(t, 1, state", "wrong", "deep", 101),
    ("those who sleep do not hear that nobody is left", "wave_ring(wave_threads.all[i]);", ";", "wrong", "stuck", 101),
    ("a context is lent for good", "wave_lent_close(lent", "(void)(lent", "wrong", "after", 101),
    ("the last one out rings threads that are gone", "    wave_threads.all[0] = NULL;\n", "", "wrong", "ends", 0, "address"),
]
# What runs without a mistake, how it is built, and how often.
WHOLE = [("hook", "", "thread", 10), ("wrong", "ends", "thread", 5), ("wrong", "ends", "address", 5), ("wrong", "ends", "plain", 10)]


def run(command, limit=120):
    """Ends whatever it started when that takes too long, or when this is ended itself."""
    p = subprocess.Popen(["nice", *map(str, command)], env={**os.environ, "TSAN_OPTIONS": "atexit_sleep_ms=0"}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=alarm.after(limit + 30))
    try: out = p.communicate(timeout=limit)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out = p.communicate()[0] + b"\ntook too long\n"
    finally:
        # A child that a row forked may be left as well.
        try: os.killpg(p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError): pass
    return p.returncode, out.decode(errors="replace")


def build(room, how, headers=SOURCE):
    out = room / f"hooks-{how}"
    code, said = run(["clang", *FLAGS, *BUILDS[how], "-I", headers, HERE / "hooks.c", "-lm", "-o", out])
    if code: sys.exit(said)
    return out


def wrong(program, row):
    code, said = run([program, row])
    trap = ROWS[row]
    if (code, said) != ((101, f"t: trap: {trap}\n") if trap else (0, "")): return f"{row}: exit {code}, {said[:1500]}"


def compiled(room, c, how):
    """A program from its C, with all that `wave build` links it with."""
    (room / "changed.c").write_text(c)
    parts = [DRIVER / f"{p}.c" for p in ["common", "socket", "posix", "version", *(["epoll", "uring"] if sys.platform == "linux" else ["kqueue"])]]
    objects = room / f"driver-{how}"
    if not objects.exists():
        objects.mkdir()
        for p in parts:
            code, said = run(["clang", *FLAGS, *BUILDS[how], "-c", p, "-o", objects / f"{p.stem}.o"])
            if code: sys.exit(said)
    stack = ["-Wl,-stack_size,0x20000000"] if sys.platform == "darwin" else []
    code, said = run(["clang", *FLAGS, "-fbracket-depth=65536", *BUILDS[how], *stack, "-I", HERE / "hook", room / "changed.c", HERE / "hook/later.c", *sorted(objects.iterdir()), "-lm", "-lpthread", "-o", room / "changed"])
    if code: sys.exit(said)
    return room / "changed"


def main():
    room, notices = Path(tempfile.mkdtemp(prefix="wave-hooks-")), []
    try:
        programs = {}
        for name in ["hook", "wrong"]:
            code, said = run([WAVE, "build", HERE / f"hook/{name}.wave", "-o", room / f"{name}.c"])
            if code: sys.exit(said)
            programs[name] = (room / f"{name}.c").read_text()
        for name, word, how, often in WHOLE:
            program = compiled(room, programs[name], how)
            for _ in range(often):
                code, said = run([program, *word.split()])
                if code: notices.append(f"{how}: {name} {word}: exit {code}, {said[:1500]}")
        for what, was, now, name, word, ends, *how in IN_A_PROGRAM:
            if was not in programs[name]: sys.exit(f"nothing says any more: {was}")
            # Some show only when two threads meet, so none is missed for having run once.
            program = compiled(room, programs[name].replace(was, now), *how or ["plain"])
            if all(run([program, *word.split()], limit=10)[0] == ends for _ in range(8)): notices.append(f"not noticed: {what}")
        for how in BUILDS:
            program = build(room, how)
            notices += [f"{how}: {what}" for row in ROWS if (how, row) not in NOT_IN and (what := wrong(program, row))]
        headers = room / "src"
        shutil.copytree(SOURCE, headers, ignore=lambda _, names: [n for n in names if not n.endswith(".h")])
        right = (SOURCE / "hook.h").read_text()
        for what, was, now, how, row in MISTAKES:
            if was not in right: sys.exit(f"nothing says any more: {was}")
            (headers / "hook.h").write_text(right.replace(was, now))
            if not wrong(build(room, how, headers), row): notices.append(f"not noticed: {what}")
    finally: shutil.rmtree(room)
    print("\n".join(notices) or f"{len(ROWS)} rows ran as they should in {len(BUILDS)} builds, and {len(MISTAKES) + len(IN_A_PROGRAM)} mistakes were noticed")
    sys.exit(bool(notices))


# Otherwise it would end without any `finally`.
for ends in (signal.SIGTERM, signal.SIGHUP): signal.signal(ends, lambda number, _: sys.exit(128 + number))
main()
