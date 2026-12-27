#!/usr/bin/env python3
"""Runs the programs in `crash/`, whose C goes wrong in a way of its own for each word, and compares what they say with what is
known: the call of C, the address and the signal, which has to stay as it was. Then it plants mistakes in the C that `wave`
makes of them, most of them in what comes from src/crash.h, each of which must be noticed by the word that stands beside it.

    cargo build && python3 tests/c/crash.py
"""
import os, platform, re, shutil, signal, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent / "crash"
ROOT = HERE.parent.parent.parent
sys.path.append(str(ROOT / "tools"))
import alarm, cache

WAVE = Path(os.environ.get("WAVE") or ROOT / "target/debug/wave")
FLAGS = ["-std=gnu11", "-O3", "-w", "-fno-strict-aliasing", "-fno-finite-loops", "-fstack-clash-protection"]
MAC = sys.platform == "darwin"
# A full stack should not take all memory.
SMALL = ["-Wl,-stack_size,0x2000000"] if MAC else ["-DWAVE_STACK=((size_t)32<<20)"]
SANITIZE = "\n    `wave build --sanitize` looks for what C does wrong\n"


def crash(which, address=""):
    return re.escape(f": crash: {which}") + (f" at the address {address}" if address else "")


def inside(line, by, name, which="SIGSEGV", address="0x8", at="crash.wave"):
    """What has to be said of a crash inside of `name`, as a pattern."""
    return f"{re.escape(at)}:{line}{crash(which, address)}\n    inside of C: `{by}` calls `{name}`( of \\S+)? here\n    Wave checks nothing in there{SANITIZE}"


def outside(which, address, *lines):
    # The system may know a function by its name, unless Clang has opened it.
    first, *more = map(re.escape, lines)
    return f"crash.wave{crash(which, address)}\n    {first}(: in `\\w+` at \\S+, or in what it calls)?" + "".join(f"\n    {l}" for l in more) + SANITIZE


MAYBE = " If not, this is a mistake in `wave`"
SEGV, ABRT, LOCKED = -signal.SIGSEGV, -signal.SIGABRT, "SIGBUS" if MAC else "SIGSEGV"
NOWHERE = "no function of Wave is on the stack. C made this thread, hides who called it, or damaged the stack", "Wave checks nothing in C"
UNKNOWN = "inside of C or of Wave. The stack does not say which, and may be damaged", "Wave checks nothing in C, and C may have damaged memory"
IN_WAVE = "in code of Wave, and not inside of C that it called", "the program calls C too, which may have damaged memory before." + MAYBE
BUILT_IN = [] if MAC else ["or in one of these of C, which Clang builds in: `memset`"]
# What each word ends with, and what has to be said.
WORDS = {
    "inside": (SEGV, inside("40:44", "main", "hurt")),
    # What C says itself comes first.
    "aborts": (ABRT, "C says why\n" + inside("40:44", "main", "hurt", "SIGABRT", "")),
    "exits": (7, "C says why\n"),
    "jumps": (SEGV, inside("40:44", "main", "hurt", address="0x10")),
    "text": (SEGV, inside("40:44", "main", "hurt", address="0x(20|28)")),
    "traps": (None, inside("40:44", "main", "hurt", "(SIGTRAP|SIGILL)", "").replace(re.escape("(SIGTRAP|SIGILL)"), "(SIGTRAP|SIGILL)")),
    "damages": (None, "|".join(outside(which, address, *said) for said in (UNKNOWN, NOWHERE) for which, address in (("SIGSEGV", "0x(41)+"), ("SIGBUS", "0x(41)+"), ("SIGSEGV", "")))),
    "circles": (SEGV, outside("SIGSEGV", "0x8", *UNKNOWN) if MAC else inside("40:44", "main", "hurt")),
    "alone": (SEGV, outside("SIGSEGV", "0x18", *NOWHERE)),
    "last": (SEGV, inside("34:9", "last", "hurt")),
    # The system has that one, whatever address the program itself gives it.
    "system": (SEGV, inside("68:34", "main", "atoi", address="0x0").replace("( of \\S+)?", " of \\S+")),
    "third": (SEGV, inside("47:42", "main", "hurt_third")),
    "back": (SEGV, inside("19:9", "again", "hurt")),
    "apart": (SEGV, inside("19:9", "again", "hurt")),
    "wrong list": (SEGV, outside("SIGSEGV", "0x48", "in code of Wave that C has called back", *BUILT_IN, "C may have given it what is not there, or damaged memory before." + MAYBE)),
    "locked": (None, outside(LOCKED, "0x[0-9a-f]+", IN_WAVE[0], *BUILT_IN, IN_WAVE[1])),
    "at once": (None, outside(LOCKED, "0x[0-9a-f]+", IN_WAVE[0], *BUILT_IN, IN_WAVE[1])),
    # Where Clang knows it, nothing marks its call.
    "known": (None, inside("66:17", "main", "memset", LOCKED, "0x[0-9a-f]+") if MAC else outside(LOCKED, "0x[0-9a-f]+", IN_WAVE[0], *BUILT_IN, IN_WAVE[1])),
    "deep": (101, "crash.wave(:[0-9:]+)?: trap: the stack is full(, in `\\w+`)?\n    inside of C: `main` calls `hurt` here\n"),
}
# Built by `wave` alone, for a helper thread with a small stack.
WAITS = {"inside": (SEGV, inside("8:40", "main", "hurt", at="waits.wave")), "deep": (None, inside("9:38", "main", "hurt", "(SIGSEGV|SIGBUS)", "0x[0-9a-f]+", "waits.wave").replace(re.escape("(SIGSEGV|SIGBUS)"), "(SIGSEGV|SIGBUS)"))}
NO_C = f"none.wave{crash('SIGSEGV', '0x8')}\n    this program calls no C, so it is a mistake in `wave`\n"

# What it is, the text of the C, that with the mistake, and the word that notices it.
FOUND = "if (w->behind && (w->site = wave_call_at(at)))"
MISTAKES = [
    ("a call has no mark behind it", r"WAVE_MARK\([^(]*, 1\);", ";", "last"),
    ("the place of a crash counts as one where C comes back", re.escape(FOUND), "if ((w->site = wave_call_at(at)))", "at once"),
    ("a mark at the end of one call begins the next", re.escape("if (p >= at && p < to)"), "if (p > at && p < to)", "back" if MAC else "third"),
    ("what C calls back is not known", re.escape("if (WAVE_WITHIN(at, wave_back_code))"), "if (false)", "wrong list"),
    ("a thread of Wave is not known", re.escape("if (WAVE_WITHIN(at, wave_own_code))"), "if (false)", "locked"),
    ("a jump to nowhere hides who jumped", re.escape(".behind = jumped"), ".behind = false", "jumps"),
    ("a damaged stack ends all words", re.escape("if (atomic_exchange(&wave_trying.on, false))"), "if (false)", "damages"),
    ("a stack may be endless", re.escape("if (!w->left--)"), "if (false)", "circles"),
    ("one that was sent is lost", re.escape("  raise(which);\n}\n/// From here on"), "}\n/// From here on", "waits"),
    ("one that was sent counts as a crash", re.escape("bool sent = wave_was_sent(which, info, context),"), "bool sent = false,", "waits"),
    ("it runs on the stack that is full", re.escape("SA_SIGINFO | SA_ONSTACK | SA_NODEFER"), "SA_SIGINFO | SA_NODEFER", "deep"),
    ("whoever listened before hears nothing", re.escape("if (heard) return wave_pass_on(before, which, info, context);"), "if (heard) *before = (struct sigaction){.sa_handler = SIG_DFL};", "before"),
    ("nobody hears of `abort`", re.escape(', {.which = SIGABRT, .name = "SIGABRT"}'), "", "aborts"),
]
# Apple's way over the stack does not end at such a jump, and only that can go in a circle.
MISTAKES = [m for m in MISTAKES if m[3] != ("jumps" if MAC else "circles")]
# The handler itself goes wrong: what is planted, the word, and what is left. The first signal ends the program all the same.
IN_THE_HANDLER = [
    ("it crashes", re.escape("static void wave_spell_why(wave_words *w, const wave_walk *walk) {"), r"\g<0> *(volatile int *)4 = 1;", "aborts", ABRT, "C says why\n"),
    ("what is known of the calls was written over", r', "main", "hurt",', ', (char *)8, "hurt",', "aborts", ABRT, "C says why\n(.*/)?" + outside("SIGABRT", "", *UNKNOWN)),
    ("it waits for ever", re.escape("static void wave_spell_why(wave_words *w, const wave_walk *walk) {"), r"\g<0> while (true) pause();", "aborts", ABRT, "C says why\n\\S*crash.wave: crash: SIGABRT\n"),
]
# Somebody else listens before `main` begins.
BEFORE = """#include <signal.h>
#include <unistd.h>
static void theirs(int which) { write(2, "theirs\\n", 7); _exit(9); }
__attribute__((constructor)) static void early(void) { signal(SIGSEGV, theirs); }
"""
# What `wave` puts in front of a program for one kind of processor, which no cache keeps.
START = "int wave_x86_64_v3(int, char **);\nint main(int count, char **args) { return wave_x86_64_v3(count, args); }\n"
CALLER = '#include "given.h"\nint main(void) { return given_harm(0); }\n'


def ended(p):
    try: os.killpg(p.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError): pass


def kept(p, stream, most=1 << 20):
    """All that comes. Whoever goes on for ever is ended, before it fills the memory."""
    text = stream.read(most)
    if len(text) == most: ended(p)
    return text


def run(command, limit=600):
    """Ends whatever it started when that takes too long, or when this is ended itself."""
    p = subprocess.Popen(["nice", *map(str, command)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True, preexec_fn=alarm.after(limit + 30))
    late = threading.Event()
    clock = threading.Timer(limit, lambda: (late.set(), ended(p)))
    clock.start()
    try:
        if command[-1] == "waits":
            # Somebody else sends the signal, once C waits for it.
            if p.stderr.readline() == b"ready\n": os.killpg(p.pid, signal.SIGSEGV)
        with ThreadPoolExecutor(1) as beside:
            printed = beside.submit(kept, p, p.stdout)
            said, out = kept(p, p.stderr), printed.result()
        p.wait()
    finally:
        clock.cancel()
        ended(p)
    return p.returncode, said.decode(errors="replace") + ("took too long\n" if late.is_set() else ""), out


def made(command):
    code, said, out = run(command)
    if code: sys.exit(f"{' '.join(map(str, command))[-300:]}: {said[:3000]}{out.decode()[:3000]}")


def wrong(program, word, expected, limit=600):
    code, pattern = expected
    ends, said, _ = run([program, word], limit)
    fine = (ends < 0 if code is None else ends == code) and re.fullmatch(f"(.*/)?({pattern})" if "says why" not in pattern else pattern.replace("\n", "\n(.*/)?", 1).removesuffix("(.*/)?"), said)
    if not fine: return f"{word}: ended with {ends}, and said: {said[:1500]}"


def compiled(room, c, name="changed"):
    (room / f"{name}.c").write_text(c)
    made(["clang", *FLAGS, *SMALL, "-I", HERE, room / f"{name}.c", HERE / "hurt.c", "-lm", "-lpthread", "-o", room / name])
    return room / name


def changed(c, was, now):
    new, count = re.subn(was, now, c)
    if not count: sys.exit(f"nothing says any more: {was}")
    return new


def before(room, c):
    """The crash is told, and then whoever listened first gets the signal."""
    (room / "before.c").write_text(BEFORE)
    (room / "main.c").write_text(c)
    made(["clang", *FLAGS, *SMALL, "-I", HERE, room / "main.c", HERE / "hurt.c", room / "before.c", "-lm", "-lpthread", "-o", room / "main"])
    return wrong(room / "main", "inside", (9, WORDS["inside"][1] + "theirs\n"))


def of_clang(results):
    """The objects without the record of a package and the one object that it names, which has the same again."""
    records = [p.read_text().splitlines() for p in results if p.read_bytes()[:1].isdigit()]
    whole = {line[2:] for lines in records for line in lines if line.startswith("= ")}
    return [p for p in results if not p.read_bytes()[:1].isdigit() and p.parent.name not in whole]


def in_pieces(room, strip):
    """Each function in an object of its own, as Clang made them, then as the cache has them, and linked without what nobody needs."""
    os.environ["WAVE_CACHE"] = str(room / "cache")
    for name, words in (("waits", WAITS), ("crash", WORDS)):
        shutil.rmtree(room / "cache", ignore_errors=True)
        results, programs = [], []
        for _ in range(2):
            made([WAVE, "build", "--pieces", HERE / f"{name}.wave", "-o", room / "cut"])
            results.append({p for p in (room / "cache/results").glob("*/object")})
            programs.append((room / "cut").read_bytes())
        if len(results[0]) < 4 or results[0] != results[1] or programs[0] != programs[1]: yield f"{name}: the cache gives another program, of {len(results[0])} and {len(results[1])} objects"
        # A full stack takes all memory here, and the words for a helper thread need its small one.
        yield from (w for word, expected in words.items() if word != "deep" or name == "waits" if (w := wrong(room / "cut", word, expected)))
    (room / "start.c").write_text(START if platform.machine() == "x86_64" and not MAC else "")
    made(["clang", strip, *of_clang(results[0]), "-x", "c", room / "start.c", "-lm", "-lpthread", "-o", room / "less"])
    yield from (w for word in ["inside", "third", "back", "locked"] if (w := wrong(room / "less", word, WORDS[word])))


def main():
    room, notices = Path(tempfile.mkdtemp(prefix="wave-crash-")), []
    try:
        for name in ["crash", "none"]: made([WAVE, "build", HERE / f"{name}.wave", "-o", room / f"{name}.c"])
        for name in ["crash", "waits"]: made([WAVE, "build", HERE / f"{name}.wave", "-o", room / name])
        c = (room / "crash.c").read_text()
        # `-O0` leaves each call where it stands, and the linker may take away what nobody names.
        whole, small = room / "crash", compiled(room, c, "small")
        notices += [w for word, expected in WORDS.items() if (w := wrong(small if word == "deep" else whole, word, expected))]
        notices += [w for word, expected in WAITS.items() if (w := wrong(room / "waits", word, expected))]
        strip = "-Wl,-dead_strip" if MAC else "-Wl,--gc-sections"
        notices += [f"in pieces: {w}" for w in in_pieces(room, strip)]
        for how in [["-O0"], ["-ffunction-sections", strip]]:
            made(["clang", *FLAGS, *how, *SMALL, "-I", HERE, room / "crash.c", HERE / "hurt.c", "-lm", "-lpthread", "-o", room / "other"])
            notices += [f"{how}: {w}" for word in ["inside", "third", "back", "locked"] if (w := wrong(room / "other", word, WORDS[word]))]
        sent = (SEGV, "")
        notices += filter(None, [wrong(whole, "waits", sent), before(room, c)])
        # The mistake of `wave` in a program without C.
        broken = changed((room / "none.c").read_text(), r"static int start\([^{]*\{", r"\g<0> *(volatile int *)8;")
        notices += filter(None, [wrong(compiled(room, broken), "", (SEGV, NO_C))])
        made([WAVE, "build", "--lib", HERE / "given.wave", "-o", room / "given"])
        (room / "caller.c").write_text(CALLER)
        made(["clang", "-w", room / "caller.c", room / "libgiven.a", "-lm", "-lpthread", "-o", room / "caller"])
        notices += filter(None, [wrong(room / "caller", "", (SEGV, ""))])
        with ThreadPoolExecutor(8) as pool:
            def planted(row):
                what, was, now, word = row
                folder, other = Path(tempfile.mkdtemp(dir=room)), changed(c, was, now)
                if not (before(folder, other) if word == "before" else wrong(compiled(folder, other), word, sent if word == "waits" else WORDS[word], limit=20)): return f"not noticed: {what}"

            def in_the_handler(row):
                what, was, now, word, code, said = row
                if w := wrong(compiled(Path(tempfile.mkdtemp(dir=room)), changed(c, was, now)), word, (code, said)): return f"{what}: {w}"

            notices += filter(None, [*pool.map(planted, MISTAKES), *pool.map(in_the_handler, IN_THE_HANDLER)])
    finally: shutil.rmtree(room)
    print("\n".join(notices) or f"{len(WORDS) + len(WAITS)} words said what they should, and {len(MISTAKES)} mistakes were noticed")
    sys.exit(bool(notices))


# Otherwise it would end without any `finally`.
for ends in (signal.SIGTERM, signal.SIGHUP): signal.signal(ends, lambda number, _: sys.exit(128 + number))
if __name__ == "__main__": main()
