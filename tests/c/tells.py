#!/usr/bin/env python3
"""Libraries written in Wave whose C goes wrong, in programs of C, Python, Rust and Go that asked them to tell of crashes, or
did not. What the program itself says of a crash has to come all the same. Then it plants mistakes, as crash.py does.

    cargo build && python3 tests/c/tells.py
"""
import os, re, shutil, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from crash import ABRT, FLAGS, HERE, MAC, SEGV, WAVE, changed, crash, inside, made, run

SHARED = "dylib" if MAC else "so"
SANITIZE = "\n    `wave build --sanitize` looks for what C does wrong\n"
MAYBE = " damaged memory before. If not, this is a mistake in `wave`"
PATH = r"([^\n]*/)?"
GIVEN, OTHER = inside("5:57", "harm", "hurt", at="given.wave"), inside("4:56", "spoil", "hurt_third", at="other.wave")


def in_wave(address, *lines):
    return "given.wave" + crash("SIGSEGV", address) + "".join(f"\n    {re.escape(l)}" for l in lines) + SANITIZE


# What each word of host.c ends with, and what has to be said.
WORDS = {
    "untold": (SEGV, ""), "given": (SEGV, GIVEN), "other": (SEGV, OTHER),
    "aborts": (ABRT, f"C says why\n{PATH}" + inside("5:57", "harm", "hurt", "SIGABRT", "", "given.wave")),
    "in wave": (SEGV, in_wave("0x40", "in code of Wave, and not inside of C that it called", "whoever calls this library, or the C that it calls, may have" + MAYBE)),
    "called back": (SEGV, in_wave("0x49", "in code of Wave that C has called back", "C may have given it what is not there, or" + MAYBE)),
    "host": (SEGV, ""), "host aborts": (ABRT, ""), "listens": (9, GIVEN + "theirs\n"),
    "recovers": (0, f"{GIVEN}{PATH}{GIVEN}"), "together": (SEGV, GIVEN),
}
# What it is, the text of the C of `given`, that with the mistake, and the word that notices it.
MISTAKES = [
    ("it tells what is not its own", re.escape("bool tells = walk.inside != NOWHERE && walk.inside != UNKNOWN;"), "bool tells = true;", "host"),
    ("the exports are not known", re.escape("if (WAVE_WITHIN(at, wave_own_code))"), "if (false)", "in wave"),
    ("two libraries share their marks", r'#define WAVE_WHOSE "_\w+"', '#define WAVE_WHOSE "_together"', "other"),
    ("it listens twice", re.escape("wave_once(&once, wave_listen);"), "(void)once, wave_listen();", "given"),
    ("whoever listened before hears nothing", re.escape("if (heard) return wave_pass_on(before, which, info, context);"), "", "recovers"),
    ("it is told only once", re.escape("if (heard) atomic_store(&wave_dying.by, 0);"), "", "recovers"),
    ("the signal of a handler does not wait", re.escape("sigaddset(&to.sa_mask, which);"), "", "recovers"),
    ("what a handler wants to wait does not", re.escape("pthread_sigmask(SIG_BLOCK, &to.sa_mask, NULL);"), "", "recovers"),
    ("the alarm of the program is gone", re.escape("  setitimer(ITIMER_REAL, &theirs->left, NULL);\n"), "", "recovers"),
    ("every thread tells", re.escape("if (heard) atomic_store(&wave_dying.by, 0);"), "atomic_store(&wave_dying.by, 0), usleep(20000);", "together"),
]


# What the library does below another language: its number, how the process ends, what is said by C, by a trap, and of a crash.
HARMS = {
    "a trap": (-3, 101, "", "given.wave:28:14: trap: this `requires` of `half` is false: [^\n]*\n", ""),
    "a trap that C gets as a number": (-4, 0, "", "given.wave:21:14: trap: this `requires` of `half_of` is false: [^\n]*\n", ""),
    "a null read in C": (0, SEGV, "", "", GIVEN),
    "an abort in C": (1, ABRT, "C says why\n", "", inside("5:57", "harm", "hurt", "SIGABRT", "", "given.wave")),
    "an exit in C": (6, 7, "C says why\n", "", ""),
}
# What each language says of the two crashes itself. That of Go ends the process as Go does.
PYTHON = {SEGV: "Fatal Python error: Segmentation fault\n.*", ABRT: "Fatal Python error: Aborted\n.*"}
GO = {SEGV: "SIGSEGV: segmentation violation\n.*goroutine .*", ABRT: "SIGABRT: abort\n.*goroutine .*"}
SILENT = {SEGV: "", ABRT: ""}
# The language, whether the library is told and what listens besides, and what the language says of it.
HOSTS = [
    ("python", "untold", SILENT), ("python", "told", SILENT), ("python", "first", PYTHON), ("python", "last", PYTHON),
    ("rustc", "untold", SILENT), ("rustc", "told", SILENT), ("go", "untold", GO), ("go", "told", GO),
]
LANGUAGES = {"python": "Python", "rustc": "Rust", "go": "Go"}


def expected(listens, own, harm):
    _, code, before, trap, crashed = harm
    told = "" if listens == "untold" or not crashed else PATH + crashed
    theirs = own[code] if crashed else ""
    # `faulthandler` that listens last raises the signal once more, and then nobody knows the address.
    both = theirs + told.replace(" at the address 0x8", "") if listens == "last" else told + theirs
    return 2 if crashed and own is GO else code, before + trap + both


def wrong(command, expected):
    code, pattern = expected
    ends, said, _ = run(command, limit=600)
    if ends != code or not re.fullmatch(PATH + pattern, said, re.S): return f"{' '.join(map(str, command[-3:]))}: ended with {ends}, and said: {said[:1500]}"


def host(room, libraries, name="host"):
    made(["clang", "-std=gnu11", "-O1", "-Wall", "-Wextra", "-Werror", "-Wno-unused-value", "-I", room, HERE / "host.c", *libraries, f"-Wl,-rpath,{room}", "-lm", "-lpthread", "-o", room / name])
    return room / name


def library(room, c, name):
    """An object of one library, without its C, which here both use."""
    (room / f"{name}.c").write_text(c)
    made(["clang", *FLAGS, "-fvisibility=hidden", "-c", room / f"{name}.c", "-o", room / f"{name}.o"])
    return room / f"{name}.o"


def callers(room):
    """The program of each language that is there, as the start of a command."""
    alone = room / "alone"
    alone.mkdir()
    shutil.copy(room / "libgiven.a", alone)
    shutil.copy(HERE / "host.go", alone / "main.go")
    go = {"CGO_CFLAGS": f"-I{room}", "CGO_LDFLAGS": f"{alone}/libgiven.a -lm -lpthread", "GOCACHE": room / "cache", "GO111MODULE": "off", "CGO_ENABLED": "1"}
    builds = {
        "rustc": ["rustc", "--edition", "2021", "-O", HERE / "host.rs", "-L", alone, "-l", "static=given", "-o", room / "rustc"],
        "go": ["env", *[f"{k}={v}" for k, v in go.items()], "go", "build", "-p", "2", "-o", room / "go", alone / "main.go"],
    }
    found = {language: build for language, build in builds.items() if shutil.which(language)}
    for build in found.values(): made(build)
    return {"python": [sys.executable, HERE / "host.py", room / f"libgiven.{SHARED}"], **{language: [room / language] for language in found}}


def main():
    room, notices = Path(tempfile.mkdtemp(prefix="wave-tells-")), []
    try:
        for name in ["given", "other"]:
            made([WAVE, "build", "--lib", HERE / f"{name}.wave", "-o", room / name])
            made([WAVE, "build", "--lib", HERE / f"{name}.wave", "-o", room / f"{name}.c"])
        for end in ["a", SHARED]:
            program = host(room, [room / f"libgiven.{end}", room / f"libother.{end}"])
            notices += [f"{end}: {w}" for word, expected in WORDS.items() if (w := wrong([program, word], expected))]
        called = callers(room)
        rows = [(called[language] + [listens, str(harm[0])], expected(listens, own, harm)) for language, listens, own in HOSTS if language in called for harm in HARMS.values()]
        notices += [w for command, row in rows if (w := wrong(command, row))]
        given, other = [(room / f"{name}.c").read_text() for name in ["given", "other"]]
        made(["clang", *FLAGS, "-I", HERE, "-c", HERE / "hurt.c", "-o", room / "hurt.o"])
        by_hand = lambda one, two, name: host(room, [library(room, one, "given"), library(room, two, "other"), room / "hurt.o"], name)
        whole = by_hand(given, other, "whole")
        notices += [f"by hand: {w}" for word, expected in WORDS.items() if (w := wrong([whole, word], expected))]
        def planted(row):
            what, was, now, word = row
            folder = Path(tempfile.mkdtemp(dir=room))
            for header in room.glob("*.h"): shutil.copy(header, folder)
            program = host(folder, [library(folder, changed(given, was, now), "given"), library(folder, changed(other, was, now), "other"), room / "hurt.o"], "changed")
            # "together" shows only when two threads meet.
            if not any(wrong([program, word], WORDS[word]) for _ in range(8)): return f"not noticed: {what}"

        with ThreadPoolExecutor(8) as pool:
            notices += filter(None, pool.map(planted, MISTAKES))
    finally: shutil.rmtree(room)
    print("\n".join(notices) or f"{len(WORDS)} words and {len(rows)} calls from {', '.join(LANGUAGES[l] for l in called)} said what they should, and {len(MISTAKES)} mistakes were noticed")
    left = [name for language, name in LANGUAGES.items() if language not in called]
    print(f"not tested, since not installed: {', '.join(left)}" if left else "every language was there")
    sys.exit(bool(notices))


if __name__ == "__main__": main()
