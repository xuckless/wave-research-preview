#!/usr/bin/env python3
"""Drafts zlib, SQLite and SDL, has `wave check` and Clang look at the drafts, and counts what is left to do by hand.

    python3 experiments/bind/count.py DIR      # an empty folder for the drafts; after `cargo build`

The headers are those of this system: zlib and SQLite from Apple's SDK, SDL 3 from its package."""
import json, re, subprocess, sys
from collections import Counter
from pathlib import Path
from against import compare

HERE = Path(__file__).parent
WAVE = HERE.parent.parent / "target/debug/wave"
SDK = subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True).stdout.strip() + "/usr/include"
SDL = subprocess.run(["pkg-config", "--variable=includedir", "sdl3"], capture_output=True, text=True).stdout.strip()
LIBRARIES = [  # name, header, where to look for others, which files are its own, which are left out
    ("zlib", f"{SDK}/zlib.h", [], [f"{SDK}/zlib.h", f"{SDK}/zconf.h"], []),
    ("SQLite", f"{SDK}/sqlite3.h", [], [f"{SDK}/sqlite3.h"], []),
    ("SDL", f"{SDL}/SDL3/SDL.h", [SDL], [f"{SDL}/SDL3"], ["SDL_oldnames.h"]),
]
ADDITIONS = [  # what the language could add, and which reasons it would take away
    ("callbacks: `fnptr` and `hook`, planned for 0.4", {"callback"}),
    ("a place for C to put a pointer: `mut option[cptr[t]]`", {"pointer to pointer"}),
    ("`cptr` in an `extern struct`", {"struct of pointers"}),
    ("pointers to data in an `extern struct`", {"struct", "struct of pointers"}),
    ("variadic functions", {"variadic", "va_list"}),
    ("a small C file written by the tool for `static inline`", {"inline"}),
    ("structs by value", {"struct by value"}),
    ("unions", {"union"}),
]
PLANTED = [  # mistakes in a draft that Clang has to see: (library, what, instead)
    ("zlib", "extern \"c\" fn adler32_combine(a0: c_ulong", "extern \"c\" fn adler32_combine(a0: c_uint"),
    ("zlib", "fn compressBound(sourceLen: c_ulong)", "fn compressBound(sourceLen: c_ulong, more: c_int)"),
    ("SQLite", "fn sqlite3_changes(a0: cptr[sqlite3])", "fn sqlite3_changes(a0: cptr[sqlite3_stmt])"),
    ("SQLite", "fn sqlite3_changes64(a0: cptr[sqlite3]) -> c_longlong", "fn sqlite3_changes64(a0: cptr[sqlite3]) -> c_int"),
    ("SDL", "extern struct { x: c_int, y: c_int, w: c_int, h: c_int }", "extern struct { x: c_int, y: c_int, h: c_int, w: c_int }"),
    ("SDL", "extern struct { x: f32, y: f32 }", "extern struct { x: c_int, y: f32 }"),
]


def answered(draft, rows, which):
    """The draft as if somebody had always given the answer number `which`. Only to see that each can be written and is true to C."""
    from bind import line
    for r in rows:
        if r["how"] != "ask": continue
        pick = [(n, t[min(which, len(t) - 1)] if isinstance(t, list) else t) for n, t in r["parts"]]
        text = line(r["name"], pick[1:], pick[0][1])
        if long := [n for n, t in pick if t and "slice[" in t]: text += "    requires " + " and ".join(f"len({n}) >= 1" for n in long) + "\n"
        draft = re.sub(rf'^extern "c" fn {r["name"]}\(.*\n', lambda _: text, draft, flags=re.M)
    return draft


def checked(path):
    out = subprocess.run(["nice", str(WAVE), "check", "--json", str(path)], capture_output=True, text=True, timeout=120).stdout
    return [json.loads(l) for l in out.splitlines() if l.startswith("{")]


def table(head, rows): print("\n".join("| " + " | ".join(map(str, r)) + " |" for r in [head, ["---"] * len(head), *rows]) + "\n")


def main(to):
    rows, notes = {}, []
    for name, header, dirs, own, skip in LIBRARIES:
        flags = [f"-I{d}" for d in dirs]
        path, counts = to / f"{name}.wave", to / f"{name}.json"
        args = [header, *(x for o in own for x in ("--own", o)), *(x for s in skip for x in ("--skip", s)), *flags, "-o", path, "--counts", counts]
        subprocess.run(["nice", sys.executable, HERE / "bind.py", *map(str, args)], check=True, timeout=200)
        rows[name], draft = json.loads(counts.read_text()), path.read_text()
        marks = len(re.findall(r"undecided(?=[,)]| needs)", draft))
        found = checked(path)
        assert len(found) == marks and all("`undecided`" in d["message"] for d in found), found[:3]
        # Without those that wait for an answer, then with each answer in turn.
        ready = re.sub(r'^extern .*undecided.*\n', "", draft, flags=re.M)
        for what, text in [("ready", ready), ("first", answered(draft, rows[name], 0)), ("second", answered(draft, rows[name], 1))]:
            path = to / f"{name}.{what}.wave"
            path.write_text(text)
            left, (wrong, asked) = checked(path), compare(path, header, flags)
            notes.append(f"{name}, {what}: {len(left)} objections of `wave check`, {len(wrong)} of Clang to {asked} questions")
            for d in left[:20]: notes.append(f"    {d['code']} {d.get('def')}: {d['message']}")
            for w in wrong[:20]: notes.append(f"    clang: {w}")
        for lib, a, b in PLANTED:
            if lib != name: continue
            assert a in ready, a
            path.write_text(ready.replace(a, b, 1))
            wrong = compare(path, header, flags)[0]
            notes.append(f"{name}, planted `{b}`: " + ("; ".join(wrong) if wrong else "NOT SEEN"))
    names = list(rows)
    fns = {n: [r for r in rows[n] if r["kind"] == "function"] for n in names}
    how = lambda n, kind, h: sum(r["kind"] == kind and r["how"] == h for r in rows[n])
    print("## Every declaration\n")
    table(["Kind", *(f"{n}: all / done / to decide / not in Wave" for n in names)],
          [[k, *(f"{sum(r['kind'] == k for r in rows[n])} / {how(n, k, 'done')} / {how(n, k, 'ask')} / {how(n, k, 'cannot')}" for n in names)]
           for k in dict.fromkeys(r["kind"] for n in names for r in rows[n])]
          + [["all", *(f"{len(rows[n])} / " + " / ".join(str(sum(r["how"] == h for r in rows[n])) for h in ("done", "ask", "cannot")) for n in names)]])
    print("## Why a function cannot be said (one may have several reasons)\n")
    table(["Reason", *names], [[w, *(sum(w in r["why"] for r in fns[n]) for n in names)] for w in sorted({w for n in names for r in fns[n] for w in r["why"]})])
    print("## Why a struct has no layout\n")
    table(["Reason", *names], [[w, *(sum(r["kind"] == "struct" and w in r["why"] for r in rows[n]) for n in names)] for w in ("opaque field", "pointer field", "function field", "union", "bit field", "flexible array")])
    print("## What has to be decided, in functions that can be said\n")
    ask = {n: [r for r in fns[n] if r["how"] == "ask"] for n in names}
    table(["Question", *(f"{n}: functions / places" for n in names)],
          [[q, *(f"{sum(q in r['asks'] for r in ask[n])} / {sum(r['asks'].count(q) for r in ask[n])}" for n in names)] for q in ("text", "bytes", "length", "struct", "owner")]
          + [["only the owner of the result", *(sum(set(r["asks"]) == {"owner"} for r in ask[n]) for n in names)],
             ["the header's words speak of freeing or owning the result", *(sum(r["told"] for r in ask[n]) for n in names)],
             ["the header's words allow NULL for one that is asked about", *(sum(bool(r["null"]) for r in ask[n]) for n in names)]])
    print("## What an addition alone would open: functions that then can be said\n")
    table(["Addition", *names, "all"], [[a, *(c := [sum(r["how"] == "cannot" and set(r["why"]) <= gone for r in fns[n]) for n in names]), sum(c)] for a, gone in ADDITIONS])
    print("## Of all functions\n")
    table(["", *names], [["take a pointer to an opaque type", *(sum(r["opaque"] for r in fns[n]) for n in names)],
                         ["done, and take one: nothing says whether the call ends it", *(sum(r["opaque"] and r["how"] == "done" for r in fns[n]) for n in names)],
                         ["take or give a `size_t` or the like by value", *(sum(r["wide"] for r in fns[n]) for n in names)],
                         ["give a pointer to text or numbers, which Wave cannot read", *(sum(r["gives"] for r in fns[n]) for n in names)]])
    print("## Checks\n\n" + "\n".join(notes))


if __name__ == "__main__": main(Path(sys.argv[1]))
