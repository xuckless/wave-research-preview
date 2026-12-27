#!/usr/bin/env python3
"""Runs alloc.c, which tests src/alloc.h on its own: as programs have it, and under the sanitizers. Then it plants mistakes, each
of which must be noticed: in the allocator, by one of those, and in what frees a block, by a program made to be checked.
There every size that a block is freed with is wrong once.

    cargo build && python3 tests/c/alloc.py
"""
import os, re, shutil, signal, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent.parent / "tools"))
import alarm, cache

SOURCE = HERE.parent.parent / "src"
WAVE = Path(os.environ.get("WAVE") or HERE.parent.parent / "target/debug/wave")
FLAGS = ["-std=gnu11", "-O2", "-g", "-w", "-fno-strict-aliasing"]
BUILDS = {"plain": [], "address": ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"], "thread": ["-fsanitize=thread"]}
BUILDS["isolates"] = [*BUILDS["address"], "-DWAVE_ISOLATES", "-DWAVE_THREADS"]
BUILDS["deadlines"] = [*BUILDS["thread"], "-DWAVE_ISOLATES", "-DWAVE_THREADS"]
# A sanitizer brings an allocator of its own, whose large blocks always start on a line.
BUILDS["isolates alone"] = ["-DWAVE_ISOLATES", "-DWAVE_THREADS"]
CHECKED = [*BUILDS["address"], "-DWAVE_CHECKED"]
MEMORY = "t: trap: out of memory\n"
# The rows of alloc.c, what each exits with and what it says.
ROWS = [("classes", 0, ""), ("threads", 0, ""), ("one_way", 0, ""), ("ends", 0, ""), ("late", 0, ""), ("gaps", 0, ""), ("returns", 0, ""), ("grows", 0, ""), ("full", 101, MEMORY), ("too_much", 101, MEMORY), ("too_large", 101, MEMORY)]
ISOLATES = [("isolates", 0, ""), ("deadlines", 0, "")]
IN = {"isolates": ISOLATES + ROWS, "deadlines": ISOLATES[1:], "isolates alone": ISOLATES}

# What it is, the text of alloc.h or isolate.h, that with the mistake, and the build that notices it.
IN_THE_ALLOCATOR = [
    ("a class is one step too small", "return (int)((bytes - 1) >> (top - 2)) + 4 * (top - 5);", "return (int)(bytes >> (top - 2)) + 4 * (top - 5) - 1;", "plain"),
    ("a block is given out twice", "  mine->free = first->next;\n", "  mine->free = first;\n", "plain"),
    ("a slab gives its last bytes twice", "got++, s->untouched -= size)", "got++, s->untouched -= size / 2)", "plain"),
    ("a slab is not on its list again", "    if (wave_slab_full(s, size)) wave_slab_in(&wave_slabs.open[c], s);\n", "", "plain"),
    ("slabs are shared without the lock", "  pthread_mutex_lock(&wave_slabs.lock);\n  while", "  while", "thread"),
    ("shelves are shared by all threads", "static _Thread_local wave_shelves *wave_mine", "static wave_shelves *wave_mine", "thread"),
    ("the shelves of a thread that ends are lost", "for (int c = 0; c < CLASSES; c++) wave_shelf_clear(&((wave_shelves *)all)->of[c], c, true);", "", "plain"),
    ("a full shelf keeps what it has", "  if (!mine->room) wave_shelf_clear(mine, c, false), wave_shelf_grow(mine, c);\n", "", "plain"),
    ("empty slabs are never given back", "wave_slabs.spare > SPARE &&", "wave_slabs.spare < SPARE &&", "plain"),
    ("nobody looks whether the system had memory", "if (got == MAP_FAILED) return false;", "", "plain"),
    ("a large block comes from a slab when it is freed", "if (UNLIKELY(bytes > SMALL)) return wave_free_large(p, bytes);", "if (UNLIKELY(bytes > SMALL + 8)) return wave_free_large(p, bytes);", "address"),
    ("an isolate forgets its slabs", "  wave_slabs_free(i->slabs);\n", "", "isolates"),
    ("a large block that moved is not on the list", "  if (new) wave_tail_in(new, bytes); else", "  if (!new)", "isolates"),
    ("a block in an isolate lies as it falls", "size % 16 ? s->untouched : s->untouched / 16 * 16", "s->untouched", "isolates"),
    ("the outer isolate does not pay", "  for (wave_isolate *i = wave_in; i; i = i->outer) i->used += bytes;", "  wave_in ? wave_in->used += bytes : 0;", "isolates"),
    ("whoever is late for one is late for all", "if (i->due <= seen) late = i;", "late = i;", "isolates"),
    ("the time of an inner isolate hides that of the outer one", "  if (own->due < w->due) {", "  if (true) {", "isolates"),
    ("a deadline outlives its isolate", "  atomic_store_explicit(&wave_mine_watched->due, w->due, memory_order_relaxed);\n", "", "isolates"),
    ("nobody wakes the helper", "    pthread_cond_signal(&wave_watch.sooner);\n", "", "isolates"),
    ("whoever has long says how long a nap is", "if (within > 0 && within <= SHORT_NAP) wave_watch.nap = within, wave_watch.naps = 0;", "wave_watch.nap = within > 0 && within <= SHORT_NAP ? within : 0, wave_watch.naps = 0;", "isolates"),
    ("a long limit ends the short naps", "else if (wave_watch.nap &&", "else if (next == INT64_MAX && wave_watch.nap &&", "isolates"),
    ("it asks all threads for as long as one is late", "tries = !tries, until", "until", "isolates"),
    ("a child thinks that it has a helper", "  wave_watch.runs = false;\n  atomic_store(&wave_watch.next", "  atomic_store(&wave_watch.next", "isolates"),
    ("an isolate that is cut off forgets those inside", "for (; wave_opened != wave_in; wave_opened = wave_opened->under) wave_isolate_empty(wave_opened);", "wave_opened = wave_in;", "isolates"),
]
# Only macOS takes `wave_mine` from a thread that ends before the shelves.
if sys.platform == "darwin":
    IN_THE_ALLOCATOR += [
        ("a shelf is filled though it is not empty", "  if (mine->free) return wave_shelf_take(mine);\n", "", "plain"),
        ("the system keeps what grew", "if (old >= KEPT || bytes >= KEPT)", "if (false)", "plain"),
        ("shelves are begun twice", "  if (wave_mine) return;\n", "", "plain"),
    ]
# Only elsewhere does a large block have to start on a cache line.
else:
    IN_THE_ALLOCATOR += [
        ("a large block that grew stays where it fell", " || (uintptr_t)p % LINE == 0) return p;", " || p) return p;", "plain"),
        ("one that needs less keeps its room in an isolate", "  if (wave_in) return wave_get_more(p, old, bytes);\n#endif\n  return", "#endif\n  return", "isolates alone"),
        ("one that is moved to a line is freed with the size it had", "wave_put_back(p, large ? bytes : old);", "wave_put_back(p, old);", "isolates alone"),
    ]
# The same for the C of tests/c/lines.wave, where C has memory of its own.
IN_A_PROGRAM = [
    ("a line that C allocated is kept as a text", "  if (used) string_add(&line, part, (int64_t)used);\n  free(part);", "  if (used) line = (string){(uint8_t *)part, (int64_t)used, (int64_t)used + 1};"),
    ("a text is given to C to free", "if (s->cap) wave_free(s->data, s->cap, 1);", "if (s->cap) free(s->data);"),
]


def run(command, text=None, limit=600):
    """Ends whatever it started when that takes too long."""
    p = subprocess.Popen(["nice", *map(str, command)], env={**os.environ, "TSAN_OPTIONS": "die_after_fork=0:atexit_sleep_ms=0:allocator_may_return_null=1", "ASAN_OPTIONS": "allocator_may_return_null=1"}, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=alarm.after(limit + 30))
    try: out = p.communicate(text and text.encode(), timeout=limit)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out = p.communicate()[0] + b"\ntook too long\n"
    return p.returncode, out.decode(errors="replace")


def changed(text, right, wrong):
    if right not in text: sys.exit(f"nothing says any more: {right}")
    return text.replace(right, wrong)


def build(room, how, headers=SOURCE, more=()):
    out = room / f"alloc-{how}"
    code, said = run(["clang", *FLAGS, *BUILDS[how], *more, "-I", headers, HERE / "alloc.c", "-lm", "-o", out])
    if code: sys.exit(said)
    return out


def wrong(program, rows=ROWS):
    """The first row that does not go as it should, or None."""
    for name, code, says in rows:
        got, said = run([program, name])
        # The sanitizers add what they think of so large a block.
        if got != code or not said.endswith(says) or not says and said: return f"{name}: exit {got}, {said[:1500]}"


def emitted(room, program):
    c = room / "program.c"
    code, said = run([WAVE, "build", program, "-o", c])
    if code: sys.exit(said)
    return c.read_text()


def checked(room, c):
    (room / "changed.c").write_text(c)
    code, said = run(["clang", *FLAGS, *CHECKED, room / "changed.c", "-lm", "-o", room / "changed"])
    if code: sys.exit(said)
    return run([room / "changed"], text="one\ntwo, which is longer than the others\nthree\n")


def wrong_sizes(c):
    """The program once for each thing that frees something, which says twice the size there."""
    seen = set()
    c = re.sub(r"wave_free\(ROOM\(([^()]*)\)\)", r"wave_free((\1).data, (\1).cap, sizeof *(\1).data)", c)
    for call in re.finditer(r"\b(?:wave_free|wave_found_list)(?=\()", c):
        at, deep, last = call.end(), 0, 0
        while True:
            deep += {"(": 1, ")": -1}.get(c[at], 0)
            if c[at] == "," and deep == 1: last = at + 1
            if not deep: break
            at += 1
        said = c[call.start():at + 1]
        # Where it is defined, and what only a `test` has.
        if said.startswith(("wave_free(void", "wave_found_list(uint64_t", "wave_free(n, 1", "wave_free(wave_disk.")) or said in seen: continue
        seen.add(said)
        yield f"twice the size in {said}", c.replace(said, f"{c[call.start():last]} 2 * ({c[last:at]}))")
    for row in set(re.findall(r"WAVE_KIND wave_kind kind\S+ = .*", c)): yield f"twice the size in {row}", c.replace(row, row.replace("sizeof", "2 * sizeof"))


def in_the_allocator(room, what, was, now, how):
    headers = Path(tempfile.mkdtemp(dir=room))
    shutil.copytree(SOURCE, headers, ignore=lambda _, names: [n for n in names if not n.endswith(".h")], dirs_exist_ok=True)
    header = "alloc.h" if was in (SOURCE / "alloc.h").read_text() else "isolate.h"
    (headers / header).write_text(changed((SOURCE / header).read_text(), was, now))
    # Some of them hang, and nobody needs to wait long for that.
    if not wrong(build(headers, how, headers, ["-DPATIENCE=10"]), ISOLATES if how in IN else ROWS): return f"not noticed: {what}"


def in_a_program(room, what, c):
    code, said = checked(Path(tempfile.mkdtemp(dir=room)), c)
    if not what and code: return f"nothing was changed: exit {code}, {said[:1500]}"
    if what and not code: return f"not noticed: {what}"


def main():
    room, notices = Path(tempfile.mkdtemp(prefix="wave-alloc-")), []
    try:
        with ThreadPoolExecutor(8) as pool:
            def as_it_is(how):
                if what := wrong(build(room, how), IN.get(how, ROWS)): return f"{how}: {what}"

            notices += filter(None, pool.map(as_it_is, BUILDS))
            notices += filter(None, pool.map(lambda row: in_the_allocator(room, *row), IN_THE_ALLOCATOR))
        # What nests a million deep is freed. With a sanitizer, which has memory of its own, it is less.
        for how, deep in ((), 1_000_000), (("--sanitize",), 50_000):
            code, said = run([WAVE, "build", HERE / "deep.wave", *how, "-o", room / "deep"])
            if code: sys.exit(said)
            code, said = run([room / "deep", deep])
            told = [l for l in said.splitlines() if "is dropped in the memory that it has: " in l]
            if code or len(told) != 2 or any(l.endswith("-1") for l in told): notices.append(f"deep.wave: exit {code}, {said[-1500:]}")
        lines, memory = emitted(room, HERE / "lines.wave"), emitted(room, HERE.parent / "run/memory.wave")
        sizes = list(wrong_sizes(memory))
        planted = [("", lines), ("", memory), *((what, changed(lines, was, now)) for what, was, now in IN_A_PROGRAM), *sizes]
        with ThreadPoolExecutor(8) as pool:
            notices += filter(None, pool.map(lambda row: in_a_program(room, *row), planted))
    finally: shutil.rmtree(room)
    print("\n".join(notices) or f"{len(ISOLATES + ROWS)} rows ran as they should in {len(BUILDS)} builds, and {len(IN_THE_ALLOCATOR) + len(IN_A_PROGRAM) + len(sizes)} mistakes were noticed")
    sys.exit(bool(notices))


main()
