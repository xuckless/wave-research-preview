"""Libraries that `wave build --lib` makes, called from C, C++ and Rust as a program does that knows nothing of Wave.

  python3 tests/lib.py            the headers, the names that are seen, and each case of `lib/kit.c`, `lib/busy.c` and `lib/parts.c`:
                                  linked both ways, and under the sanitizers
  python3 tests/lib.py mistakes   each of MISTAKES put into a copy of the C, which some case has to notice

JOBS says how many programs are built and run at once, 8 if it does not. `cargo build` comes first.
"""
import functools, os, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

HERE = os.path.join(ROOT, "tests", "lib")
DRIVER = os.path.join(ROOT, "vendor", "libratev")
WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
JOBS = int(os.environ.get("JOBS", 8))
MAC = sys.platform == "darwin"
SHARED = "dylib" if MAC else "so"
STRICT = ["-Wall", "-Wextra", "-Wpedantic", "-Werror"]
OPEN = ["-D_DARWIN_C_SOURCE"] if MAC else ["-D_GNU_SOURCE"]
CALLER = ["-std=c11", *OPEN, *STRICT, "-O1", "-g", "-I", HERE]
FLAGS = ["-std=gnu11", "-O1", "-g", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fbracket-depth=65536", "-fno-sanitize-recover=all"]
# The name of each library and the program it is made of.
LIBRARIES = {"kit": "kit", "twin": "kit", "busy": "busy/busy", "parts": "parts/parts", "shapes": "parts/shapes"}
NEEDS = {"kit": ["kit", "twin"], "busy": ["busy"], "parts": ["parts", "shapes"]}
# How the library is made and linked: by `wave` itself, or here from its C with what the sanitizer needs.
WAYS = {
    "static": [], "shared": [], "address,undefined": ["-fsanitize=address,undefined"],
    "address in the allocator": ["-fsanitize=address,undefined", "-DWAVE_CHECKED"], "thread": ["-fsanitize=thread"],
}
PLAIN = ["static", "shared"]
# The first call takes its time to begin, so that others come and forks happen in the middle of it.
SLOW = "slow to begin"
WAYS[SLOW] = []
PAUSED = ("return begin(), atomic_store", "return usleep(2000), begin(), usleep(2000), atomic_store")
# The sanitizers have locks of their own, which may be locked for ever in a child, and memory of their own. That of threads
# has room for a few calls only, and waits for whoever holds a file when it ends.
OTHERS = [way for way in WAYS if way not in ("thread", SLOW)]
ONLY = {"first": list(WAYS), "forked": [*PLAIN, SLOW], "hands_of_child": PLAIN, "helpers_of_child": PLAIN, "trap_begins": PLAIN, "trap_deep_same": OTHERS, "trap_line_held": OTHERS, **dict.fromkeys(["come_and_go", "at_thread_end"], ["static"])}
FULL = "the stack is full, in "
REQUIRES = "70:14: trap: this `requires` of `half` is false: the sides are 1 and 0\n"
RECORD = "this `requires` of `half` is false: the sides are 1 and 0|70|14\n"


def from_outside(line, name, why):
    return f"{line}:15: trap: `{name}` was called from outside with {why}\n"


SPOILED = "86:5: trap: 5 + 9223372036854775807 does not fit in `i64`\n"
# What a case prints, what it says when it traps, and how it ends if not with that. The others print nothing and end well.
# Where C gets a number for each trap the case itself looks at what happened.
SAYS = {
    "kit trap_deep": ("", "131:4: trap: the stack is full: 10000 calls deep, in `deeper`; `calls` in wave.toml sets how many\n"), "kit trap_deep_small": ("", f"131:4: trap: {FULL}`deeper`\n"), "kit trap_deep_wide": ("", f"136:4: trap: {FULL}`wide`\n"),
    "kit trap_deep_same": ("", f"trap: {FULL}a value that is nested too deep\n"),
    "kit trap_overflow": ("", "12:44: trap: 9223372036854775807 + 1 does not fit in `i64`\n"),
    "kit trap_requires": ("", REQUIRES), "kit trap_line_held": ("", REQUIRES), "kit hook_gone": ("", REQUIRES),
    "kit hook": (RECORD, REQUIRES), "kit trap_together": (RECORD, REQUIRES), "kit hook_traps": ("hook\n", REQUIRES),
    "kit trap_null_list": ("", from_outside(32, "given", "a null pointer for `v`")), "kit trap_negative": ("", from_outside(32, "given", "a negative length for `v`")),
    "kit trap_too_long": ("", from_outside(32, "given", "a length for `v` that no list has")), "kit trap_null_struct": ("", from_outside(46, "shift", "a null pointer for `by`")),
    "kit trap_null_object": ("", from_outside(92, "counter_total", "a null pointer for `c`")), "kit trap_null_back": ("", from_outside(101, "counter_end", "a null pointer for `c`")),
    "busy trap_nested": ("", f"14:15: trap: {FULL}`there`\n"), "busy trap_item": ("", "37:26: trap: this assertion is false: the sides are 63 and 63\n"),
    "busy trap_begins": ("", "trap: the system refused to keep something for each thread: Resource temporarily unavailable\n"),
    "busy trap_within": ("", "37:26: trap: this assertion is false: the sides are 63 and 63\n"), "busy trap_called_back": ("", "53:27: trap: this assertion is false: the sides are 63 and 63\n"),
    "busy trap_deep_item": ("", f"23:4: trap: {FULL}`deeper`\n"), "busy said_before_trap": ("part 1 ", "37:26: trap: this assertion is false: the sides are 63 and 63\n"),
    "parts trap_elsewhere": ("shapes.wave:28:14: this `requires` of `half` is false: the sides are 1 and 0\n", "28:14: trap: this `requires` of `half` is false: the sides are 1 and 0\n"),
    "parts trap_here": ("parts.wave:11:15: `area` was called from outside with a null pointer for `s`\n", from_outside(11, "area", "a null pointer for `s`")),
    "kit trap_lost": ("", SPOILED + from_outside(92, "counter_total", "an object for `c` that a trap left half changed")), "kit trap_after": ("", SPOILED + "12:44: trap: 9223372036854775807 + 1 does not fit in `i64`\n"),
    "kit hook_in_call": ("5 + 9223372036854775807 does not fit in `i64`|86|5\n", SPOILED, 0), "kit hook_in_call_traps": ("hook\n", SPOILED),
    "kit survives": ("", None, 0), "kit survives_room": ("", None, 0), "kit survive_together": ("", None, 0), "busy item_stops": ("", None, 0), "busy within_c": ("", None, 0), "busy hook_lost": ("", None, 0),
    "busy lines": ("".join(sorted(f"line {i}\n" for i in range(200) for _ in range(4))), ""),
}
# What the header says of a function, above it.
NOTES = {
    "int64_t kit_add(": "/* May trap. */", "double kit_halves(": "/* May trap. */", "bool kit_is_odd(": "", "int32_t kit_known(": "/* Gives a kit_err or kit_ok. */",
    "int32_t kit_mean(": "/* Gives a kit_err, kit_ok, or kit_trapped on a null pointer or an impossible length. */", "int32_t kit_counter_add(": "/* Gives a kit_err, kit_ok, or kit_trapped after a trap. */", "kit_counter *kit_counter_new(": "/* Free with kit_counter_free; may trap. */",
    "bool kit_chain_same(": "/* May trap. */", "int64_t busy_rest(": "/* Comes back when all is done; may trap. */", "int64_t busy_there(": "/* May trap. */",
}
# What `wave build` does not make, and why.
REFUSED = [
    (["build", "--lib", "tests/lib/refused/absent/absent.wave"], "absent.wave:2:15: E0814 nothing that the program is linked with has the C function `half`"),
    (["build", "--lib", "tests/lib/kit.wave", "-o", "Kit-1"], "`Kit-1` is no name for a library"),
    (["build", "--lib", "tests/lib/kit.wave", "-o", "somewhere/1kit"], "`somewhere/1kit` is no name for a library"),
    (["build", "--lib", "tests/run/names.wave"], "it has no `pub extern fn`, so there is nothing to call"),
    (["build", "--lib", "tests/lib/kit.wave", "--tests"], "wave build"),
    (["build", "tests/lib/kit.wave", "--lib", "tests/lib/names.wave"], "wave build"),
    (["build", "--lib", "tests/lib/kit.wave", "--threads"], "wave build"),
    (["build", "--lib", "tests/lib/kit.wave", "--cpu", "x86-64,x86-64-v3"], "E0001 not in 0.3: a library for several processors; `--cpu` takes one of them"),
    # `wave_once` is the runtime's.
    (["build", "--lib", "tests/lib/names.wave", "-o", "wave"], "names.wave:4:15: E0805 the export `once` is called `wave_once` in C, and the runtime has something of that name; `-o` gives the library another"),
    (["build", "--lib", "tests/lib/names.wave", "-o", "a"], "names.wave:8:15: E0805 the export `a_b` is called `a_b` in C, and the export `b` is called so too"),
]


def account(args, ended, out, err):
    """All that there is to know of a command that went wrong. It may do so only now and then, on a busy machine."""
    text = lambda t: t.decode(errors="replace") if isinstance(t, bytes) else t or ""
    return f"{' '.join(map(str, args))}\n{ended}, at a load of {os.getloadavg()[0]:.1f}\n{text(out)[-4000:]}{text(err)[-4000:]}"


def told(args, **more):
    try:
        return subprocess.run(args, capture_output=True, text=True, timeout=600, **more)
    except subprocess.TimeoutExpired as e:
        raise AssertionError(account(args, "it did not end", e.stdout, e.stderr)) from None


def right(args, **more):
    done = told(args, **more)
    assert done.returncode == 0, account(args, f"it ended with {done.returncode}", done.stdout, done.stderr)


def clang(*args, **more):
    right(["clang", *args], **more)


def cases(library):
    return re.findall(r"CASE\((\w+)\)[,}]", open(os.path.join(HERE, f"{library}.c")).read())


def wave(*args):
    right([WAVE, *args])


@functools.cache
def shipped(folder):
    """All libraries as people get them."""
    for name, source in LIBRARIES.items():
        wave("build", "--lib", os.path.join(HERE, f"{source}.wave"), "-o", os.path.join(folder, name))
    return folder


@functools.cache
def driver(folder, *flags):
    into = tempfile.mkdtemp(dir=folder)
    parts = [os.path.join(DRIVER, f"{p}.c") for p in ["common", "socket", "posix", "version", *(["epoll", "uring"] if sys.platform == "linux" else ["kqueue"])]]
    clang(*FLAGS, *flags, "-c", *parts, cwd=into)
    return [os.path.join(into, f) for f in os.listdir(into)]


# What is wrong, what is there, what stands there instead, how it is built, and the case that notices it.
MISTAKES = [
    ("a call that traps leaves its way back", "if (_setjmp(back.at)) {\nwave_back_out(&back);\n", "if (_setjmp(back.at)) {\n", "static", "kit trap_after"),
    ("what a trap left half changed is given on", "wave_break(p0);\n", "", "static", "kit survives"),
    ("a queue whose room has moved is given on", "wave_break(p0);\n", "", "address,undefined", "kit survives_room"),
    ("a trap goes back over C", "wave_back *way = wave_way_back; wave_way_back = NULL", "wave_back *way = wave_way_back", "static", "busy trap_within"),
    ("a trap in a beginning goes back", "  WAVE_NO_WAY_BACK;\n  pid_t mine", "  pid_t mine", "static", "busy trap_begins"),
    ("a trap in a loop is forgotten", "  if (!l->trapped) return;\n", "  return;\n", "static", "busy item_stops"),
    ("what a hand trapped on stays with it", "  wave_last.said = l->said;\n", "", "static", "busy item_stops"),
    ("a hook that traps comes back", "  if (wave_last.tells) _Exit(TRAPPED);\n", "", "static", "kit hook_in_call_traps"),
    ("a thread that ends keeps its shelves", "pthread_key_create(&wave_shelves_key, wave_shelves_end)", "pthread_key_create(&wave_shelves_key, NULL)", "static", "kit come_and_go"),
    ("a thread that ends keeps the room for its line", "enum { LONG_LINE = 0 };", "enum { LONG_LINE = 1 << 16 };", "static", "busy come_and_go"),
    ("each of the first threads has a seed", "return atomic_compare_exchange_strong(&wave_seed, &none, mine) ? mine : none;", "return usleep(200), atomic_store(&wave_seed, mine), mine;", "static", "kit first"),
    ("nobody waits for the one that begins", "if (seen == mine) sched_yield();\n    else", "if (seen == mine) return;\n    else", SLOW, "kit first"),
    ("a child waits for one that is not there", "if (seen == mine) sched_yield();", "if (seen) sched_yield();", SLOW, "kit forked"),
    ("a fork does not wait for the slabs", "pthread_atfork(wave_slabs_hold, wave_slabs_let_go, wave_slabs_let_go)", "0", "static", "kit forked"),
    ("a fork does not wait for the hands", "pthread_atfork(wave_hands_hold, wave_hands_let_go, wave_hands_forget)", "0", "static", "busy forked"),
    ("a child counts on helpers that it does not have", "  pool->waiting = pool->threads = pool->idle = 0;\n", "", "static", "busy helpers_of_child"),
    ("a child counts on hands that it does not have", "wave_hands.newest = NULL, wave_hands.started = 0;", "wave_hands.newest = NULL;", "static", "busy hands_of_child"),
    ("a lock is taken twice where a child began again", "if (wave_fork_begins(&wave_slabs_fork)) ", "", SLOW, "kit forked"),
    ("only the calls are counted, and not the stack", " || (uintptr_t)__builtin_frame_address(0) < (uintptr_t)(depth))", ")", "static", "kit trap_deep_small"),
    ("any stack is that of the thread", "- wave_stack.low >= wave_stack.size) return 0;", "- wave_stack.low >= wave_stack.size) {}", "static", "kit other_stack"),
    ("an item looks at the stack of the caller", "(((depth) & (DEEPEST - 1)) | wave_depth_here())", "(depth)", "static", "busy trap_deep_item"),
    ("a value nests without end", "wave_go_down(); ", "", "static", "kit trap_deep_same"),
    ("C may come back without end", "(t, wave_depth_here()", "(t, 0", "static", "busy trap_nested"),
    ("every thread says why it traps", "if (!atomic_compare_exchange_strong(&whose, &nobody, &wave_me))", "if (false)", "static", "kit trap_together"),
    ("a hook that traps waits for itself", "    if (nobody == &wave_me) _Exit(TRAPPED);\n", "", "static", "kit hook_traps"),
    ("a trap waits for whoever prints", "if (!ftrylockfile(stdout)) fflush(stdout), funlockfile(stdout);", "fflush(stdout);", "static", "kit trap_line_held"),
    ("what was printed is lost", "if (!ftrylockfile(stdout)) fflush(stdout), funlockfile(stdout);", "", "static", "busy said_before_trap"),
    ("the hook is not called", "  if (hook) hook(&trap);\n", "", "static", "kit hook"),
    ("our threads take the signals of others", "  pthread_sigmask(SIG_SETMASK, &all, &before);\n", "  pthread_sigmask(SIG_SETMASK, NULL, &before);\n", "static", "busy signals_stay"),
    ("the caller's signals are held back", "  pthread_sigmask(SIG_SETMASK, &before, NULL);\n", "", "static", "busy quiet_signals"),
    ("a lookup comes back to tasks that are gone", "  if (last) free(x->io.home);\n", "  free(x->io.home);\n", "address,undefined", "busy given_up"),
    ("a driver stays open", "  ratev_driver_close(x->io.driver);\n", "", "static", "busy files_come_back"),
    ("a trap names the first file", "{text, WAVE_PATH(at), ", "{text, wave_file, ", "static", "parts trap_elsewhere"),
    ("a negative length is taken", "p0_len < 0", "false", "static", "kit trap_negative"),
    ("a length that no list has is taken", "p0_len > WAVE_MOST(sizeof *p0)", "false", "static", "kit trap_too_long"),
    ("a null pointer is handed on", "if (!p0) p0 = (void *)wave_nowhere;", "", "static", "busy nothing_handed_on"),
    ("a null pointer is taken", "!p0 && p0_len", "false", "static", "kit trap_null_list"),
]


ONE_AT_A_TIME = threading.Lock()


def caller(folder, library, way, mistake=None):
    """The program that calls `library`, and perhaps a library with one place changed."""
    into = tempfile.mkdtemp(dir=folder)
    program, source = os.path.join(into, library), os.path.join(HERE, f"{library}.c")
    with ONE_AT_A_TIME:
        whole = shipped(folder)
    if way in PLAIN and not mistake:
        files = [os.path.join(whole, f"lib{name}.{'a' if way == 'static' else SHARED}") for name in NEEDS[library]]
        clang(*CALLER, "-I", whole, source, *files, *([f"-Wl,-rpath,{whole}"] if way == "shared" else []), "-lm", "-lpthread", "-o", program)
        return program
    files = []
    for name in NEEDS[library]:
        c = os.path.join(into, f"{name}.c")
        wave("build", "--lib", os.path.join(HERE, f"{LIBRARIES[name]}.wave"), "-o", c)
        text = open(c).read()
        for old, new in [*([mistake] if mistake else []), *([PAUSED] if way == SLOW else [])]:
            assert old in text, f"there is no {old}"
            text = text.replace(old, new)
        open(c, "w").write(text)
        own = [os.path.join(HERE, "busy", "own.c")] if name == "busy" else []
        for part in [c, *own]:
            files.append(os.path.join(into, f"{name}.{len(files)}.o"))
            clang(*FLAGS, *WAYS[way], "-c", part, "-o", files[-1])
    with ONE_AT_A_TIME:
        files += driver(folder, *WAYS[way]) if library == "busy" else []
    # Here nothing hides the C of the library, so the caller has no names like it.
    clang(*CALLER, *WAYS[way], "-DBOTH_IN_ONE", "-I", into, source, *files, "-lm", "-lpthread", "-o", program)
    return program


def wrong(program, library, case):
    """What is wrong with a case, or None."""
    prints, says, *ends = SAYS.get(f"{library} {case}", ("", ""))
    try:
        done = subprocess.run([program, case], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=100, env={**os.environ, "TSAN_OPTIONS": "report_signal_unsafe=0", **({"ASAN_OPTIONS": "detect_leaks=0"} if says or ends else {})})
    except subprocess.TimeoutExpired as e:
        return account([program, case], "it did not end", e.stdout, e.stderr)
    said = re.sub(r"^\S*\.wave:\s?", "", done.stderr, flags=re.M) if says is not None else None
    out = "".join(sorted(done.stdout.splitlines(True))) if case == "lines" else done.stdout
    if (done.returncode, out, said) != (*(ends or [101 if says else 0]), prints, says):
        return account([program, case], f"it ended with {done.returncode}", done.stdout, done.stderr)


# ---- what is made, and what is seen of it

def functions(folder, name):
    """What the header says there is."""
    return set(re.findall(rf"\b({name}_\w+)\((?!\*)", re.sub(r"/\*.*?\*/", "", open(os.path.join(folder, f"{name}.h")).read())))


def seen(folder):
    for name in LIBRARIES:
        for file, how in [(f"lib{name}.a", "-g"), (f"lib{name}.{SHARED}", "-g" if MAC else "-D")]:
            lines = [l.split() for l in told(["nm", how, os.path.join(folder, file)]).stdout.splitlines()]
            found = {l[2].removeprefix("_") if MAC else l[2] for l in lines if len(l) == 3 and l[1] not in "Uvw"}
            # The linker of Linux may add marks of its own.
            found -= set() if MAC else {"_init", "_fini", "_edata", "_end", "__bss_start"}
            yield f"what is seen of {file}", None if found == functions(folder, name) and found else f"not the same: {found ^ functions(folder, name)}"


def ways_back(folder):
    """An export that says no `fails`, or cannot trap once it has begun, is the C that it would be without the others."""
    c = os.path.join(folder, "ways.c")
    wave("build", "--lib", os.path.join(HERE, "kit.wave"), "-o", c)
    made = {name: body for name, body in re.findall(r'C_NAME\("\w+?_(\w+)"\);\n(.*?)\n}\n', open(c).read(), re.S)}
    found = {name for name, body in made.items() if "_setjmp" in body}
    yield "who sets a way back", None if len(made) > 25 and found == {"words", "counter_add", "counter_split", "queue_join"} else f"{len(made)}: {found}"


def headers(folder):
    lines = "".join(open(os.path.join(folder, f"{name}.h")).read() for name in LIBRARIES).splitlines()
    for start, note in NOTES.items():
        above = next(lines[i - 1] for i, line in enumerate(lines) if line.startswith(start))
        yield f"the note above {start}", None if above == note or not note and not above.startswith("/*") else above
    also = "/* A program with libbusy.a is linked with -lm as well. */"
    yield "what else is linked", None if [l for l in lines if "as well" in l] == [also] else "not said once"
    includes = "".join(f'#include "{name}.h"\n' for name in LIBRARIES)
    for language, version in [("c", "c11"), ("c", "c2x"), ("c++", "c++11"), ("c++", "c++20")]:
        done = told(["clang", "-x", language, f"-std={version}", *STRICT, "-I", folder, "-fsyntax-only", "-"], input=includes * 2 + "int main(void) { return 0; }\n")
        yield f"the headers as {version}", done.stderr[:1000] or None
    program = os.path.join(folder, "plus")
    text = f'{includes}int main() {{ int64_t n; kit_counter *c = kit_counter_new(); return kit_counter_add(c, nullptr, 0, 1, &n) != kit_err_empty || twin_add(1, 2) != 3; }}\n'
    clang("-x", "c++", "-std=c++11", "-I", folder, "-", "-x", "none", *[os.path.join(folder, f"lib{n}.a") for n in NEEDS["kit"]], "-lpthread", "-lm", "-o", program, input=text)
    yield "called from C++", None if told([program]).returncode == 0 else "it gives something else"


def from_rust(folder):
    for kind in ["static", "dylib"]:
        # Each alone, since the linker would take the shared one.
        into = tempfile.mkdtemp(dir=folder)
        shutil.copy(os.path.join(folder, "libkit.a" if kind == "static" else f"libkit.{SHARED}"), into)
        program = os.path.join(into, "from_rust")
        made = told(["rustc", "--edition", "2021", "-O", os.path.join(HERE, "kit.rs"), "-L", into, "-l", f"{kind}=kit", "-C", f"link-arg=-Wl,-rpath,{into}", "-o", program])
        done = told([program]) if made.returncode == 0 else made
        yield f"from Rust, {kind}", None if (done.returncode, done.stdout) == (0, "right\n") else done.stderr[:1500]


def loaded(folder):
    program = os.path.join(folder, "load")
    clang(*CALLER, os.path.join(HERE, "load.c"), "-lpthread", *([] if MAC else ["-ldl"]), "-o", program)
    done = told([program, os.path.join(folder, f"libkit.{SHARED}")])
    yield "loaded and let go", None if done.returncode == 0 else f"{done.returncode} {done.stderr[:500]}"


def debugged(folder):
    """Whoever links a library that was made with `--sanitize` hears nothing of our files. The options stand in any order."""
    into = tempfile.mkdtemp(dir=folder)
    for name, orders in [("kit", [["--sanitize", "--lib", "FILE", "-o", "OUT"], ["-o", "OUT", "FILE", "--sanitize", "--lib"]]), ("busy", [["--lib", "--sanitize", "FILE", "-o", "OUT"]])]:
        for order in orders:
            args = [{"FILE": os.path.join(HERE, f"{LIBRARIES[name]}.wave"), "OUT": os.path.join(into, name)}.get(a, a) for a in order]
            wave("build", *args)
            program = os.path.join(into, "caller")
            for file in [f"lib{name}.a", f"lib{name}.{SHARED}"]:
                open(program + ".c", "w").write(f'#include "{name}.h"\nint main(void) {{ {name}_on_trap(0); return 0; }}\n')
                made = [told(c) for c in [["clang", "-g", "-I", into, "-c", program + ".c", "-o", program + ".o"], ["clang", "-fsanitize=address,undefined", program + ".o", os.path.join(into, file), "-lm", "-lpthread", "-o", program], *([["dsymutil", program]] if MAC else [])]]
                yield f"{file} by {' '.join(order)}", "".join(f"{m.returncode} {m.stderr[:500]}" for m in made if m.returncode or m.stderr) or None


def example(folder):
    """`examples/tally.wave`, built as it says itself."""
    into = tempfile.mkdtemp(dir=folder)
    for end in ["wave", "c", "rs"]:
        shutil.copy(os.path.join(ROOT, "examples", f"tally.{end}"), into)
    commands = re.findall(r"^//   (.+)$", open(os.path.join(into, "tally.wave")).read(), re.M)
    for command in commands:
        program, *args = command.split()
        done = told([{"wave": WAVE}.get(program, program), *args], cwd=into)
        yield command, None if done.returncode == 0 else done.stderr[:1500]
    for caller in ["./tally_c", "./tally_rs"]:
        for texts, prints in [(["a b", "b c"], "4 words, and 2 times b\n"), ([], "no words\n")]:
            done = told([caller, *texts], cwd=into)
            yield f"{caller} {texts}", None if (done.returncode, done.stdout) == (0, prints) else done.stdout + done.stderr


def refused(folder):
    # The first line of each says with which code.
    folders = sorted(set(os.listdir(os.path.join(HERE, "refused"))) - {"absent"})
    named = [(f"tests/lib/refused/{f}/{f}.wave", open(os.path.join(HERE, "refused", f, f"{f}.wave")).read().split()[1]) for f in folders]
    for args, why in [*REFUSED, *((["build", "--lib", p, "-o", os.path.join(folder, os.path.basename(p)[:-5])], f" {code} ") for p, code in named)]:
        done = told([WAVE, *args], cwd=ROOT)
        said = done.stdout + done.stderr
        yield " ".join(args), None if done.returncode in (1, 2) and why in said else f"{done.returncode} {said[:500]}"
    left = [f for f in os.listdir(folder) if f.endswith(".parts") or any(f.startswith((g, f"lib{g}.")) for g in folders)]
    yield "nothing of these is left", None if not left else str(left)


def everything(folder):
    whole, bad = shipped(folder), []

    def note(what, why):
        print(f"{what}: {why or 'right'}", flush=True)
        bad.extend([what] if why else [])

    for look in [headers, seen, ways_back, from_rust, loaded, debugged, example, refused]:
        for what, why in look(whole):
            note(what, why)

    def tried(row):
        library, way = row
        program = caller(folder, library, way)
        runs = [case for case in cases(library) if way in ONLY.get(case, [w for w in WAYS if w != SLOW])]
        # Some go wrong only now and then.
        return [(f"{library} {case}, {way}", next(filter(None, (wrong(program, library, case) for _ in range(10 if case == "first" else 1))), None)) for case in runs]

    with ThreadPoolExecutor(JOBS) as pool:
        for rows in pool.map(tried, [(library, way) for way in WAYS for library in NEEDS]):
            for what, why in rows:
                note(what, why)
    print(f"{len(bad)} wrong")
    return bad


def mistakes(folder):
    def missed(row):
        what, *change, way, name = row
        library, case = name.split()
        program = caller(folder, library, way, change)
        # Some show only when two threads meet, and those of a beginning have one chance in each run.
        why = next(filter(None, (wrong(program, library, case) for _ in range(300 if case in ("first", "forked") else 8))), None)
        shutil.rmtree(os.path.dirname(program))
        return what, why

    unseen = []
    with ThreadPoolExecutor(JOBS) as pool:
        for what, why in pool.map(missed, MISTAKES):
            print(f"{what}: {' '.join(why.split())[:200] if why else 'NOT NOTICED'}", flush=True)
            unseen += [] if why else [what]
    return unseen


if __name__ == "__main__":
    folder = tempfile.mkdtemp(prefix="wave_lib_", dir=os.environ.get("TMPDIR"))
    try:
        sys.exit(bool(mistakes(folder) if sys.argv[1:] == ["mistakes"] else everything(folder)))
    finally:
        shutil.rmtree(folder, ignore_errors=True)
