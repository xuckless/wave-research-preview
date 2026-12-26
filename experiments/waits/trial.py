#!/usr/bin/env python3
"""What it costs when the whole `session` of examples/http.wave runs in one isolate that is open while it waits, and what a
trap in there leaves. Nothing of it is in the compiler: this changes the C, and turns.h is what it puts in.

    cargo build && python3 experiments/waits/trial.py [SECONDS]
"""
import ctypes, os, re, resource, shutil, socket, statistics, struct, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.append(str(ROOT / "tools"))
import cache
WAVE = ROOT / "target" / "debug" / "wave"
# The server takes no more than 1,000 at once.
OPEN, TRAPPED, RUNS = 900, 10000, 7
MARK = "changes"
# A path that is none. The answer to it needs no isolate of its own.
REFUSED = "a b"
SECONDS = 0 if sys.argv[1:2] == [MARK] else float((sys.argv[1:] or [4])[0])


def told(args, **more):
    p = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=300, **more)
    if p.returncode: sys.exit(f"{' '.join(map(str, args))[:300]}\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
    return p.stdout


def once(text, old, new):
    assert text.count(old) == 1, (text.count(old), old)
    return text.replace(old, new)


def piece(size):
    """A heap that begins with a block of `size` bytes from the ordinary allocator, instead of 64 KB of its own."""
    def change(c):
        # A checked build has an allocator without slabs.
        if "wave_charge(SLAB);" not in c: return c
        c = once(c, "static void *wave_isolate_fill(int c) {", "static uint8_t *wave_first_piece(size_t bytes);\nstatic void *wave_isolate_fill(int c) {")
        c = once(c, "  if (left < size) {\n    wave_charge(SLAB);", f"""  if (left < size && !s) {{
    if (!wave_in->first && !(wave_in->left = {size}, wave_in->first = wave_first_piece({size}))) return NULL;
    uint32_t rest = size % 16 ? wave_in->left : wave_in->left / 16 * 16;
    if (rest >= size) return wave_in->left = rest - size, wave_in->first + {size} - rest;
  }}
  if (left < size) {{
    wave_charge(SLAB);""")
        c = once(c, "static void *wave_get_large(size_t bytes) {", """static uint8_t *wave_first_piece(size_t bytes) {
  wave_charge(bytes);
  uint8_t *p = wave_get_line(bytes + TAIL);
  if (p) wave_tail_in(p, bytes);
  return p;
}
static void *wave_get_large(size_t bytes) {""")
        c = once(c, "own->slabs = NULL,", "own->slabs = NULL, own->first = NULL, own->left = 0,")
        c, n = re.subn(r"(struct wave_slab \*slabs;[^\n]*\n)", r"\1  uint8_t *first;\n  uint32_t left;\n", c, count=1)
        assert n == 1
        return c
    return change


def waits(c):
    name = r"session\$\w+"
    c = once(c, "\nstruct task {\n", "\nstruct task {\n  void *waits;\n")
    c = once(c, "// `await isolate.run`, copied behind", (HERE / "turns.h").read_text() + "// `await isolate.run`, copied behind")
    ahead = "typedef struct turn_work turn_work;\nstatic void turn_swap_in(turn_work *);\nstatic void turn_swap_out(turn_work *);\nstatic void turn_grow_timers(wave_tasks *);\nstatic uint8_t *turn_room(turn_work *, string *, int64_t);\n"
    c = once(c, "static void wave_timer_set(", ahead + "static void wave_timer_set(")
    c = once(c, "wave_grow((wave_list *)&x->timers, sizeof(wave_timer *));\n  *t", "turn_grow_timers(x);\n  *t")
    # An answer of the driver comes while none of its tasks runs.
    c = once(c, "got ? wave_string_room(&n->read, got) : NULL, (size_t)got);\n  if (got)", "room, room ? (size_t)got : 0);\n  if (room)")
    c = once(c, "  ratev_driver_take(x->io.driver, d->user, room", "  void *of = n->w.who->waits;\n  uint8_t *room = !got ? NULL : of ? turn_room(of, &n->read, got) : wave_string_room(&n->read, got);\n  ratev_driver_take(x->io.driver, d->user, room")
    c = once(c, "    string_drop(&n->read);\n    n->fd = -1", "    void *of = wave_in || !n->read.cap ? NULL : n->w.who->waits;\n    if (of) turn_swap_in(of);\n    string_drop(&n->read);\n    if (of) turn_swap_out(of);\n    n->fd = -1")
    # The outermost isolate of a first try is the one inside of `session`.
    c = once(c, "  if (wave_in) WAVE_HEARD;", "  if (wave_in && wave_in->outer) WAVE_HEARD;")
    c = once(c, "  while (wave_in->outer) wave_in = wave_in->outer;\n  wave_thrown", "  while (wave_in->outer && wave_in->outer->outer) wave_in = wave_in->outer;\n  wave_thrown")
    c, n = re.subn(rf"(struct task\$\w+_frame \{{\n)((?:(?!\n\}};).)*?{name}_frame )", r"\1  turn_work waits;\n\2", c, count=1, flags=re.S)
    assert n == 1
    call = re.search(rf"resume\$1: ;\nif \(\(s = ({name})\(t, &frame->callee\.{name}\)\) <= CALLS\) \{{\nframe->at = 1;\nreturn s;\n\}}\n", c)
    text = f"""frame->waits.open = frame->waits.ended = false, frame->waits.scope = t->scope;
resume$1: ;
{{
turn_work *w = &frame->waits;
if (!w->open) wave_isolate_in(&w->w, turn_most, LONGEST), w->w.own.most = (size_t)turn_most, w->open = true, t->waits = w; else turn_in(w);
if (!w->ended && !_setjmp(w->w.own.back)) {{
s = {call[1]}(t, &frame->callee.{call[1]});
if (s <= CALLS) {{ turn_out(w); frame->at = 1; return s; }}
}} else {{
turn_forget(t, w);
wave_net_close(t, *(int32_t *)&env->c_9);
}}
w = &frame->waits;
wave_isolate_out(&w->w);
wave_isolate_over(&w->w);
t->waits = NULL;
}}
"""
    return c.replace(call[0], text)


WAYS = {"as it is": lambda c: c, "session in an isolate": waits, "that begins with 4 KB": lambda c: piece(4096)(waits(c)), "that begins with 1 KB": lambda c: piece(1024)(waits(c))}
# The same heaps in open.wave, without a network. The first has functions in place of isolates.
HEAPS = {"no isolate": lambda c: c, "an isolate": lambda c: c, "a heap that begins with 4 KB": piece(4096), "a heap that begins with 1 KB": piece(1024)}

# What the counts below have to notice: neither the connection nor the heap is given back.
FORGETS = "that forgets both"
CHANGES = {**WAYS, **HEAPS, FORGETS: lambda c: once(once(waits(c), "wave_net_close(t, *(int32_t *)&env->c_9);", "shutdown(*(int32_t *)&env->c_9, SHUT_RDWR);"), "wave_isolate_over(&w->w);\nt->waits", "wave_opened = w->w.own.outer;\nt->waits")}
# What is built and how, and a limit that the first 16 KB of a body go over by themselves: later the list that they are added to
# always needs more than the read. The second has a piece of 64 KB for the head by then. The first counts each block, and in
# the third the head fits into its 1 KB.
SANITIZED = [
    ("session in an isolate", "address and undefined", ["--sanitize"], "", 15 << 10),
    ("session in an isolate", "thread", [], "-fsanitize=thread", 72 << 10),
    ("that begins with 1 KB", "thread", [], "-fsanitize=thread", 15 << 10),
]


def built(room, name, text, flags=(), more=""):
    """`text`, changed as `name` says, built with `flags` for `wave` and with `more` for clang."""
    into = room / re.sub(r"\W", "_", name + "".join(flags) + more)
    into.mkdir()
    (into / "it.wave").write_text(text)
    (into / "clang").write_text(f"#!/bin/sh\ncase \" $* \" in *\" - \"*) exec python3 -B {Path(__file__).resolve()} {MARK} '{name}' {shutil.which('clang')} \"$@\" {more} ;; esac\nexec {shutil.which('clang')} \"$@\" {more}\n")
    (into / "clang").chmod(0o755)
    told([WAVE, "build", into / "it.wave", "-o", into / "it", *flags], env={**os.environ, "PATH": f"{into}:{os.environ['PATH']}"})
    return into / "it"


def server(room, name, *how):
    text = (ROOT / "examples" / "http.wave").read_text().split("// ---- Tests")[0]
    # A mistake in the code that waits, which `answered` does not hold.
    text = once(text, "                let out = await answered(r, answer)\n", "                if r.path == \"/trap\" { term_trap(len(r.path)) }\n                let out = await answered(r, answer)\n")
    # Whoever stays may have to wait for the others: a machine may take seconds for a new connection, from any server.
    text = once(text, "const patience: i64 = 10_000\n", "const patience: i64 = 600_000\n")
    text += "\nfn term_trap(n: i64) needs {} { let few = [1, 2, 3]\n    assert few[n % 3] == n }\n"
    return built(room, name, text, *how)


def usage(p):
    told_us = (ctypes.c_uint64 * 64)()
    assert not ctypes.CDLL(None).proc_pid_rusage(p.pid, 4, ctypes.byref(told_us))
    return told_us


def memory(p):
    if sys.platform == "linux": return int(re.search(r"VmRSS:\s+(\d+)", Path(f"/proc/{p.pid}/status").read_text())[1]) * 1024
    return usage(p)[2 + 7]


class Server:
    def __init__(self, program, **more):
        self.said = open(f"{program}.said", "w+")
        self.p = subprocess.Popen([program], stdout=subprocess.PIPE, stderr=self.said, text=True, env={**os.environ, **more})
        self.port = int(self.p.stdout.readline().split()[1])

    def __enter__(self): return self
    def __exit__(self, *_): self.p.kill(), self.p.wait()

    def instructions(self): return usage(self.p)[2 + 29] if sys.platform == "darwin" else 0

    def seconds(self):
        if sys.platform == "linux":
            r = Path(f"/proc/{self.p.pid}/stat").read_text().rsplit(")", 1)[1].split()
            return (int(r[11]) + int(r[12])) / os.sysconf("SC_CLK_TCK")
        m, s = told(["ps", "-o", "time=", "-p", self.p.pid]).strip().split(":")
        return 60 * int(m) + float(s)

    def files(self):
        if sys.platform == "linux": return len(os.listdir(f"/proc/{self.p.pid}/fd"))
        return told(["lsof", "-nP", "-a", "-p", self.p.pid, "-d", "0-99999"]).count("\n") - 1

    def files_at_rest(self, wanted):
        """Whoever was refused has a second to leave, and the last ones may be on their way."""
        for _ in range(30):
            if (n := self.files()) <= wanted: break
            time.sleep(0.1)
        return n

    def errors(self):
        self.said.seek(0)
        return self.said.read()

    def connect(self):
        for _ in range(20):
            try: s = socket.create_connection(("127.0.0.1", self.port), timeout=2)
            except TimeoutError: continue
            s.settimeout(20)
            return s
        sys.exit("no connection")

    def ask(self, path="/", keep=False):
        s = self.connect()
        s.sendall(f"GET {path} HTTP/1.1\r\nHost: a\r\n\r\n".encode())
        got = s.recv(4096)
        if keep: return s
        # Forgotten at once by both sides, or thousands of them take all ports.
        s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        return s.close(), got


def heaps(room):
    """How much memory an open isolate has, as open.wave has them. Nothing here needs a network."""
    print(f"## {OPEN} open isolates that hold what a session keeps\n\n| | KB for each |\n|---|---|")
    text = (HERE / "open.wave").read_text()
    for name in HEAPS:
        it = built(room, name, once(text, "isolate.run(mb(1000), sec(600), held, left - 1) catch _ { -1_000_000 }", "held(left - 1)").replace("import isolate\n", "") if name == "no isolate" else text)
        took = []
        for count in (0, OPEN):
            p = subprocess.Popen([it, str(count)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            assert p.stdout.readline() == "open\n"
            took.append(memory(p))
            assert int(p.communicate("\n", timeout=20)[0]) >= 0
        print(f"| {name} | {(took[1] - took[0]) / OPEN / 1024:.1f} |", flush=True)


def requests(made, load):
    # In turns, and the middle of them: a machine may have two speeds for the same program.
    rows = {name: [] for name in WAYS}
    for _ in range(RUNS):
        for name in WAYS:
            with Server(made[name]) as s:
                count, bad, *_ = map(float, told([load, s.port, SECONDS, 64, 0, 0, 0, "/"]).split()[:6])
                assert not bad
                rows[name].append((count / SECONDS, s.seconds() / count * 1e6, s.instructions() / count))
    print(f"\n## Requests, one after the other on 64 connections that stay, the middle of {RUNS} runs of {SECONDS:g} s in turns\n")
    print("| | Requests a second | Against the first, in the same turn | Processor time for each | Instructions, on macOS |\n|---|---|---|---|---|")
    for name, all_of in rows.items():
        against = sorted(100 * (a[0] / b[0] - 1) for a, b in zip(all_of, rows["as it is"]))
        rate, seconds, each = map(statistics.median, zip(*all_of))
        print(f"| {name} | {rate:,.0f} | {statistics.median(against):+.1f}% ({against[0]:+.1f} to {against[-1]:+.1f}) | {seconds:.2f} µs | {each:,.0f} |", flush=True)


def waiting(made):
    print(f"\n## {OPEN} connections that have asked once and wait\n\n| | KB for each |\n|---|---|")
    for name in WAYS:
        with Server(made[name]) as s:
            s.ask()
            before = memory(s.p)
            all_of = [s.ask(keep=True) for _ in range(OPEN)]
            print(f"| {name} | {(memory(s.p) - before) / OPEN / 1024:.1f} |", flush=True)
            for c in all_of: c.close()


def trapped(made):
    print(f"\n## {TRAPPED:,} sessions that trap, while 10 others ask in between\n\n| | Trapped | Files before and after | KB before, after half and after all | The others |\n|---|---|---|---|---|")
    for name in [*list(WAYS)[1:], FORGETS]:
        count = 500 if name == FORGETS else TRAPPED
        with Server(made[name]) as s:
            for _ in range(300): s.ask("/trap")
            others, well = [s.ask(keep=True) for _ in range(10)], 0
            files, sizes = s.files(), [memory(s.p)]
            for _ in range(2):
                for k in range(count // 2):
                    others[k % 10].sendall(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n")
                    assert s.ask("/trap")[1] == b""
                    well += others[k % 10].recv(4096).startswith(b"HTTP/1.1 200")
                sizes.append(memory(s.p))
            print(f"| {name} | {count:,} | {files}, {s.files_at_rest(files)} | {', '.join(f'{b // 1024:,}' for b in sizes)} | {well:,} answers |", flush=True)


def sanitized(room):
    print("\n## Under the sanitizers\n\nSessions that trap, that leave in the middle of a line, and that go over the limit, in a turn or while an answer lands between two turns.\n")
    print("| | Sanitizer | Over the limit while an answer lands | Files before and after | Said |\n|---|---|---|---|---|")
    for name, sanitizer, flags, more, tight in SANITIZED:
        program, landed, files, said = server(room, name, flags, more), 0, [], ""
        for most in (tight, 128 << 10, 192 << 10):
            with Server(program, MOST=str(most)) as s:
                s.ask(REFUSED)
                before = s.files()
                for size in range(1000, 100_000, 3000):
                    s.ask("/trap")
                    with s.connect() as c: c.sendall(b"GET / HT")
                    with s.connect() as c:
                        try:
                            c.sendall(b"POST /echo HTTP/1.1\r\nHost: a\r\nContent-Length: %d\r\n\r\n" % size)
                            time.sleep(0.01)
                            c.sendall(b"x" * size)
                            c.recv(100)
                        except OSError: pass
                    assert s.ask(REFUSED)[1].startswith(b"HTTP/1.1 400"), (name, most, s.errors()[-3000:])
                files.append(f"{before} {s.files_at_rest(before)}")
                landed += s.errors().count("over the limit in an answer")
                said += "".join(l for l in s.errors().splitlines(True) if "ERROR" in l or "WARNING" in l or "runtime error" in l)
        assert landed, "that never happened"
        print(f"| {name} | {sanitizer} | {landed} | {', '.join(files)} | {said.strip() or 'nothing'} |", flush=True)


def main():
    resource.setrlimit(resource.RLIMIT_NOFILE, (min(8192, resource.getrlimit(resource.RLIMIT_NOFILE)[1]), resource.getrlimit(resource.RLIMIT_NOFILE)[1]))
    room = Path(tempfile.mkdtemp(prefix="wave-waits-"))
    try:
        heaps(room)
        load = room / "load"
        told(["clang", "-O2", ROOT / "experiments" / "away" / "load.c", "-lpthread", "-o", load])
        made = {name: server(room, name) for name in [*WAYS, FORGETS]}
        requests(made, load)
        waiting(made)
        trapped(made)
        sanitized(room)
    finally: shutil.rmtree(room)


if sys.argv[1:2] == [MARK]:
    text = sys.stdin.read()
    sys.exit(subprocess.run(sys.argv[3:], input=CHANGES[sys.argv[2]](text) if "static void wave_isolate_in(" in text else text, text=True).returncode)
if __name__ == "__main__": main()
