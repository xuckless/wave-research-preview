"""Programs that use `net`, interpreted and compiled, against peers written here with plain sockets.

  python3 tests/net.py            every row of PEERS and ALONE, run by `wave run` and compiled in each of LOWERINGS, and
                                  tests/net/random.wave on the driver of tests/net/driver.c, which answers at random,
                                  and those in IN_MEMORY on simulated time, which `wave run --seed` must match,
                                  and those that start children of the system, or in TESTED make them up
  python3 tests/net.py sanitized  the same, compiled in each of LOWERINGS under each of SANITIZERS, and with COLD files
  python3 tests/net.py mistakes   each of MISTAKES put into a copy of the runtime, which some row has to notice in the
                                  lowering that ships

One part at a time, since every way of running all rows opens about 340 connections, and after a few thousand quick ones
macOS takes no new ones for some seconds, whoever asks: other copies of this file, or anything else on the computer. So
whoever connects here asks again when the system has given up.
Only 127.0.0.1 is used and only ports that the system gives. `cargo build` comes first.
"""
import contextlib, functools, json, os, pathlib, random, re, resource, shutil, signal, socket, sqlite3, stat, struct, subprocess, sys, tempfile, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(ROOT, "tools"))
import alarm, cache

WAVE = os.path.abspath(os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave")))
DRIVER = os.path.join(ROOT, "vendor", "libratev")
PATIENCE = 40
# How a function that waits is compiled: the way that ships, and the one it is compared with.
LOWERINGS = {"state machines": [], "a thread for each task": ["--threads"]}
SEEDS = 3
FLAGS = ["-std=gnu11", "-O1", "-g", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fbracket-depth=65536", "-DWAVE_CHECKED", "-fno-sanitize-recover=all"]
SANITIZERS = {"address,undefined": "-fsanitize=address,undefined", "thread": "-fsanitize=thread"}
# Nobody can say which files the system has in memory. In this build it seems to have a few bytes at a time, or nothing, so
# reads stop and go on at any place. Elsewhere than on Linux it is never asked.
COLD = "cold files"
COLD_FILES = [
    ("a file is not in memory", "  struct open_how how = {", "  static _Thread_local unsigned turn;\n  if ((turn = turn * 5 + 3) & 8) return errno = WOULD_WAIT, -1;\n  struct open_how how = {"),
    ("a few bytes are", "  return syscall(SYS_preadv2, fd, &(struct iovec){to, most}, 1, (long)from, from < 0 ? -1L : 0L, 8);", "  static _Thread_local unsigned turn;\n  if ((turn = turn * 5 + 3) & 8) return errno = EAGAIN, -1;\n  return syscall(SYS_preadv2, fd, &(struct iovec){to, WAVE_LEAST(most, 777)}, 1, (long)from, from < 0 ? -1L : 0L, 8);"),
]
# What a program is built with that may not ask again and again whether anything has happened. It looks about 14 times in
# all, and one that does not wait 40,000 times: how much of the processor either gets changes nothing about that.
LOOKS = {"quiet": ("a program looks again and again", "  int got = ratev_driver_poll(", "  static int looks;\n  if (++looks > 200) wave_trap(0, \"it looks again and again\");\n  int got = ratev_driver_poll(")}
CHECKS = {**SANITIZERS, COLD: SANITIZERS["address,undefined"]}

# ---- peers: what each connection does, and what the server then says of it


# No program that is started here needs as long as that.
LONGEST = 600


def dial(port):
    """Connects, however long macOS takes no connections. It gives up by itself after eight seconds, and the server has
    not heard of anybody then."""
    end = time.monotonic() + PATIENCE
    while True:
        try:
            s = socket.create_connection(("127.0.0.1", port), PATIENCE)
            break
        except TimeoutError:
            if time.monotonic() > end:
                raise
    s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    return s


def without_report(said):
    """A trap ends a program before a sanitizer can change its exit code, so what was written has to be read."""
    report = re.search(".*(Sanitizer|runtime error: )", said)
    assert not report, said[report.start():][:4000]


@contextlib.contextmanager
def crowd(port, count, body):
    """So many ask for `/` again and again until the server ends their connection. What goes wrong between its threads goes
    wrong while all of them have work, and hardly ever on one that rests."""
    def asks():
        with dial(port) as c:
            started.release()
            while not failed.is_set():
                got = b""
                try:
                    c.sendall(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n")
                    while not got.endswith(b"\r\n\r\n" + body):
                        got += (more := c.recv(4096))
                        if not more:
                            break
                except (ConnectionResetError, BrokenPipeError):
                    more = b""
                if not more:
                    return got
        return b""
    started, failed = threading.Semaphore(0), threading.Event()
    with ThreadPoolExecutor(count) as pool:
        all_of = [pool.submit(asks) for _ in range(count)]
        for _ in all_of:
            assert started.acquire(timeout=PATIENCE), "somebody does not get in"
        try:
            yield
        except BaseException:
            failed.set()
            raise
    assert (cut := {one.result() for one in all_of}) == {b""}, f"replies that were begun and not ended: {cut}"


def expect(s, data):
    got = bytearray()
    while len(got) < len(data):
        more = s.recv(1 << 20)
        assert more, f"the connection ended after {len(got)} of {len(data)} bytes"
        got += more
    assert got == data, "other bytes came back"


def ended(s):
    try:
        assert s.recv(1) == b"", "more came than was sent"
    except ConnectionResetError:
        pass


def talks(s):
    for size in (1, 5, 4096, 16384, 16385, 100_000):
        data = os.urandom(size)
        s.sendall(data)
        expect(s, data)


def half_closes(s):
    """Finishes sending before it reads, and still gets everything."""
    data = os.urandom(200_000)
    s.sendall(data)
    s.shutdown(socket.SHUT_WR)
    expect(s, data)
    ended(s)


def reads_late(s):
    """Lets the server's writes fill up what the system holds, so that they go out in parts."""
    data = os.urandom(6_000_000)
    sender = threading.Thread(target=s.sendall, args=(data,))
    sender.start()
    time.sleep(0.2)
    expect(s, data)
    sender.join()


def drips(s):
    for byte in b"slowly":
        s.sendall(bytes([byte]))
        time.sleep(0.01)
    expect(s, b"slowly")


def resets(s):
    s.sendall(b"gone")
    expect(s, b"gone")
    s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))


def leaves(s):
    pass


def is_silent(s):
    ended(s)


def never_reads(s):
    """Sends until nothing more fits, and waits for the server to give up."""
    s.settimeout(0.1)
    try:
        while True:
            s.send(bytes(1 << 16))
    except socket.timeout:
        pass
    except (ConnectionResetError, BrokenPipeError):
        return
    s.settimeout(PATIENCE)
    try:
        while s.recv(1 << 20):
            pass
    except ConnectionResetError:
        pass


# What happens, the time each connection has in milliseconds, how many there are and at once, the most files the server may
# have open, and what it says of each in the end. `exhausted` may be said besides, where files are limited.
PEERS = [
    ("talks", talks, 20_000, 8, 4, None, "ended"),
    ("many", talks, 20_000, 200, 200, None, "ended"),
    ("half_closes", half_closes, 20_000, 4, 4, None, "ended"),
    ("reads_late", reads_late, 20_000, 2, 2, None, "ended"),
    ("drips", drips, 20_000, 4, 4, None, "ended"),
    ("resets", resets, 20_000, 8, 4, None, "disconnected"),
    ("leaves", leaves, 20_000, 40, 8, None, "ended"),
    ("is_silent", is_silent, 100, 20, 20, None, "timed_out"),
    ("never_reads", never_reads, 700, 3, 3, None, "timed_out"),
    ("too_many", drips, 20_000, 40, 40, 24, "ended"),
    ("is_stopped", drips, 20_000, 8, 8, None, "ended"),
]

# How often a server is stopped and goes on, as by Ctrl-Z and `fg`, while its peers are there.
PAUSES = {"is_stopped": 40}

# Programs that need no peer, and whether only the compiled one can run, because it calls C or works on two threads. What they print stands in
# tests/net.
ALONE = {"ways": False, "waits": True, "parts": True, "pipe": False, "halves": False, "limits": False, "children": False, "quiet": False, "crowd": False, "ready": False, "away": True, "contained": True}
# What must not stay open, besides the first three files: sockets, pipes to children, and files.
LEFT = ("IPv4", "IPv6", "PIPE", "FIFO", "REG")
# What somebody has typed before they begin.
TYPED = {"contained": (b"x" * 21000 + b"\n") * 2 + b"the rest\n"}
# Whoever starts such a program may leave a file open and have a PATH that means any folder.
CARELESS = ["sh", "-c", "PATH=:.:$PATH; exec \"$@\" 9</dev/null", "sh"]
# They may ignore how children end as well. Only programs that start some change that, and the search for leaks on Linux has
# a child of its own whose end it wants to know.
STARTS = {"children", "quiet", "crowd"}
IGNORES = ["sh", "-c", "trap '' CHLD; exec \"$@\"", "sh"]
# The most seconds of the processor that it may need. Its children say nothing for two seconds each, and whoever asks
# again and again whether one does needs those. Otherwise it is 0.05, and 0.7 on a machine with far too much to do. Where a
# program is not built here, this is all that can be seen. `LOOKS` sees more.
MOST_WORK = {"quiet": 1.5, "away": 20, "contained": 20}
# The most threads that it may have in the end, when all that it began are still there: with state machines, and with a thread
# for each task. 64 threads are enough for any number of calls, and waits.wave has more than 64 that hold theirs at once.
# Each of its at most 135 tasks may have one as well. Those of io_uring are the system's.
MOST_THREADS = {"waits": (68, 210)}
# These trap in isolates, and say in the last line how often. Each trap is told once.
TRAPS = {"away", "contained"}
# The ways in which tests/net/raise.wave stops while it has children.
STOPS = ["trap", "calls"]
# How tests/net/asked.wave is asked to end: its argument, the signals that whoever starts it has it ignore, those that come
# once it has said the line in front of them, and the code and the output in the end.
# None takes half a second.
HEARS = 10
TERM, INT, HUP = signal.SIGTERM, signal.SIGINT, signal.SIGHUP
ASKED = [
    ("ends", [], [("waits", [TERM])], 0, "waits stop"),
    ("ends", [], [("waits", [INT])], 0, "waits key"),
    # A `hung_up` that comes between two waits is kept, and several are one.
    ("ends", [], [("waits", [HUP]), ("hung_up", [HUP, HUP]), ("waits", []), ("hung_up", []), ("waits", [TERM])], 0, "waits hung_up waits hung_up waits stop"),
    # The second one ends it at once, whatever it still does.
    ("hangs", [], [("waits", [TERM]), ("stop", [TERM])], -TERM, "waits stop"),
    ("hangs", [], [("waits", [TERM]), ("stop", [INT])], -INT, "waits stop"),
    # Nobody asks, or not any more.
    ("never", [], [("begins", [TERM])], -TERM, "begins"),
    ("never", [], [("begins", [HUP])], -HUP, "begins"),
    ("leaves", [], [("left", [HUP, TERM])], -TERM, "left"),
    # What `nohup` has a program ignore stays ignored.
    ("ends", [HUP], [("waits", [HUP, TERM])], 0, "waits stop"),
]
# And tests/net/shares.wave. After each signal the driver is asked anew, by the thread that waits alone.
AGAIN = 30
SHARES = [("shares", [], [("waits", [HUP]), *[("hung_up", [HUP])] * AGAIN, ("hung_up", [TERM])], 0, " ".join(["waits", *["hung_up"] * (AGAIN + 1), "stop"]))]
# Programs of tests/tasks that have the network of a test, or none.
IN_MEMORY = ["loopback", "halves", "limits", "isolates_ask"]
# Programs whose tests have children that are made up, and what stands in front of what the seeds may change.
TESTED = {"processes": None, "cut": "the sides are ", "serve_asking": None}


def in_proc(there):
    """What a process of Linux has open, named as `lsof` does."""
    # Those of the network are not listed once they are reset, and just these may have been forgotten.
    inside = {f"socket:[{line.split()[6]}]" for line in open(f"{there}/net/unix").readlines()[1:]}
    found = []
    for fd in sorted(os.listdir(f"{there}/fd"), key=int):
        try:
            mode, name = os.stat(f"{there}/fd/{fd}").st_mode, os.readlink(f"{there}/fd/{fd}")
        except FileNotFoundError:  # it was closed meanwhile
            continue
        kinds = ((stat.S_ISFIFO, "FIFO"), (stat.S_ISREG, "REG"), (stat.S_ISSOCK, "unix" if name in inside else "IPv4"))
        found.append((fd, next((kind for holds, kind in kinds if holds(mode)), "other")))
    return found


class Server:
    def __init__(self, command, args, files=None, cwd=None):
        def limit():
            alarm.after(LONGEST)()
            if files:
                resource.setrlimit(resource.RLIMIT_NOFILE, (files, files))
        self.errors = tempfile.TemporaryFile()
        self.p = subprocess.Popen([*command, *map(str, args)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.errors, preexec_fn=limit, cwd=cwd, start_new_session=True, env={**os.environ, "TSAN_OPTIONS": "halt_on_error=1", "MallocScribble": "1"})
        self.lines, self.more = [], threading.Condition()
        self.exhausted = threading.Event()
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        for line in self.p.stdout:
            with self.more:
                self.lines.append(line.decode().rstrip("\n"))
                self.more.notify()
            if line == b"exhausted\n":
                self.exhausted.set()
        with self.more:
            self.lines.append(None)
            self.more.notify()

    def line(self, said=()):
        with self.more:
            if not self.more.wait_for(lambda: self.lines, PATIENCE):
                raise AssertionError(f"it says nothing after {list(said)}")
            return self.lines.pop(0)

    def until(self, last):
        said = []
        while (line := self.line(said)) != last:
            if line is None:
                raise AssertionError(f"it ended after {said}: {self.why()}")
            said.append(line)
        return said

    def why(self):
        self.p.wait(PATIENCE)
        self.errors.seek(0)
        return f"code {self.p.returncode}, {self.errors.read().decode(errors='replace')[:1500]}"

    def open_files(self):
        """What it has open, by number and kind, without the libraries that the system maps. Linux says it in /proc, and need not have `lsof`."""
        if sys.platform == "linux":
            return in_proc(f"/proc/{self.p.pid}")
        out = subprocess.run(["lsof", "-a", "-p", str(self.p.pid), "-d", "0-9999", "-Fft"], capture_output=True, text=True).stdout
        return re.findall(r"^f(\d+)\nt(\w+)", out, re.M)

    def threads(self):
        if sys.platform == "linux":
            there = f"/proc/{self.p.pid}/task"
            return sum(not open(f"{there}/{t}/comm").read().startswith("iou-") for t in os.listdir(there))
        return len(subprocess.run(["ps", "-M", "-p", str(self.p.pid)], capture_output=True, text=True).stdout.splitlines()) - 1

    def end(self, traps=False):
        self.p.stdin.close()
        why = self.why()
        if traps:
            self.errors.seek(0)
            *told, count = self.errors.read().decode(errors="replace").splitlines() or [""]
            assert self.p.returncode == 0 and count == f"{len(told)} traps" and all(": trap: " in t for t in told), f"{len(told)} lines, then {count!r}: {why}"
            return
        assert self.p.returncode == 0 and why == "code 0, ", why

    def stop(self):
        # Also what it has started, which may wait for it.
        try:
            os.killpg(self.p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        self.p.wait()
        self.errors.close()


def meet(command, row):
    name, peer, time_each, count, at_once, files, says = row
    server = Server(command, [time_each, count], files)
    problems, gate, threads = [], threading.Semaphore(at_once), []

    def one(port):
        try:
            for again in reversed(range(50 if files else 1)):
                try:
                    with dial(port) as s:
                        # Nobody leaves before the files have run out, however slowly the others come.
                        assert not files or server.exhausted.wait(PATIENCE), "it never ran out of files"
                        return peer(s)
                except (ConnectionError, AssertionError):
                    # macOS turns away whoever it has no file for. One may ask again.
                    if not again:
                        raise
                    time.sleep(0.03)
        except Exception as e:
            problems.append(f"{type(e).__name__}: {e}")
        finally:
            gate.release()

    try:
        first = server.line()
        assert first and first.isdigit(), f"no port but {first}: {server.why()}"
        before = server.open_files()
        for _ in range(count):
            gate.acquire()
            threads.append(threading.Thread(target=one, args=(int(first),)))
            threads[-1].start()
            # Gently: many at once disturb the network of the whole computer.
            time.sleep(0.002)
        for _ in range(PAUSES.get(name, 0)):
            for what in (signal.SIGSTOP, signal.SIGCONT):
                server.p.send_signal(what)
                # Not long enough for each peer to say something, which would end the wait before the signal does.
                time.sleep(0.001)
        for t in threads:
            t.join(2 * PATIENCE)
        # First, since a server that nobody reached waits for ever.
        assert not problems, Counter(problems)
        said = Counter(server.until("over"))
        if files:
            said.pop("exhausted")
        # Whether one that leaves or resets is seen by a read or by a write is up to the system.
        assert said == Counter({says: count}), dict(said)
        # The listener is closed by now. Whatever else is still open was forgotten.
        after = server.open_files()
        assert len(after) == len(before) - 1, f"open before: {before}, after: {after}"
        server.end()
    finally:
        server.stop()


def alone(command, name, each_task=False):
    with open(os.path.join(ROOT, "tests", "net", name + ".txt")) as f:
        wanted = f.read().splitlines()
    folder = tempfile.mkdtemp(dir=os.environ.get("TMPDIR"))
    with open(os.path.join(folder, "here"), "w", opener=lambda *a: os.open(*a, 0o755)) as f:
        f.write("#!/bin/sh\necho here\n")
    server = Server([*(IGNORES if name in STARTS else []), *CARELESS, *command], [], cwd=folder)
    server.p.stdin.write(TYPED.get(name, b""))
    server.p.stdin.flush()
    try:
        said = server.until("over")
        left = [kind for fd, kind in server.open_files() if int(fd) > 2 and kind in LEFT]
        children = [line for line in subprocess.run(["ps", "-axo", "ppid=,stat=,args="], capture_output=True, text=True).stdout.splitlines() if line.split()[0] == str(server.p.pid)]
        assert not children, f"{children} are its children in the end"
        # What a child has needed counts once it has ended, so this leaves out `lsof` and not the program.
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert not left, f"{left} are open in the end"
        assert name not in MOST_THREADS or (there := server.threads()) <= MOST_THREADS[name][each_task], f"it has {there} threads"
        assert said == wanted, "\n" + "\n".join(f"  {a!r}, not {b!r}" for a, b in zip([*said, None], [*wanted, None]) if a != b)
        server.end(name in TRAPS)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        work = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
        assert work < MOST_WORK.get(name, PATIENCE), f"it needs {work:.1f} seconds of the processor"
    finally:
        server.stop()
        shutil.rmtree(folder)


def leased(command):
    """A file server that has a lease on a file gives it back a little after it is asked. Until then `open` waits."""
    import fcntl
    folder, asked = tempfile.mkdtemp(dir=os.environ.get("TMPDIR")), []
    # An `Event` would deadlock: its lock may be held by the very thread that the signal stops.
    before = signal.signal(signal.SIGIO, lambda *_: asked.append(True))
    try:
        with open(os.path.join(folder, "leased"), "w+") as f:
            f.write("x" * 1000)
            f.flush()
            for how in ["by path", "below"]:
                asked.clear()
                fcntl.fcntl(f, fcntl.F_SETLEASE, fcntl.F_WRLCK)
                with subprocess.Popen([*command, how], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=folder, preexec_fn=alarm.after(LONGEST)) as p:
                    end = time.monotonic() + PATIENCE
                    while not asked and time.monotonic() < end:
                        time.sleep(0.01)
                    there = bool(asked)
                    time.sleep(0.1)
                    fcntl.fcntl(f, fcntl.F_SETLEASE, fcntl.F_UNLCK)
                    said = p.communicate(timeout=PATIENCE)[0]
                assert there and (p.returncode, said) == (0, "ok(1000)\n"), f"{how}: code {p.returncode}, {said[:1500]}"
    finally:
        signal.signal(signal.SIGIO, before)
        shutil.rmtree(folder)


def leaves_nobody(command):
    """A trap ends all children first."""
    for how in STOPS:
        out = subprocess.run([*command, how], input="", capture_output=True, text=True, timeout=PATIENCE, preexec_fn=alarm.after(LONGEST))
        children = [int(line) for line in out.stdout.splitlines()]
        without_report(out.stderr)
        assert out.returncode == 101 and len(children) == 2, f"{how}: code {out.returncode}, {out.stdout}{out.stderr[:1500]}"
        left = [c for c in children if subprocess.run(["ps", "-p", str(c)], capture_output=True).returncode == 0]
        for c in left:
            os.kill(c, signal.SIGKILL)
        assert not left, f"{how}: {len(left)} children go on"
    # Which children there are only their command says, so the time that they sleep is one that nobody else has.
    for _ in range(5):
        time_each = f"30.{random.randrange(10**9):09}"
        out = subprocess.run([*command, "starts", time_each], input="", capture_output=True, text=True, timeout=PATIENCE, preexec_fn=alarm.after(LONGEST))
        there = subprocess.run(["ps", "-axo", "pid=,args="], capture_output=True, text=True).stdout.splitlines()
        left = [int(line.split()[0]) for line in there if line.endswith(f"sleep {time_each}")]
        for c in left:
            os.kill(c, signal.SIGKILL)
        without_report(out.stderr)
        assert out.returncode == 101 and "div" in out.stderr and not left, f"starts: code {out.returncode}, {len(left)} children go on, {out.stderr[:1500]}"


def asked(command, rows=ASKED):
    for how, ignored, steps, code, said in rows:
        ready = lambda: [alarm.after(LONGEST)(), *(signal.signal(s, signal.SIG_IGN if s in ignored else signal.SIG_DFL) for s in (TERM, INT, HUP))]
        with subprocess.Popen([*command, how], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=ready) as p:
            timer = threading.Timer(HEARS, p.kill)
            timer.start()
            lines = []
            for line, signals in steps:
                lines.append(p.stdout.readline().strip())
                assert lines[-1] == line, f"{how}: {lines}, {p.communicate()[1][:1500]}"
                for one in signals:
                    p.send_signal(one)
                    # Two that come at once have no order.
                    time.sleep(0.05)
            out, err = p.communicate()
            timer.cancel()
        without_report(err)
        got = " ".join([*lines, *out.split()])
        assert (p.returncode, got) == (code, said), f"{how}, {[(l, [s.name for s in all]) for l, all in steps]}: code {p.returncode}, {got}, {err[:1500]}"


def asking(command):
    """`http.serve_asking`: what stays outside is one for all cores, and a mistake in an answer costs its client a 500."""
    def sent(port, path, body=""):
        s = socket.create_connection(("127.0.0.1", port), timeout=PATIENCE)
        s.sendall(f"POST {path} HTTP/1.1\r\nHost: a\r\nConnection: close\r\nContent-Length: {len(body)}\r\n\r\n{body}".encode())
        return s

    def heard(s):
        with s:
            got = b""
            while part := s.recv(1 << 16):
                got += part
        head, _, body = got.decode(errors="replace").partition("\r\n\r\n")
        return f"{head.split(' ')[1]} {body}" if head else ""

    ask = lambda port, path, body="": heard(sent(port, path, body))
    broke = "500 500 Internal Server Error\n"
    for cores in (1, 4):
        server = Server(command, [cores])
        try:
            port = int(server.line())
            clients, problems = [], []
            def twice():
                try:
                    said = ask(port, "/twice").split()
                    assert said[:2] == ["200", "a"] and int(said[2]) < int(said[3]), said
                except Exception as e:
                    problems.append(f"{type(e).__name__}: {e}")
            clients = [threading.Thread(target=twice) for _ in range(40)]
            for t in clients:
                t.start()
            for t in clients:
                t.join()
            assert not problems, f"{cores} cores: {problems[:3]}"
            got = [ask(port, p, b) for p, b in [("/add", ""), ("/trap", ""), ("/add", ""), ("/large", ""), ("/asks_large", ""), ("/echo", "hi"), ("/sleep", "")]]
            assert got == ["200 a 81", broke, "200 a 182", broke, broke, "200 a hi", "200 a slept"], f"{cores} cores: {got}"
            # One that leaves in the middle of a question costs nobody else anything.
            sent(port, "/sleep").close()
            assert ask(port, "/add") == "200 a 183", f"{cores} cores: after one that left"
            # A question without an end, and the server is asked to end.
            hung = sent(port, "/hang")
            server.until("hangs")
            server.p.send_signal(signal.SIGTERM)
            assert server.until("ended") == ["left the question"], f"{cores} cores"
            assert heard(hung) == "", f"{cores} cores: a reply to a question without an end"
            server.p.wait(PATIENCE)
            why = server.why()
            # Those of `/trap`, `/large` and `/asks_large`, each told once.
            assert server.p.returncode == 0 and why.count(": trap: ") == 3, why
            without_report(why)
            server.stop()
            # A mistake in what stays outside is one of the server, also while a mutex is held.
            server = Server(command, [cores])
            port = int(server.line())
            hung = sent(port, "/hang")
            server.until("hangs")
            assert ask(port, "/boom") == "", f"{cores} cores: a reply from a server that is gone"
            why = server.why()
            assert server.p.returncode == 101 and why.count(": trap: ") == 1, why
            without_report(why)
            hung.close()
        finally:
            server.stop()


def store(command):
    """experiments/ports/rest/sqlite: one task owns the database, and what was answered with 201 is in it, whatever happens.
    Windows leaves it out, as all of this file: `resource`, `taskset` and `SIGKILL` are not there."""
    def sent(port, method, path, body=""):
        s = socket.create_connection(("127.0.0.1", port), timeout=PATIENCE)
        s.sendall(f"{method} {path} HTTP/1.1\r\nHost: a\r\nConnection: close\r\nContent-Length: {len(body)}\r\n\r\n{body}".encode())
        return s

    def heard(s):
        """The status and the body, or nothing where the server is gone."""
        got = b""
        with s, contextlib.suppress(ConnectionError):
            while part := s.recv(1 << 16):
                got += part
        head, _, body = got.decode(errors="replace").partition("\r\n\r\n")
        return (int(head.split(" ")[1]), body) if head else (0, "")

    ask = lambda *request: heard(sent(*request))
    post = lambda port, title, user: ask(port, "POST", "/articles", json.dumps({"title": title, "user_id": user, "slug": f"s-{title}"}))

    def started(command):
        server = Server(command, [database, "127.0.0.1:0"])
        return server, int(server.line().removeprefix("listening on port "))

    def writing(port, round):
        """Eight clients that write until the server is gone, what they sent, and what was answered with 201."""
        tried, kept, more = {}, set(), threading.Condition()
        def client(user):
            for n in range(10_000):
                title = f"{round}-{user}-{n}"
                tried[title] = user
                try:
                    status, _ = post(port, title, user)
                except OSError:
                    return
                if status != 201:
                    return
                with more:
                    kept.add(title)
                    more.notify()
        clients = [threading.Thread(target=client, args=(user,)) for user in range(8)]
        for t in clients:
            t.start()
        def after(n):
            # However slow the writes are, only one that never comes ends the wait.
            with more:
                while (seen := len(kept)) < n:
                    assert more.wait_for(lambda: len(kept) > seen, PATIENCE), f"nothing is written after {seen}"
        return clients, tried, kept, after

    def right(tried, kept):
        with contextlib.closing(sqlite3.connect(database, timeout=PATIENCE)) as db:
            assert db.execute("pragma integrity_check").fetchall() == [("ok",)]
            rows = db.execute("select title, user_id, slug from articles").fetchall()
        written = [r for r in rows if r[0] in tried]
        assert all(r[1] == tried[r[0]] and r[2] == f"s-{r[0]}" for r in written), "an article is there in part"
        assert len(written) == len({r[0] for r in written}), "an article is there twice"
        assert not kept - {r[0] for r in written}, f"answered with 201 and gone: {sorted(kept - {r[0] for r in written})[:5]}"

    everything, answered = {}, set()
    with tempfile.TemporaryDirectory() as folder:
        database = os.path.join(folder, "articles.db")
        server = None
        try:
            # Killed in the middle of writing, and then asked to end in the middle of writing.
            for round, how in enumerate((signal.SIGKILL, signal.SIGTERM)):
                server, port = started(command)
                clients, tried, kept, after = writing(port, round)
                after(60)
                server.p.send_signal(how)
                for t in clients:
                    t.join()
                server.p.wait(PATIENCE)
                everything |= tried
                answered |= kept
                right(everything, answered)
                if how == signal.SIGTERM:
                    assert server.p.returncode == 0, server.why()
                    assert not os.path.exists(database + "-wal"), "the connection was not closed"
                    without_report(server.why())
                server.stop()

            # One core, so that a call of the database that held its thread would hold everybody.
            one = ["taskset", "-c", str(min(os.sched_getaffinity(0)))] if sys.platform == "linux" else []
            server, port = started([*one, *command])
            status, listed = ask(port, "GET", "/articles")
            assert status == 200 and answered <= {a["title"] for a in json.loads(listed)}
            with contextlib.closing(sqlite3.connect(database, timeout=PATIENCE, isolation_level=None)) as other:
                # Another program holds the file, so a write waits, and who needs no database is answered meanwhile: a write
                # that held the thread would never let these be. That the write has reached the file by then is likely and
                # not sure, so such a mistake may escape a run; a right program passes however it goes.
                other.execute("begin immediate")
                first = sent(port, "POST", "/articles", json.dumps({"title": "held"}))
                for _ in range(20):
                    assert ask(port, "GET", "/panic")[0] == 500
                # More than the queue holds, if they all arrive before the file is free. Some leave: their sessions ask all
                # the same, and the reply has nowhere to go. A session cancelled while it waits for its answer is not
                # exercised, since a client that leaves cancels none.
                waiting = [sent(port, "POST", "/articles", json.dumps({"title": f"queued-{n}"})) for n in range(40)]
                for n in range(8):
                    sent(port, "POST", "/articles", json.dumps({"title": f"left-{n}"})).close()
                other.execute("rollback")
                got = [heard(s)[0] for s in [first, *waiting]]
                assert got == [201] * 41, got
                # A database that fails is an answer.
                other.execute("create trigger refuse before insert on articles when new.title = 'refuse me' begin select raise(abort, 'refused'); end")
                assert post(port, "refuse me", 1)[0] == 500
                assert post(port, "after", 1)[0] == 201
            status, one_article = ask(port, "PUT", "/articles/hi", "{}")
            assert status == 404, (status, one_article)
            assert [ask(port, m, "/articles/1", b)[0] for m, b in [("PUT", '{"title":"Changed"}'), ("GET", ""), ("DELETE", ""), ("GET", "")]] == [200, 200, 200, 404]
            server.p.send_signal(signal.SIGTERM)
            server.p.wait(PATIENCE)
            # All that it said, with the traps of `/panic` in front of what the database did.
            server.errors.seek(0)
            why = server.errors.read().decode(errors="replace")
            assert server.p.returncode == 0 and "store: failed(" in why, why[-1500:]
            without_report(why)
        finally:
            if server:
                server.stop()


def tested(command, name):
    for seed in map(str, range(4 * SEEDS)):
        # Each test is a child of its own, and has threads.
        env, mark = {**os.environ, "WAVE_SEED": seed, "TSAN_OPTIONS": "die_after_fork=0"}, TESTED[name]
        wanted, got = (subprocess.run(c, env=env, input="", capture_output=True, text=True, timeout=PATIENCE, preexec_fn=alarm.after(LONGEST)) for c in ([WAVE, "check", "--seed", seed, program(name)], command))
        without_report(got.stderr)
        same = [(out.returncode == 0, (out.stdout + out.stderr).partition(mark or "\0")[2].partition("\n")[0].partition(" (in ")[0]) for out in (wanted, got)]
        assert same[0] == same[1] and (mark or same[1][0]), f"seed {seed}: {same}, {got.stderr[:1500]}"
        assert not mark or same[1][0] == (seed == "0"), f"seed {seed} changes nothing"


def at_random(command):
    for seed in range(SEEDS):
        # It goes on until every outcome has come up, however long a busy machine takes for that.
        out = subprocess.run(command, env={**os.environ, "SEED": str(seed)}, input="", capture_output=True, text=True, timeout=LONGEST, preexec_fn=alarm.after(LONGEST))
        assert (out.returncode, out.stdout, out.stderr) == (0, "over\n", ""), f"seed {seed}: code {out.returncode}, {out.stdout}{out.stderr[:1500]}"


def told(errors):
    """What it said of traps, without where: the interpreter alone knows the calls."""
    return [line.partition(": trap: ")[2] or line for line in errors.splitlines() if not line.startswith("    in `")]


def in_memory(command, name):
    for seed in map(str, range(2 * SEEDS)):
        wanted, got = (subprocess.run(c, env={**os.environ, "WAVE_SEED": seed}, input="", capture_output=True, text=True, timeout=PATIENCE, preexec_fn=alarm.after(LONGEST)) for c in ([WAVE, "run", "--seed", seed, program(name)], command))
        assert (got.returncode, got.stdout, told(got.stderr)) == (0, wanted.stdout, told(wanted.stderr)), f"seed {seed}: code {got.returncode}, " + next((f"{b!r}, not {a!r}" for a, b in zip([*wanted.stdout.splitlines(), None], [*got.stdout.splitlines(), None]) if a != b), "") + got.stderr[:1500]


def rows(run, built, only=None, each_task=False):
    """What went wrong, by row. `run` gives the command for a program."""
    wrong = {}
    every = [*((r[0], lambda r=r: meet(run("serve"), r)) for r in PEERS), *((n, lambda n=n: alone(run(n), n, each_task)) for n in ALONE if built or not ALONE[n]), *([("leased", lambda: leased(run("leased")))] if sys.platform == "linux" else [])]
    for name, one in [*every, *([("random", lambda: at_random(run("random"))), *((f"{n} in memory", lambda n=n: in_memory(run(n), n)) for n in IN_MEMORY), *((n, lambda n=n: tested(run(n), n)) for n in TESTED)] if built else []), ("raise", lambda: leaves_nobody(run("raise"))), ("asked", lambda: asked(run("asked"))), ("shares", lambda: asked(run("shares"), SHARES)), ("asking", lambda: asking(run("asking"))), *([("store", lambda: store(run("store")))] if built and HAS_SQLITE else [])]:
        if not only or name in only:
            try:
                one()
            except (AssertionError, subprocess.TimeoutExpired, OSError) as e:
                wrong[name] = str(e)
    return wrong


# ---- building

# What `compiled` builds as it ships, besides the server.
NAMED = ("waits", "parts", "pipe", "ways", "children", "quiet", "raise", "asked", "shares", "crowd", "leased", "ready", "away", "contained", "asking")


def has_sqlite():
    probe = "#include <sqlite3.h>\nint main(void) { return !sqlite3_libversion_number(); }"
    with tempfile.TemporaryDirectory() as folder:
        return subprocess.run(["clang", "-x", "c", "-", "-lsqlite3", "-o", os.path.join(folder, "probe")], input=probe, capture_output=True, text=True, timeout=60).returncode == 0


HAS_SQLITE = has_sqlite()
# What a program is linked with besides.
LINKED = {"store": ["-lsqlite3"]}


@functools.cache
def patient_store():
    """A copy of the SQLite port that waits longer for a locked file than any program here may run. The one in the tree
    gives up after 10 s, and `store` holds the file for as long as its requests take, however long that is."""
    folder, port = tempfile.TemporaryDirectory(prefix="wave_store_"), os.path.join(ROOT, "experiments", "ports", "rest", "sqlite")
    for part in ("rest.wave", "wave.toml"):
        shutil.copy(os.path.join(port, part), folder.name)
    source = pathlib.Path(folder.name, "rest.wave")
    short, text = "const BUSY_MS: i64 = 10000", source.read_text()
    assert text.count(short) == 1, "the port waits for a locked file in another way"
    source.write_text(text.replace(short, f"const BUSY_MS: i64 = {2000 * LONGEST}"))
    return folder


def program(name):
    if name == "store":
        return os.path.join(patient_store().name, "rest.wave")
    return os.path.join(ROOT, "tests", "tasks" if name in (*IN_MEMORY, "serve_asking") else "run" if name == "processes" else "net", name + ".wave")


def clang(args, text=None, cwd=None):
    out = subprocess.run(["clang", *args], input=text, cwd=cwd, capture_output=True, text=True, timeout=300)
    assert out.returncode == 0, out.stderr[:2000]


def compiled(folder, how, lowering, mistake=None, names=("serve", *NAMED, "random", *IN_MEMORY, *TESTED, *(["store"] if HAS_SQLITE else []))):
    """Builds both parts, perhaps with one place of the runtime changed."""
    folder = tempfile.mkdtemp(dir=folder)
    parts = ["common.c", "socket.c", "posix.c", "version.c", *(["epoll.c", "uring.c"] if sys.platform == "linux" else ["kqueue.c"])]
    clang([*FLAGS, CHECKS[how], *(os.path.join(DRIVER, p) for p in parts), "-c"], cwd=folder)
    driver = [os.path.join(folder, p[:-1] + "o") for p in parts]
    changes = [*(COLD_FILES if how == COLD else []), *([mistake[:3]] if mistake else [])]
    stand_in = os.path.join(folder, "stand_in.o")
    clang([*FLAGS, CHECKS[how], "-I", DRIVER, os.path.join(ROOT, "tests", "net", "driver.c"), "-c", "-o", stand_in])
    for name in names:
        c = os.path.join(folder, name + ".c")
        subprocess.run([WAVE, "build", program(name), *lowering, *(["--tests"] if name in TESTED else []), "-o", c], check=True, timeout=60)
        text = open(c).read()
        for what, old, new in [*changes, *([LOOKS[name]] if name in LOOKS else [])]:
            assert text.count(old) == 1, f"{what}: {text.count(old)} places are like that"
            text = text.replace(old, new)
        clang([*FLAGS, CHECKS[how], "-x", "c", "-", "-x", "none", *([stand_in] if name == "random" else driver), *LINKED.get(name, []), "-lm", "-o", os.path.join(folder, name)], text)
    return lambda name: [os.path.join(folder, name)]


# What is wrong, what is there, what stands there instead, the checks it is built with and the rows that are run.
MISTAKES = [
    ("a wait ends without the driver's answer", "if (n->op.user) return wave_enqueue(&w->who->x->io.asked, w);", "if (n->op.user) return w->who->x->io.out--, wave_over(w, CALLED_OFF);", "address,undefined", ["ways", "random"]),
    ("what happened after a cancel is lost", "n->w.state == CALLED_BACK && result == -RATEV_ECANCELED;", "n->w.state == CALLED_BACK;", "address,undefined", ["random"]),
    ("a cancelled connect leaves its socket", "if (n->w.kind == IN_CONNECT && n->fd >= 0) ratev_close(n->fd);", "", "address,undefined", ["random"]),
    ("the socket of a refused address stays open", "if (n->fd >= 0) ratev_close(n->fd);\n    n->fd = result", "n->fd = result", "address,undefined", ["random"]),
    ("a part that was sent counts for all", "if (n->left.len) return wave_net_ask(n, RATEV_SEND);", "", "address,undefined", ["reads_late", "random"]),
    ("the rest is sent from the start", "n->left.data += result, n->left.len -= result;", "n->left.len -= result;", "address,undefined", ["reads_late", "random"]),
    ("one that left again fails the listener", "if (result == -RATEV_EAGAIN || result == -RATEV_ECONNABORTED)", "if (0)", "address,undefined", ["random"]),
    ("a cancelled operation goes on", "if (n->w.state == CALLED_BACK) return wave_net_over(n, -RATEV_ECANCELED);\n  n->op.opcode", "n->op.opcode", "address,undefined", ["random"]),
    ("what was read before a cancel is not freed", "    string_drop(&n->read);\n    n->fd = -1", "    n->fd = -1", "address,undefined", ["ways", "random"]),
    ("a lookup is freed while a thread has it", "l->of = NULL, n->lookup = NULL;", "l->of = NULL;", "address,undefined", ["random"]),
    ("a call into C is not waited for", "if (!wave_call_end((wave_call *)w)) return;", "wave_call_end((wave_call *)w);", "address,undefined", ["waits"]),
    ("a call that is over tells nobody", "    ratev_driver_notify(home->driver);\n", "", "address,undefined", ["waits"]),
    ("more than 64 calls run at once", "enum { HELPERS = 64 };", "enum { HELPERS = 200 };", "address,undefined", ["waits"]),
    ("who never waits keeps the sockets waiting", "static void wave_look(wave_tasks *x) { wave_look_for(x, 0); }", "static void wave_look(wave_tasks *x) { wave_fire_due(x); }", "address,undefined", ["ready"]),
    ("who never waits keeps everybody waiting", "  if (++x->turns < TURNS) return DONE;", "  if (++x->turns) return DONE;", "address,undefined", ["ready"]),
    ("timers wait for sockets", "patience = due <= now ? 0 :", "patience = 1 ? -1 :", "address,undefined", ["is_silent"]),
    ("a socket in flight is no reason to wait", "if (!x->timers.len && !x->io.out) wave_deadlock(x);", "if (!x->timers.len) wave_deadlock(x);", "address,undefined", ["ways"]),
    ("whether a call has begun is read without the lock", "static bool wave_call_end(wave_call *c) {\n  pthread_mutex_lock(&wave_helpers_lock);\n  bool begun = c->begun;", "static bool wave_call_end(wave_call *c) {\n  bool begun = c->begun;\n  pthread_mutex_lock(&wave_helpers_lock);", "thread", ["random"]),
    ("helper threads count memory without care", "static _Atomic int64_t wave_live;", "static int64_t wave_live;", "thread", ["waits"]),
    ("work keeps the thread of its task", "  atomic_store(&wave_mine_watched->off, until);\n", "", "address,undefined", ["away"]),
    ("a first try is heard", "wave_tries_first = true;", "", "address,undefined", ["away"]),
    ("work goes on that nobody waits for", "  if (runs) atomic_store(&a->there->off, wave_moment());\n", "", "address,undefined", ["away"]),
    ("whoever is called off takes the next with it", "  w->there = NULL;\n  atomic_store_explicit(&wave_mine_watched->off, INT64_MAX, memory_order_relaxed);\n", "  w->there = NULL;\n", "address,undefined", ["away"]),
    ("work waits for a place for ever", "  wave_timer_set(t->x, &w->call.w.timer, PLACE, wave_later(t->x, within));\n", "", "address,undefined", ["away"]),
    ("the wait for a place outlives the work", "  if (w->call.w.timer.place) wave_timer_unset(t->x, &w->call.w.timer);\n", "", "address,undefined", ["away"]),
    ("what an operation makes for all tasks lies in an isolate", "  wave_side_is(other);\n  *other = now;\n", "  (void)now;\n", "address,undefined", ["contained"]),
    ("a deadline outlives the isolate that it is in", "    if (t->scope->kind == NURSERY) wave_timer_unset(t->x, &((nursery *)t->scope)->timer);\n", "", "address,undefined", ["contained"]),
    ("the time of work goes on while it asks", "s->work.own.due = wave_due(wave_moment(), left);\n  int64_t due", "int64_t due", "address,undefined", ["asking"]),
    ("an answer is not counted", "  if (!t->stay || !text.cap) return text;\n", "  return text;\n", "address,undefined", ["contained"]),
    ("a helper ends the isolate around its work", "  if (s->here) return true;\n", "", "thread", ["contained"]),
    ("what a helper made is not the isolate's", "  if (!t->side) return w->run(w);\n", "  return w->run(w);\n", "address,undefined", ["contained"]),
    ("a file outlives the isolate that has it", "case A_FILE: { wave_source file = g->file; file_close(&file); return; }", "case A_FILE: return;", "address,undefined", ["contained"]),
    ("a file to write to outlives the isolate that has it", "case AN_APPENDED: append_close(g->appended); return;", "case AN_APPENDED: return;", "address,undefined", ["contained"]),
    ("a file that was read is not known any more", "  if (at) at->file = *is;\n", "", "address,undefined", ["contained"]),
    ("a child outlives the isolate that has it", "case A_CHILD: wave_child_end(t, g->child); return;", "case A_CHILD: return;", "address,undefined", ["contained"]),
    ("what is asked runs on the memory of the isolate", "  s->left = s->work.own.due - wave_moment(), s->waits = t->waits;\n  wave_side_swap(&s->work.before);\n", "  s->left = s->work.own.due - wave_moment(), s->waits = t->waits;\n", "address,undefined", ["isolates_ask in memory"]),
    ("what the caller opens for the work is the work's", "  t->stay = s->outer;\n  if (s->outer) wave_opened", "  if (s->outer) wave_opened", "address,undefined", ["contained"]),
    ("a trap outside forgets the work that asked", "  if (s->outer) wave_opened = &s->work.own; else t->side = NULL;", "  if (!s->outer) t->side = NULL;", "address,undefined", ["contained"]),
    ("the time of the work goes on while it asks", "  int64_t left = t->waits == s->waits ? s->left : s->within;", "  int64_t left = s->left - 25000000;", "address,undefined", ["isolates_ask in memory"]),
    ("an answer stays in the memory of the caller", "  wave_side_swap(&s->work.before);\n  wave_answer_ends(s);\n", "  wave_side_swap(&s->work.before);\n  s->answer = NULL;\n", "address,undefined", ["isolates_ask in memory"]),
    ("an answer that is too large stays there", "  wave_isolate_out(&s->work);\n  wave_answer_ends(s);\n", "  wave_isolate_out(&s->work);\n", "address,undefined", ["isolates_ask in memory"]),
    ("in memory: more fits than there is room for", "int64_t fits = n->left.len < ROOM - to->len ? n->left.len : ROOM - to->len;", "int64_t fits = n->left.len;", "address,undefined", ["loopback in memory"]),
    ("in memory: what goes round the end of the room is lost", "  memcpy(to->unread, n->left.data + first, (size_t)(count - first));\n", "", "address,undefined", ["loopback in memory"]),
    ("in memory: a write that is cut up starts again", "to->len += count, n->left.data += count, n->left.len -= count;", "to->len += count, n->left.len -= count;", "address,undefined", ["loopback in memory"]),
    ("in memory: a seed does not cut up what is read", "count = wave_some_of(x, s->len < wants ? s->len : wants)", "count = (s->len < wants ? s->len : wants)", "address,undefined", ["loopback in memory"]),
    ("in memory: whoever closes early is not noticed", "  } else if (s->len) wave_cut(&all[s->other]);", "  }", "address,undefined", ["loopback in memory"]),
    ("in memory: a closed listener forgets who waits", "wave_cut(&all[all[c].other]), ", "", "address,undefined", ["loopback in memory"]),
    ("in memory: a closed port stays taken", "    *at = s->next;\n", "", "address,undefined", ["loopback in memory"]),
    ("in memory: any number waits at a listener", "if (l->sockets.data[at].waiting == PENDING) return WAITS_ON;", "", "address,undefined", ["loopback in memory"]),
    ("in memory: a cancelled operation is still tried", "  wave_dequeue(w);\n  string_drop(&((wave_net *)w)->read);", "  string_drop(&((wave_net *)w)->read);", "address,undefined", ["loopback in memory"]),
    ("in memory: what a cancelled read_all had is not freed", "  string_drop(&((wave_net *)w)->read);\n", "", "address,undefined", ["loopback in memory"]),
    ("in memory: the network waits for the clock", "  if (wave_on_loop(x) && wave_try_all(x)) return wave_fire_due(x);\n", "", "address,undefined", ["loopback in memory"]),
    ("in memory: an end is told before the rest is read", "  if (!s->len) return all[s->other].state == CLOSED || all[s->other].state == ENDS ? ENDED : WAITS_ON;", "  if (all[s->other].state == CLOSED || all[s->other].state == ENDS) return ENDED;\n  if (!s->len) return WAITS_ON;", "address,undefined", ["loopback in memory"]),
    ("a limit is one byte too large", "return n->read.len > n->most ? n->error", "return n->read.len > n->most + 1 ? n->error", "address,undefined", ["limits in memory"]),
    ("a limit is one byte too small", "if (n->read.len > n->most) return wave_net_over", "if (n->read.len >= n->most) return wave_net_over", "address,undefined", ["limits"]),
    ("nobody asks for the byte past the limit", "n->most - n->read.len + 1 : READS", "n->most - n->read.len : READS", "address,undefined", ["limits", "limits in memory"]),
    ("a limit does not cut down what is asked for", "      n->op.len = (uint64_t)wave_net_wants(n);\n", "", "address,undefined", ["limits"]),
    ("a cut write leaves its half open", "      *n->half = n->left.len ? CUT_OFF : n->on;\n", "", "address,undefined", ["random", "halves"]),
    ("a finished half may send again", "if (result >= 0) *n->half = FINISHED;", "", "address,undefined", ["random"]),
    ("to finish ends the reading half too", "n->op.len = RATEV_SHUT_WRITE;", "n->op.len = RATEV_SHUT_WRITE | RATEV_SHUT_READ;", "address,undefined", ["random", "halves"]),
    ("to finish tells the system nothing", "      return wave_net_ask(n, RATEV_SHUTDOWN);", "      return *n->half = FINISHED, wave_net_over(n, 0);", "address,undefined", ["halves"]),
    ("to finish twice is a failure", "return n->w.kind == IN_FINISH && n->on == FINISHED ? 0 : WAVE_NET(NET_DISCONNECTED);", "return WAVE_NET(NET_DISCONNECTED);", "address,undefined", ["random", "halves"]),
    ("a cut write may be finished", "return n->w.kind == IN_FINISH && n->on == FINISHED ? 0", "return n->w.kind == IN_FINISH ? 0", "address,undefined", ["halves"]),
    ("in memory: a cut write leaves its half open", "  *n->half = n->left.len ? CUT_OFF : n->on;\n  return", "  return", "address,undefined", ["halves in memory"]),
    ("in memory: nobody hears that one has finished", "all[s->other].state == CLOSED || all[s->other].state == ENDS", "all[s->other].state == CLOSED", "address,undefined", ["halves in memory"]),
    ("in memory: one that was cut finishes as if nothing had been", "  if (s->state == CUT) return n->error = WAVE_NET(NET_DISCONNECTED), ENDED;\n  s->state = ENDS", "  s->state = ENDS", "address,undefined", ["halves in memory"]),
    # On Linux an epoll in another one says by itself when nothing is left, so there this only costs a call.
    *([("what woke a wait for a child is not asked of the inner kqueue", "static bool wave_child_look(wave_child *c) {\n", "static bool wave_child_look(wave_child *c) {\n  siginfo_t s = {0};\n  if (waitid(P_PID, (id_t)c->pid, &s, WEXITED | WNOHANG | WNOWAIT) || !s.si_pid) return false;\n", "address,undefined", ["quiet"]),
       ("a child gets what this program has open", "  flags |= POSIX_SPAWN_CLOEXEC_DEFAULT;\n", "", "address,undefined", ["children"])] if sys.platform == "darwin" else
      [("a signal ends the program that waits", "got < 0 && got != -RATEV_EINTR", "got < 0", "address,undefined", ["is_stopped"]),
       ("a child gets what this program has open", "  if (!code) code = posix_spawn_file_actions_addclosefrom_np(&files, 3);\n", "", "address,undefined", ["children"]),
       # macOS forgets how a child ended only where the program itself has asked for that, and not whoever started it.
       ("how children end stays ignored", " signal(SIGCHLD, SIG_DFL);", ";", "address,undefined", ["children"])]),
    ("an output that has ended is still watched", "  if (count <= 0) return wave_child_shut(c, &c->out[which]);", "  if (count <= 0 && !c->ended) return;\n  if (count <= 0) return wave_child_shut(c, &c->out[which]);", "address,undefined", ["quiet"]),
    ("an input that nobody wants is still watched", "  if (count < 0 && (errno == EAGAIN || errno == EINTR)) return;\n  if (count > 0 &&", "  if (count < 0) return;\n  if (count > 0 &&", "address,undefined", ["quiet"]),
    ("the input goes in from the start again", "input->data + c->fed", "input->data", "address,undefined", ["children"]),
    ("a grandchild with the pipe is waited for", "size_t most = c->ended && c->left[which] < READS ? (size_t)c->left[which] : READS;", "size_t most = READS;", "address,undefined", ["children"]),
    ("a child ignores a broken pipe as we do", "sigaddset(&ours, SIGPIPE), ", "", "address,undefined", ["children"]),
    ("PATH may mean the folder we are in", "    if (*at != '/') continue;\n", "", "address,undefined", ["children"]),
    ("the most of a command is one byte less", "c->got[0].len + c->got[1].len <= c->command.most", "c->got[0].len + c->got[1].len < c->command.most", "address,undefined", ["children"]),
    ("a task that is cancelled lets its child go on", "{ c->off = true; return wave_child_kill(c); }", "{ c->off = true; return; }", "address,undefined", ["children"]),
    ("to stop a child is to wait for it", "(c->off || kind == IN_STOP)", "c->off", "address,undefined", ["children"]),
    ("our ends of the pipes stay open", "  for (int i = 0; i < 2; i++) if (c->out[i] >= 0) close(c->out[i]);\n", "", "address,undefined", ["children"]),
    ("what a read has is lost when it is called off", "    if (f->from) f->from->next = f->text, f->from->at = 0;\n", "    string_drop(&f->text);\n", COLD, ["parts"]),
    ("a helper reads from the start of what was asked for", "  f->code = file_more(f->from, &f->text, f->size, WHERE_IT_WAS, MAY_WAIT);\n", "  string_drop(&f->text), f->text = string_empty;\n  f->code = file_more(f->from, &f->text, f->size, WHERE_IT_WAS, MAY_WAIT);\n", COLD, ["parts"]),
    *([
        ("a file that was opened at once stays open when it is called off", "    if (f->file.more) file_close(&f->file);\n", "    if (f->file.more) string_drop(&f->file.next);\n", COLD, ["parts"]),
        ("a file with a lease is refused", " || (errno == EAGAIN && !usleep(1000))", "", "address,undefined", ["leased"]),
    ] if sys.platform == "linux" else []),
    ("a pipe without a writer has ended", "  while (poll(&(struct pollfd){fd, POLLIN, 0}, 1, -1) < 0 && errno == EINTR);\n", "", "address,undefined", ["pipe"]),
    ("`open` itself waits for a writer", "O_RDONLY | O_CLOEXEC | O_NONBLOCK, pace)", "O_RDONLY | O_CLOEXEC, pace)", COLD, ["pipe"]),
    ("a second signal is taken as well", "    // The next one ends the program, also while what it asked for is on its way.\n    wave_wish_let_be(WISH_HUNG_UP);\n", "", "address,undefined", ["asked"]),
    ("a kept signal is forgotten", "  wave_wish_hear();\n", "  wave_wish_hear();\n  atomic_store(&wave_hung_up, false);\n", "address,undefined", ["asked"]),
    ("whoever leaves keeps the signals", "  if (x->wishers.first) return;\n  wave_wish_let_be(WISH_HUNG_UP);\n", "  if (x->wishers.first) return;\n", "address,undefined", ["asked"]),
    ("a signal that is ignored is heard", "before->sa_handler == SIG_IGN) continue;", "before->sa_handler == SIG_IGN) {}", "address,undefined", ["asked"]),
    ("every thread looks for a signal", "static void wave_wishes_settle(wave_tasks *x) {\n", "static void wave_wishes_settle(wave_tasks *x) {\n  if (wave_threads.all[0]) x = wave_threads.all[0];\n", "thread", ["shares"]),
    ("a signal wakes nobody", "  (void)!write(wave_ear.ends[1], \"\", 1);\n", "", "address,undefined", ["asked"]),
    ("a trap leaves the children", "static void wave_children_end(void) {\n", "static void wave_children_end(void) {\n  return;\n", "address,undefined", ["raise"]),
    ("a trap does not wait for what starts", "  while (wave_children.starting && !pthread_cond_timedwait(&wave_children.none_starts, &wave_children.lock, &until));\n", "", "address,undefined", ["raise"]),
    ("made up: a command need not have the same `most`", " && a->most == b->most", "", "address,undefined", ["processes"]),
    ("made up: variables have an order", "  if (count) qsort(all, (size_t)count, sizeof *all, wave_variable_order);\n", "", "address,undefined", ["processes"]),
    ("made up: what is not in a pipe is seen", "if (c->command.streams[i] == STREAM_PIPE) c->got", "c->got", "address,undefined", ["processes"]),
    ("made up: a cancelled wait leaves the child", "  if (n->w.kind != IN_PIECE) wave_child_free(n->child);\n", "", "address,undefined", ["processes"]),
    ("made up: a seed does not cut up what is read", "wave_some_of(x, c->got[which].len)", "c->got[which].len", "address,undefined", ["cut"]),
    ("in memory: one that has finished is never cut", "if (s->state == OPEN_END || s->state == ENDS) s->state", "if (s->state == OPEN_END) s->state", "address,undefined", ["halves in memory", "loopback in memory"]),
]


def as_shipped(folder):
    yield "wave run", lambda name: [WAVE, "run", program(name)], False
    for lowering, flags in LOWERINGS.items():
        own = tempfile.mkdtemp(dir=folder)
        for name in ["serve", *NAMED, *(["store"] if HAS_SQLITE else [])]:
            subprocess.run([WAVE, "build", program(name), *flags, "-o", os.path.join(own, name)], check=True, timeout=60)
        random = compiled(folder, "address,undefined", flags, names=["random", *IN_MEMORY, *TESTED])
        yield lowering, lambda name: random(name) if name in ("random", *IN_MEMORY, *TESTED) else [os.path.join(own, name)], True


def sanitized(folder):
    for lowering, flags in LOWERINGS.items():
        for how in SANITIZERS:
            yield f"{lowering}, {how}", compiled(folder, how, flags), True
    yield COLD, compiled(folder, COLD, []), True


# What runs every row in one go, and whether MISTAKES follow.
PARTS = {"shipped": (as_shipped, []), "sanitized": (sanitized, []), "mistakes": (lambda _: [], MISTAKES)}


def main():
    part = sys.argv[1] if sys.argv[1:] else "shipped"
    if part not in PARTS or sys.argv[2:]:
        sys.exit(f"usage: net.py [{' | '.join(PARTS)}]")
    ways, mistakes = PARTS[part]
    if not HAS_SQLITE:
        print("store: skipped, because there is no SQLite to compile with", flush=True)
    folder = tempfile.mkdtemp(prefix="wave_net_", dir=os.environ.get("TMPDIR"))
    failed = 0
    try:
        for how, run, built in ways(folder):
            wrong = rows(run, built, each_task=how.startswith("a thread for each task"))
            failed += len(wrong)
            print(f"{how}: {'every row is right' if not wrong else ''}", *(f"  {n}: {w}" for n, w in wrong.items()), sep="\n" if wrong else "", flush=True)
        for mistake in mistakes:
            wrong = rows(compiled(folder, mistake[3], [], mistake, {n if n in (*NAMED, "random", *IN_MEMORY, *TESTED) else "serve" for n in (n.removesuffix(" in memory") for n in mistake[4])}), True, mistake[4])
            failed += not wrong
            print(f"{mistake[0]}: " + (", ".join(f"{n} ({w.strip().splitlines()[0][:110]})" for n, w in wrong.items()) if wrong else "NOT NOTICED"), flush=True)
    finally:
        shutil.rmtree(folder)
    sys.exit(failed > 0)


if __name__ == "__main__":
    main()
