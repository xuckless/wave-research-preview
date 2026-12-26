#!/usr/bin/env python3
"""The hidden questions about the programs that wait. Each runs a program anew and looks at what comes out, and when.

    python3 questions.py JOB PROGRAM…      all questions about one job, asked of a command
    python3 questions.py --check [JOB…]    every program in answers/ gets everything right

Times are judged by wide margins, since the machine may be busy. Everything stays on 127.0.0.1, and nothing waits for ever."""
import collections, http.client, os, re, resource, shutil, signal, socket, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATIENCE = 8.0
JOBS = collections.defaultdict(list)


def ask(job):
    return lambda f: JOBS[job].append(f) or f


def small():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


class Run:
    """A program that is killed at the end, whatever happens."""
    def __init__(self, program, *args, text=None):
        self.folder = tempfile.mkdtemp()
        if text is not None:
            path = Path(self.folder, "list.txt")
            path.write_text(text)
            args = [*args, str(path)]
        self.start = time.time()
        self.err = open(Path(self.folder, "err"), "w+")
        self.p = subprocess.Popen([*program, *args], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=self.err, start_new_session=True, preexec_fn=small)
        self.lines, self.ended, self.fresh = [], None, threading.Condition()
        threading.Thread(target=self.listen, daemon=True).start()

    def listen(self):
        for line in self.p.stdout:
            with self.fresh:
                self.lines.append((time.time() - self.start, line.decode(errors="replace").rstrip("\n")))
                self.fresh.notify_all()
        code = self.p.wait()
        with self.fresh:
            self.ended = (time.time() - self.start, code)
            self.fresh.notify_all()

    def line(self, n, patience=PATIENCE):
        with self.fresh:
            assert self.fresh.wait_for(lambda: len(self.lines) > n or self.ended, patience) and len(self.lines) > n, f"no line {n + 1} of output, only {[l for _, l in self.lines][-5:]}"
            return self.lines[n][1]

    def end(self, patience=PATIENCE):
        with self.fresh:
            assert self.fresh.wait_for(lambda: self.ended, patience), f"it did not end in {patience} s, and printed {[l for _, l in self.lines][-5:]}"
        return [l for _, l in self.lines], self.ended[1], self.ended[0]

    def said(self):
        return Path(self.folder, "err").read_text()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        try:
            os.killpg(self.p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            self.p.kill()
        self.p.wait()
        self.err.close()
        shutil.rmtree(self.folder, ignore_errors=True)


class Server(Run):
    def __enter__(self):
        first = self.line(0)
        assert re.fullmatch(r"port \d+", first), f"the first line is {first!r}"
        self.port = int(first[5:])
        return self

    def client(self, *lines):
        c = Client(self.port)
        c.say(*lines)
        return c


class Client:
    def __init__(self, port):
        self.s = socket.create_connection(("127.0.0.1", port), PATIENCE)
        self.s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.rest = b""

    def say(self, *lines):
        for l in lines:
            self.s.sendall(l.encode() + b"\n")

    def hear(self, patience=PATIENCE):
        """The next line, or None at the end."""
        until = time.time() + patience
        while b"\n" not in self.rest:
            self.s.settimeout(max(0.01, until - time.time()))
            try:
                got = self.s.recv(65536)
            except ConnectionError:
                got = b""
            except TimeoutError:
                raise AssertionError(f"nothing came in {patience} s, after {self.rest!r}")
            if not got:
                return self.rest.decode() or None
            self.rest += got
        line, self.rest = self.rest.split(b"\n", 1)
        return line.decode(errors="replace")

    def hears(self, *lines):
        for want in lines:
            got = self.hear()
            assert got == want, f"expected {want!r}, got {got!r}"

    def silent(self, seconds=0.3):
        try:
            got = self.hear(seconds)
        except AssertionError:
            return
        raise AssertionError(f"expected nothing, got {got!r}")

    def close(self, rudely=False):
        if rudely:
            self.s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0")
        self.s.close()


def same(got, want):
    assert got == want, f"expected {want!r}, got {got!r}"


def took(seconds, least, most):
    assert least <= seconds <= most, f"it took {seconds:.2f} s, and not {least} to {most}"


# ---- chat

@ask("chat")
def two_talk(program):
    with Server(program) as s:
        a = s.client("ann"); a.hears("welcome ann")
        b = s.client("bob"); b.hears("welcome bob"); a.hears("* bob joined")
        a.say("hi", "there"); b.hears("ann: hi", "ann: there")
        b.say("yo"); a.hears("bob: yo")
        a.silent(); b.silent()


@ask("chat")
def who_is_there(program):
    with Server(program) as s:
        cs = []
        for n in ("cy", "ann", "bob"):
            cs.append(s.client(n)); cs[-1].hears(f"welcome {n}")
        cs[0].hears("* ann joined", "* bob joined"); cs[1].hears("* bob joined")
        cs[0].say("/who"); cs[0].hears("members: ann bob cy")
        cs[1].silent(); cs[2].silent()


@ask("chat")
def leaving(program):
    with Server(program) as s:
        a = s.client("ann"); a.hears("welcome ann")
        for how in ("quit", "close", "rudely"):
            b = s.client("bob"); b.hears("welcome bob"); a.hears("* bob joined")
            if how == "quit":
                b.say("/quit"); same(b.hear(), None)
            b.close(how == "rudely")
            a.hears("* bob left")
        a.silent()
        a.say("/who"); a.hears("members: ann")


@ask("chat")
def a_name_is_taken(program):
    with Server(program) as s:
        a = s.client("ann"); a.hears("welcome ann")
        b = s.client("ann"); b.hears("name taken"); same(b.hear(), None)
        a.silent()
        c = s.client("cy"); c.hears("welcome cy"); a.hears("* cy joined")


@ask("chat")
def lines_in_pieces(program):
    with Server(program) as s:
        a = s.client("ann"); a.hears("welcome ann")
        b = Client(s.port)
        b.s.sendall(b"bo"); time.sleep(0.1); b.s.sendall(b"b\nfir"); time.sleep(0.1); b.s.sendall(b"st\nsecond\nthird\n")
        b.hears("welcome bob"); a.hears("* bob joined", "bob: first", "bob: second", "bob: third")


@ask("chat")
def many_in_one_order(program):
    with Server(program) as s:
        cs = [s.client(f"m{i}") for i in range(20)]
        for i, c in enumerate(cs):
            c.hears(f"welcome m{i}") if i == 0 else None
        def upto(c, what):
            out = []
            while (l := c.hear()) != what:
                assert l is not None, "the server closed the connection"
                out.append(l)
            return out
        watch = s.client("watch"); upto(watch, "welcome watch")
        other = s.client("other"); upto(watch, "* other joined"); upto(other, "welcome other")
        for r in range(5):
            for c in cs:
                c.say(f"line {r}")
        cs[0].say("last")
        def heard(c):
            out = []
            while len(out) < 101:
                l = c.hear()
                assert l is not None, "the server closed the connection"
                if not l.startswith("*"):
                    out.append(l)
            return out
        one, two = heard(watch), heard(other)
        same(sorted(one), sorted([f"m{i}: line {r}" for r in range(5) for i in range(20)] + ["m0: last"]))
        same(one, two)


@ask("chat")
def one_does_not_read(program):
    with Server(program) as s:
        a = s.client("ann"); a.hears("welcome ann")
        slow = s.client("slow"); slow.hears("welcome slow"); a.hears("* slow joined")
        b = s.client("bob"); b.hears("welcome bob"); a.hears("* bob joined")
        text = "x" * 2000
        gone = False
        for i in range(8000):
            a.say(f"{i} {text}")
            if b.hear() != f"ann: {i} {text}":
                gone = True
                break
        assert gone, "the one that did not read is still there after 16 MB"
        a.hears("* slow left")
        b.say("still here"); a.hears("bob: still here")


# ---- fetch

class Shop:
    """Answers names. `how` maps a name to what each try gets: bytes, a number of seconds to wait before those, or None to hang up."""
    def __init__(self, how):
        self.how, self.now, self.most, self.tries = how, 0, 0, collections.defaultdict(list)
        self.lock = threading.Lock()
        self.s = socket.create_server(("127.0.0.1", 0), backlog=64)
        self.addr = "127.0.0.1:%d" % self.s.getsockname()[1]
        threading.Thread(target=self.accept, daemon=True).start()

    def accept(self):
        while True:
            try:
                c = self.s.accept()[0]
            except OSError:
                return
            with self.lock:
                self.now += 1
                self.most = max(self.most, self.now)
            threading.Thread(target=self.serve, args=(c,), daemon=True).start()

    def serve(self, c):
        try:
            c.settimeout(PATIENCE)
            name = b""
            while not name.endswith(b"\n"):
                if not (x := c.recv(1)):
                    break
                name += x
            name = name.decode().strip()
            with self.lock:
                self.tries[name].append(time.time())
                wait, *pieces = self.how(name, len(self.tries[name]))
            # Whoever says that it sends no more may still read.
            c.settimeout(wait or 0.001)
            try:
                if wait and c.recv(1) == b"":
                    time.sleep(wait)
            except TimeoutError:
                pass
            for p in pieces:
                c.sendall(p)
                time.sleep(0.02)
        except OSError:
            pass
        finally:
            with self.lock:
                self.now -= 1
            c.close()


def fetching(program, how, names, most=4, deadline=6000, addr=None):
    shop = Shop(how)
    with Run(program, str(most), str(deadline), text="".join(f"{addr or shop.addr} {n}\n" for n in names)) as r:
        out, code, seconds = r.end()
    shop.s.close()
    return shop, out, code, seconds


@ask("fetch")
def all_well(program):
    _, out, code, _ = fetching(program, lambda n, _: (0, b"ok\n", b"x" * int(n[1:]) * 1000), [f"n{i}" for i in range(12)])
    same((out, code), ([f"n{i} ok {i * 1000}" for i in range(12)], 0))


@ask("fetch")
def never_too_many(program):
    shop, out, code, seconds = fetching(program, lambda n, _: (0.2, b"ok\nabc"), [f"n{i}" for i in range(20)], most=5)
    same((out, code), ([f"n{i} ok 3" for i in range(20)], 0))
    same(shop.most, 5)
    took(seconds, 0.75, 2.2)


@ask("fetch")
def tries_again(program):
    def how(n, t):
        if n == "later":
            return (0, b"ok\nhello") if t == 3 else (0, b"busy\n")
        return {"busy": (0, b"busy\n"), "no": (0, b"no\n"), "cut": (0, b"ok") if t == 1 else (0, b"ok\n12"), "quiet": (0,), "good": (0, b"ok\n1\n2\n3")}[n]
    shop, out, code, _ = fetching(program, how, ["later", "busy", "no", "cut", "quiet", "good"], most=6)
    same((out, code), (["later ok 5", "busy failed", "no no", "cut ok 2", "quiet failed", "good ok 5"], 1))
    same({n: len(t) for n, t in shop.tries.items()}, {"later": 3, "busy": 4, "no": 1, "cut": 2, "quiet": 4, "good": 1})
    at = shop.tries["busy"]
    for gap, want in zip([b - a for a, b in zip(at, at[1:])], (0.1, 0.2, 0.4)):
        took(gap, want * 0.95, want + 0.25)


@ask("fetch")
def slow_ones_are_given_up(program):
    shop, out, code, seconds = fetching(program, lambda n, t: (3, b"ok\n") if n == "slow" or t == 1 else (0, b"ok\nx"), ["slow", "once"])
    same((out, code), (["slow failed", "once ok 1"], 1))
    took(seconds, 2.6, 4.2)


@ask("fetch")
def nobody_is_there(program):
    free = socket.create_server(("127.0.0.1", 0)); addr = "127.0.0.1:%d" % free.getsockname()[1]; free.close()
    _, out, code, seconds = fetching(program, None, ["a", "b"], addr=addr)
    same((out, code), (["a failed", "b failed"], 1))
    took(seconds, 0.65, 2.0)


@ask("fetch")
def the_deadline(program):
    how = lambda n, t: (0, b"ok\nxy") if n.startswith("fast") else (0.4, b"ok\n") if n == "last" else (0, b"busy\n")
    _, out, code, seconds = fetching(program, how, ["fast1", "last", "never", "fast2", "after", "after2"], most=2, deadline=300)
    same((out[:3], len(out), code), (["fast1 ok 2", "last late", "never late"], 6, 1))
    took(seconds, 0.28, 1.0)


@ask("fetch")
def nothing_to_do(program):
    _, out, code, _ = fetching(program, None, [])
    same((out, code), ([], 0))


# ---- queue

def queued(program, workers, *jobs):
    with Run(program, str(workers), text="".join(j + "\n" for j in jobs)) as r:
        out, code, seconds = r.end()
        return out, code, seconds, [t for t, _ in r.lines]


@ask("queue")
def one_worker(program):
    out, code, seconds, _ = queued(program, 1, "a 100 ok", "b 10 flaky", "c 20 bad", "d 10 ok")
    same((out, code), (["a done 1", "d done 1", "b done 2", "c failed", "done 3, failed 1, left 0"], 0))


@ask("queue")
def several_at_once(program):
    out, _, seconds, at = queued(program, 4, *[f"j{i} 200 ok" for i in range(12)])
    same((sorted(out[:-1]), out[-1]), (sorted(f"j{i} done 1" for i in range(12)), "done 12, failed 0, left 0"))
    took(seconds, 0.55, 1.5)
    took(at[0], 0.15, 0.55)


@ask("queue")
def as_it_happens(program):
    out, *_ = queued(program, 3, "slow 500 ok", "mid 250 ok", "fast 50 ok")
    same(out, ["fast done 1", "mid done 1", "slow done 1", "done 3, failed 0, left 0"])


@ask("queue")
def a_late_retry(program):
    # The queue is empty while the only job is under way, and yet it is not over.
    out, _, seconds, _ = queued(program, 3, "only 150 bad")
    same(out, ["only failed", "done 0, failed 1, left 0"])
    took(seconds, 0.43, 1.2)


@ask("queue")
def stopped(program):
    out, _, seconds, _ = queued(program, 2, "a 50 ok", "b 500 ok", "c 500 flaky", "d 50 ok", "e 50 ok", "stop 200")
    same(out, ["a done 1", "b done 1", "done 2, failed 0, left 3"])
    took(seconds, 0.45, 1.2)


@ask("queue")
def stopped_too_late(program):
    out, _, seconds, _ = queued(program, 2, "a 50 ok", "b 100 flaky", "stop 5000")
    same(out, ["a done 1", "b done 2", "done 2, failed 0, left 0"])
    took(seconds, 0.15, 1.0)


@ask("queue")
def stopped_at_the_third_try(program):
    out, *_ = queued(program, 1, "a 150 bad", "stop 375")
    same(out, ["a failed", "done 0, failed 1, left 0"])


@ask("queue")
def no_jobs(program):
    same(queued(program, 3)[0], ["done 0, failed 0, left 0"])


@ask("queue")
def many_jobs(program):
    out, *_ = queued(program, 50, *[f"j{i} {i % 7} {('ok', 'flaky', 'bad')[i % 3]}" for i in range(600)])
    same((len(out), out[-1]), (601, "done 400, failed 200, left 0"))


# ---- web

def get(port, method, path, body=None):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=PATIENCE)
    try:
        c.request(method, path, body)
        r = c.getresponse()
        return r.status, r.read().decode()
    finally:
        c.close()


def raw(port, *pieces, wait=0.1, end=False):
    """Sends the pieces and gives all that comes back, with the time that it took."""
    c, start, out = Client(port), time.time(), b""
    for i, p in enumerate(pieces):
        time.sleep(wait if i else 0)
        c.s.sendall(p)
    if end:
        c.s.shutdown(socket.SHUT_WR)
    c.s.settimeout(PATIENCE)
    try:
        while got := c.s.recv(65536):
            out += got
    except ConnectionError:
        pass
    except TimeoutError:
        raise AssertionError(f"the connection was not closed, after {out!r}")
    return out.decode(), time.time() - start


def all_at_once(n, f):
    out = [None] * n
    def one(i):
        try:
            out[i] = f(i)
        except Exception as e:
            out[i] = e
    ts = [threading.Thread(target=one, args=(i,)) for i in range(n)]
    for t in ts: t.start()
    for t in ts: t.join()
    return out


@ask("web")
def greets(program):
    with Server(program) as s:
        same(get(s.port, "GET", "/hello/ann"), (200, "hello ann\n"))
        text, _ = raw(s.port, b"GET /hello/bob HTTP/1.1\r\nHost: a\r\n\r\n")
        head, _, body = text.partition("\r\n\r\n")
        assert head.startswith("HTTP/1.1 200"), head
        assert "\ncontent-length: 10" in head.lower() and "\nconnection: close" in head.lower(), head
        same(body, "hello bob\n")


@ask("web")
def counts(program):
    with Server(program) as s:
        same(get(s.port, "GET", "/count"), (200, "0\n"))
        same(get(s.port, "POST", "/count", "5"), (200, "5\n"))
        same(get(s.port, "POST", "/count", "-7"), (200, "-2\n"))
        same(get(s.port, "POST", "/count", "many")[0], 400)
        same(get(s.port, "GET", "/count"), (200, "-2\n"))


@ask("web")
def counts_at_once(program):
    with Server(program) as s:
        got = all_at_once(40, lambda i: get(s.port, "POST", "/count", "1"))
        same(sorted(got, key=str), sorted([(200, f"{i + 1}\n") for i in range(40)], key=str))


@ask("web")
def slow_ones_at_once(program):
    with Server(program) as s:
        start = time.time()
        times = {}
        def one(i):
            if i == 0:
                time.sleep(0.05)
                r = get(s.port, "GET", "/hello/x"); times["fast"] = time.time() - start
                return r
            return get(s.port, "GET", "/slow")
        same(all_at_once(20, one), [(200, "hello x\n")] + [(200, "done\n")] * 19)
        took(time.time() - start, 0.3, 1.2)
        took(times["fast"], 0, 0.28)


@ask("web")
def not_there(program):
    with Server(program) as s:
        same([get(s.port, m, p)[0] for m, p in [("GET", "/"), ("GET", "/nothing"), ("POST", "/hello/a"), ("DELETE", "/count"), ("POST", "/slow")]], [404, 404, 405, 405, 405])


@ask("web")
def in_pieces(program):
    with Server(program) as s:
        text, _ = raw(s.port, b"POST /cou", b"nt HTTP/1.1\r\nHost: a\r\nCONTENT-LENGTH: 2\r", b"\n\r\n4", b"2")
        assert text.startswith("HTTP/1.1 200") and text.endswith("\r\n\r\n42\n"), text


@ask("web")
def too_slow(program):
    with Server(program) as s:
        for begin in (b"GET /hello/a HTT", b"POST /count HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\n1"):
            text, seconds = raw(s.port, begin)
            assert text.startswith("HTTP/1.1 408"), text
            took(seconds, 0.9, 2.2)
        same(get(s.port, "GET", "/count"), (200, "0\n"))


@ask("web")
def nonsense(program):
    with Server(program) as s:
        text, _ = raw(s.port, b"hello\r\n\r\n")
        assert text.startswith("HTTP/1.1 400"), text
        for _ in range(20):
            c = Client(s.port); c.s.sendall(b"GET /slow HTTP/1.1\r\nHost: a\r\n\r\n"); c.close(True)
        Client(s.port).close()
        time.sleep(0.5)
        same(get(s.port, "GET", "/hello/z"), (200, "hello z\n"))


# ---- pipe

def piped(program, workers, *lines):
    with Run(program, str(workers), text="".join(l + "\n" for l in lines)) as r:
        out, code, seconds = r.end()
        return out, code, seconds, [t for t, _ in r.lines], r.said()


@ask("pipe")
def in_order(program):
    out, code, seconds, *_ = piped(program, 4, "300 one", "200 Two two", "100 three", "0 four")
    same((out, code), (["1 ONE", "2 TWO TWO", "3 THREE", "4 FOUR", "4 lines, 19 bytes"], 0))
    took(seconds, 0.28, 0.9)


@ask("pipe")
def as_soon_as_possible(program):
    out, _, _, at, _ = piped(program, 2, "0 a", "600 b", "0 c")
    same(out, ["1 A", "2 B", "3 C", "3 lines, 3 bytes"])
    took(at[0], 0, 0.45)


@ask("pipe")
def work_is_shared(program):
    out, _, seconds, *_ = piped(program, 10, *[f"100 w{i}" for i in range(50)])
    same(out[:-1], [f"{i + 1} W{i}" for i in range(50)])
    took(seconds, 0.45, 1.4)


@ask("pipe")
def a_long_one(program):
    out, code, *_ = piped(program, 3, *[f"{i % 2} text {i}" for i in range(2000)])
    same((len(out), code, out[1999]), (2001, 0, "2000 TEXT 1999"))


@ask("pipe")
def a_bad_line(program):
    out, code, seconds, _, said = piped(program, 3, "300 a", "0 b", "oops", "0 d", "5000 e", *["100 more"] * 100)
    same((out, code), (["1 A", "2 B"], 1))
    assert "line 3 is bad" in said, said
    took(seconds, 0.28, 1.2)


@ask("pipe")
def two_bad_lines(program):
    out, code, _, _, said = piped(program, 4, "200 a", "0 b", "x y", "z", "0 c")
    same((out, code, said.strip()), (["1 A", "2 B"], 1, "line 3 is bad"))


@ask("pipe")
def the_first_line_is_bad(program):
    out, code, _, _, said = piped(program, 2, "12", *["0 x"] * 200)
    same((out, code, said.strip()), ([], 1, "line 1 is bad"))


@ask("pipe")
def an_empty_file(program):
    out, code, *_ = piped(program, 2)
    same((out, code), (["0 lines, 0 bytes"], 0))


@ask("pipe")
def one_worker_and_odd_texts(program):
    out, *_ = piped(program, 1, "0  two spaces", "1 grün", "0 ")
    same(out, ["1  TWO SPACES", "2 GRüN", "3 ", "3 lines, 16 bytes"])


# ---- runner

def ran(program, most, *lines):
    with Run(program, str(most), text="".join(l + "\n" for l in lines)) as r:
        out, code, seconds = r.end()
        return out, code, seconds, [t for t, _ in r.lines]


@ask("runner")
def what_they_say(program):
    out, code, *_ = ran(program, 2, "a 2000 /bin/echo one two", "b 2000 printf x\\ny", "c 2000 true", "d 2000 false", "e 2000 echo -n")
    same((out, code), (["== a: exit 0", "one two", "== b: exit 0", "x", "y", "== c: exit 0", "== d: exit 1", "== e: exit 0", "4 of 5 ended well"], 1))


@ask("runner")
def several_programs(program):
    out, code, seconds, _ = ran(program, 4, *[f"s{i} 3000 sleep 0.3" for i in range(8)])
    same((out, code), ([f"== s{i}: exit 0" for i in range(8)] + ["8 of 8 ended well"], 0))
    took(seconds, 0.58, 1.8)


@ask("runner")
def too_long(program):
    out, code, seconds, _ = ran(program, 3, "long 300 sleep 5", "ok 2000 echo hi", "chatty 300 tail -f /etc/hosts")
    same((out, code), (["== long: too slow", "== ok: exit 0", "hi", "== chatty: too slow", "1 of 3 ended well"], 1))
    took(seconds, 0.28, 1.6)


@ask("runner")
def there_is_no_such_program(program):
    out, code, *_ = ran(program, 2, "x 1000 /no/such/program a", "y 1000 no_such_program_at_all", "z 1000 echo z")
    same((out, code), (["== x: cannot start", "== y: cannot start", "== z: exit 0", "z", "1 of 3 ended well"], 1))


@ask("runner")
def in_order_and_soon(program):
    out, _, _, at = ran(program, 3, "a 3000 echo a", "b 3000 sleep 0.7", "c 3000 echo c")
    same(out, ["== a: exit 0", "a", "== b: exit 0", "== c: exit 0", "c", "3 of 3 ended well"])
    took(at[0], 0, 0.55)
    took(at[2], 0.65, 1.6)


@ask("runner")
def a_lot_is_said(program):
    out, *_ = ran(program, 2, "a 5000 seq 1 200000", "b 5000 echo b")
    same((len(out), out[200000], out[200001:]), (200004, "200000", ["== b: exit 0", "b", "2 of 2 ended well"]))


@ask("runner")
def nothing_is_left_behind(program):
    with Run(program, "2", text="a 200 sleep 7.31\nb 200 sleep 7.31\n") as r:
        r.end()
        left = subprocess.run(["pgrep", "-f", "sleep 7.31"], capture_output=True, text=True).stdout.split()
    same(left, [])


# ---- proxy

class Behind:
    """The server behind the proxy. Hands out its connections."""
    def __init__(self):
        self.s = socket.create_server(("127.0.0.1", 0), backlog=64)
        self.s.settimeout(PATIENCE)
        self.addr = "127.0.0.1:%d" % self.s.getsockname()[1]

    def take(self):
        c = Client.__new__(Client)
        c.s, c.rest = self.s.accept()[0], b""
        return c


@ask("proxy")
def there_and_back(program):
    b = Behind()
    with Server(program, b.addr) as p:
        c = Client(p.port); s = b.take()
        c.say("hello"); s.hears("hello"); s.say("you", "too"); c.hears("you", "too"); c.say("bye"); s.hears("bye")
        c.s.shutdown(socket.SHUT_WR); same(s.hear(), None)
        s.say("last"); c.hears("last"); s.close(); same(c.hear(), None)
        same(p.line(1), "closed 10 13")


@ask("proxy")
def the_server_ends_first(program):
    b = Behind()
    with Server(program, b.addr) as p:
        c = Client(p.port); s = b.take()
        s.say("go"); s.s.shutdown(socket.SHUT_WR); c.hears("go"); same(c.hear(), None)
        time.sleep(0.2)
        c.say("still"); s.hears("still"); c.close(); same(s.hear(), None)
        same(p.line(1), "closed 6 3")


@ask("proxy")
def much_at_once(program):
    b, size = Behind(), 3_000_000
    with Server(program, b.addr) as p:
        def one(_):
            c = Client(p.port); s = b.take()
            got = {}
            def pump(a, z, k):
                data = b""
                w = threading.Thread(target=lambda: (a.s.sendall(k * size), a.s.shutdown(socket.SHUT_WR)))
                w.start()
                z.s.settimeout(PATIENCE)
                while x := z.s.recv(1 << 16):
                    data += x
                w.join(); got[k] = data == k * size
            ts = [threading.Thread(target=pump, args=a) for a in ((c, s, b"u"), (s, c, b"d"))]
            for t in ts: t.start()
            for t in ts: t.join()
            return got
        same([one(0) for _ in range(2)], [{b"u": True, b"d": True}] * 2)
        same([p.line(1), p.line(2)], [f"closed {size} {size}"] * 2)


@ask("proxy")
def nobody_says_anything(program):
    b = Behind()
    with Server(program, b.addr) as p:
        c = Client(p.port); s = b.take()
        start = time.time()
        for _ in range(4):
            time.sleep(0.4); s.say("tick"); c.hears("tick")
        same(c.hear(), None); same(s.hear(), None)
        took(time.time() - start, 2.2, 3.4)
        same(p.line(1), "idle 0 20")


@ask("proxy")
def unreachable(program):
    b = Behind(); b.s.close()
    with Server(program, b.addr) as p:
        for i in (1, 2):
            c = Client(p.port); same(c.hear(), None); same(p.line(i), "unreachable")


@ask("proxy")
def one_reads_nothing(program):
    b = Behind()
    with Server(program, b.addr) as p:
        lazy = Client(p.port); s = b.take()
        s.s.settimeout(0.3)
        try:
            for _ in range(400):
                s.s.sendall(b"x" * 65536)
        except TimeoutError:
            pass
        else:
            raise AssertionError("it took 26 MB for a client that does not read")
        start = time.time()
        c = Client(p.port); t = b.take()
        c.say("quick"); t.hears("quick")
        took(time.time() - start, 0, 0.5)
        lazy.close()


@ask("proxy")
def one_breaks(program):
    b = Behind()
    with Server(program, b.addr) as p:
        c = Client(p.port); s = b.take()
        c.say("a"); s.hears("a"); s.close(True)
        same(c.hear(), None)
        same(p.line(1), "broken")
        c = Client(p.port); s = b.take(); c.say("b"); s.hears("b")


# ---- store

@ask("store")
def set_and_get(program):
    with Server(program) as s:
        a, b = Client(s.port), Client(s.port)
        a.say("get x", "set x 5", "get x", "del x", "del x", "get x"); a.hears("none", "ok", "5", "ok", "none", "none")
        a.say("set x word"); a.hears("ok"); b.say("get x"); b.hears("word")
        b.say("nonsense", "set x", "get", ""); b.hears("error", "error", "error", "error")


@ask("store")
def adding(program):
    with Server(program) as s:
        a = Client(s.port)
        a.say("add n 5", "add n -7", "get n", "set w word", "add w 1", "add n x", "get n"); a.hears("5", "-2", "-2", "ok", "error", "error", "-2")
        def one(i):
            c = Client(s.port)
            c.say(*["add t 1"] * 25)
            return [int(c.hear()) for _ in range(25)]
        got = all_at_once(20, one)
        same(sorted(x for g in got for x in g), list(range(1, 501)))
        same([g == sorted(g) for g in got], [True] * 20)


@ask("store")
def for_a_time(program):
    with Server(program) as s:
        a = Client(s.port)
        a.say("set x 1 300", "get x", "set y 1 300", "set y 2", "set z 1", "set z 2 300"); a.hears("ok", "1", "ok", "ok", "ok", "ok")
        time.sleep(0.6)
        a.say("get x", "get y", "get z", "del x"); a.hears("none", "2", "none", "none")


@ask("store")
def waiting(program):
    with Server(program) as s:
        a, b, c = Client(s.port), Client(s.port), Client(s.port)
        c.say("set there 1", "wait there 500"); c.hears("ok", "1")
        start = time.time()
        a.say("wait k 3000"); b.say("wait k 3000"); time.sleep(0.2)
        c.say("set k v"); c.hears("ok"); a.hears("v"); b.hears("v")
        took(time.time() - start, 0.2, 0.9)
        start = time.time()
        a.say("wait none_such 300", "get k"); a.hears("none", "v")
        took(time.time() - start, 0.28, 1.0)


@ask("store")
def woken_by_add(program):
    with Server(program) as s:
        a, b = Client(s.port), Client(s.port)
        a.say("wait n 3000"); time.sleep(0.1); b.say("add n 4"); b.hears("4"); a.hears("4")


@ask("store")
def waiters_leave(program):
    with Server(program) as s:
        for i in range(20):
            c = Client(s.port); c.say(f"wait k {2000}"); c.close(i % 2 == 0)
        a = Client(s.port); time.sleep(0.2)
        a.say("set k 1", "get k"); a.hears("ok", "1")


@ask("store")
def requests_in_pieces(program):
    with Server(program) as s:
        a = Client(s.port)
        a.s.sendall(b"set lo"); time.sleep(0.1); a.s.sendall(b"ng 1\nget long\nget lo"); a.hears("ok", "1"); time.sleep(0.1); a.s.sendall(b"ng\n"); a.hears("1")
        n = 2000
        got = []
        t = threading.Thread(target=lambda: got.extend(a.hear() for _ in range(n)))
        t.start(); a.s.sendall(b"add c 1\n" * n); t.join()
        same(got, [str(i + 1) for i in range(n)])


# ----

def failures(job, program):
    """The questions about a job, and what is wrong with the program, by question."""
    wrong = {}
    for q in JOBS[job]:
        try:
            q(program)
        except (AssertionError, OSError, http.client.HTTPException, ValueError) as e:
            wrong[q.__name__] = f"{type(e).__name__}: {e}"[:400]
    return len(JOBS[job]), wrong


def check(jobs):
    wave = os.environ.get("WAVE", str(HERE.parents[2] / "target/release/wave"))
    with tempfile.TemporaryDirectory() as d:
        for path in sorted((HERE / "answers").iterdir()):
            if jobs and path.stem not in jobs or path.stem not in JOBS:
                continue
            build = [wave, "build", str(path), "-o", f"{d}/p"] if path.suffix == ".wave" else ["go", "build", "-o", f"{d}/p", str(path)]
            subprocess.run(build, check=True, env={**os.environ, "GO111MODULE": "off"})
            total, wrong = failures(path.stem, [f"{d}/p"])
            print(path.name, f"{total - len(wrong)} of {total}", wrong or "", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        check(sys.argv[2:])
    else:
        total, wrong = failures(sys.argv[1], sys.argv[2:])
        print(f"{total - len(wrong)} of {total}", *(f"\n  {k}: {v}" for k, v in wrong.items()))
