#!/usr/bin/env python3
"""Attacks examples/server.wave over real sockets on 127.0.0.1, compiled with the sanitizers or interpreted.
What it has to answer comes from `answers` below, which reads requests in a way of its own.

    python3 tests/http/attacks.py [WAY [SEED]]    half a minute, after `cargo build`. WAY is machines, threads, cores, races or run

One way at a time, since each opens about 1,300 connections, and after a few thousand quick ones macOS takes no new ones
for some seconds, whoever asks.
"""
import os, random, re, resource, shutil, socket, struct, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path += [os.path.join(ROOT, "tools"), os.path.join(ROOT, "tests")]
import alarm, cache, par
from net import LONGEST, crowd, dial

WAVE = os.path.join(ROOT, "target", "debug", "wave")
PROGRAM = os.path.join(ROOT, "examples", "server.wave")
LINE, HEAD, HEADERS, BODY = 8000, 32_000, 100, 100_000
AT_ONCE = 32
PATIENCE = 40
REASONS = {200: "OK", 400: "Bad Request", 404: "Not Found", 405: "Method Not Allowed", 408: "Request Timeout",
           413: "Content Too Large", 414: "URI Too Long", 431: "Request Header Fields Too Large", 501: "Not Implemented",
           505: "HTTP Version Not Supported"}
TOKEN = rb"[!#$%&'*+.^_`|~0-9A-Za-z-]+"
HOST = rb"[^\0-\x20\"#/<>?@\\^`{|},\x7f-\xff]*"
TEXT = "Content-Type: text/plain; charset=utf-8\r\n"
CONTINUE = b"HTTP/1.1 100 Continue\r\n\r\n"

GET = b"GET / HTTP/1.1\r\nHost: a\r\n\r\n"
POST = b"POST /echo HTTP/1.1\r\nHost: a\r\n"


class Refused(Exception):
    pass


def reply(code, body, extra=TEXT, stays=True, head=False):
    lines = f"HTTP/1.1 {code} {REASONS[code]}\r\n{extra}Content-Length: {len(body)}\r\n" + ("" if stays else "Connection: close\r\n") + "\r\n"
    return lines.encode() + (b"" if head else body)


def refusal(code):
    return reply(code, f"{code} {REASONS[code]}\n".encode(), stays=False)


def cut_line(data, too_long):
    line, end, rest = data.partition(b"\n")
    if len(line.removesuffix(b"\r")) > LINE:
        raise Refused(too_long)
    if not end or not line.endswith(b"\r"):
        raise Refused(400)
    return line[:-1], rest


def cut_fields(data, size, most):
    """The names and values up to an empty line, and how much there was."""
    fields = []
    while True:
        line, data = cut_line(data, 431)
        if not line:
            return fields, data, size
        size += len(line)
        if size > HEAD or len(fields) == most:
            raise Refused(431)
        field = re.fullmatch(rb"(%b):([\t\x20-\x7e\x80-\xff]*)" % TOKEN, line)
        if not field:
            raise Refused(400)
        fields.append((field[1].lower(), field[2].strip(b" \t")))


def cut_chunks(data, size):
    body, behind = b"", 0
    while True:
        line, data = cut_line(data, 400)
        chunk = re.fullmatch(rb"([0-9a-fA-F]{1,15})((?:;[\t\x20-\x7e\x80-\xff]*)?)", line)
        if not chunk or len(line) > 256:
            raise Refused(400)
        length = int(chunk[1], 16)
        if length > BODY - len(body):
            raise Refused(413)
        behind += len(chunk[2])
        if behind > LINE:
            raise Refused(400)
        if not length:
            return body, cut_fields(data, size, HEAD)[1]
        if len(data) < length + 2 or data[length:length + 2] != b"\r\n":
            raise Refused(400)
        body, data = body + data[:length], data[length + 2:]


def one(data):
    """The answer to the first request in `data`, whether the connection goes on, and what is left."""
    line, data = cut_line(data, 414)
    if not line:
        line, data = cut_line(data, 414)
    parts = re.fullmatch(rb"(%b) ([^ ]+) HTTP/(\d)\.(\d)" % TOKEN, line)
    if not parts:
        raise Refused(400)
    method, target, major, minor = parts.groups()
    if major != b"1":
        raise Refused(505)
    if not re.fullmatch(rb"[\x21-\x7e]+", target) or b"#" in target or b"\\" in target.partition(b"?")[0]:
        raise Refused(400)
    fields, data, size = cut_fields(data, 0, HEADERS)
    try:
        [value.decode() for _, value in fields]
    except UnicodeDecodeError:
        raise Refused(400) from None
    old, length, chunked, hosts, stays = minor == b"0", None, False, [], True
    for name, value in fields:
        if name == b"content-length":
            if length is not None or not re.fullmatch(rb"[0-9]+", value):
                raise Refused(400)
            length = int(value)
            if length >= 1 << 63:
                raise Refused(413)
        elif name == b"transfer-encoding":
            if chunked or value.lower() != b"chunked":
                raise Refused(501)
            chunked = True
        elif name == b"host":
            hosts.append(value)
        elif name == b"connection":
            stays = stays and b"close" not in [item.strip(b" \t").lower() for item in value.split(b",")]
    if chunked and (length is not None or old):
        raise Refused(400)
    if method == b"CONNECT":
        raise Refused(501)
    whole = re.fullmatch(rb"(?i:https?)://([^/?]*)(/[^?]*)?(\?.*)?", target)
    if not whole and not target.startswith(b"/") and (target, method) != (b"*", b"OPTIONS"):
        raise Refused(400)
    if len(hosts) > 1 or not old and not hosts or hosts and not re.fullmatch(HOST, hosts[0]):
        raise Refused(400)
    if whole and (not whole[1] or not re.fullmatch(HOST, whole[1]) or hosts and hosts[0].lower() != whole[1].lower()):
        raise Refused(400)
    path = whole[2] or b"/" if whole else target.partition(b"?")[0]
    if chunked:
        body, data = cut_chunks(data, size)
    else:
        length = length or 0
        if length > BODY:
            raise Refused(413)
        if len(data) < length:
            raise Refused(400)
        body, data = data[:length], data[length:]
    stays = stays and not old
    head = method == b"HEAD"
    if path not in (b"/", b"/echo"):
        return reply(404, b"there is nothing here\n", stays=stays, head=head), stays, data
    if (path == b"/") != (method in (b"GET", b"HEAD")) or path == b"/echo" and method != b"POST":
        allow = TEXT + f"Allow: {'GET' if path == b'/' else 'POST'}\r\n"
        return reply(405, b"not with this method\n", allow, stays, head), stays, data
    return (reply(200, b"Hello, World!", stays=stays, head=head) if path == b"/" else reply(200, body, "", stays)), stays, data


def answers(data):
    """Everything that a client gets who sends this and then nothing any more."""
    out, stays = b"", True
    while data not in (b"", b"\r\n") and stays:
        try:
            said, stays, data = one(data)
        except Refused as why:
            return out + refusal(why.args[0])
        out += said
    return out


# ---- What is sent

BAD = [
    POST + b"Content-Length: 1\r\nContent-Length: 2\r\n\r\na" + GET, POST + b"Content-Length: 1\r\ncontent-length: 1\r\n\r\na" + GET,
    POST + b"Content-Length: 1, 1\r\n\r\na" + GET, POST + b"Content-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" + GET,
    *[POST + b"Transfer-Encoding: chunked\r\n\r\n" + c + b"0\r\n\r\n" + GET for c in (b"", b"3;a=b\r\nabc\r\n", b"3 \r\nabc\r\n", b"186a1\r\n", b"1\r\na\r\n" * 9000, b"3\r\nabcd\r\n", b"1;" + b"a" * 250 + b"\r\nb\r\n")],
    POST + b"Transfer-Encoding: chunked\r\n\r\n0\r\nA: b\r\n\r\n" + GET, POST + b"Transfer-Encoding: chunked\r\n\r\n0\r\nA b\r\n\r\n" + GET, POST + b"Transfer-Encoding: identity\r\n\r\n" + GET,
    POST + b"Transfer-Encoding : chunked\r\n\r\n" + GET, POST + b"Transfer-Encoding\r\n\r\n", POST + b": 1\r\n\r\n",
    b"POST /echo HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", POST + b"Content-Length:\r\n\r\n",
    *[POST + b"Content-Length: " + n + b"\r\n\r\n" + b"a" * 20 for n in (b"-1", b"+1", b"0x1", b"1 1", b"1_0", b"\xd9\xa1", b"1e1", b"9" * 30, b"0" * 30 + b"7", b"100001", b"18446744073709551617")],
    POST + b"Content-Length: 100000\r\n\r\n" + b"x" * 100_000 + GET, GET.replace(b"\r\n", b"\n"), GET.replace(b"\r\n", b"\r"),
    GET.replace(b"Host", b" Host"), POST + b"A: b\r\n c\r\n\r\n", GET.replace(b": a", b": a\0"), GET.replace(b": a", b": \xff"),
    b"GET http://a/echo HTTP/1.1\r\nHost: b\r\n\r\n", b"GET http:// HTTP/1.1\r\nHost: b\r\n\r\n", b"GET * HTTP/1.1\r\nHost: b\r\n\r\n",
    b"OPTIONS * HTTP/1.1\r\nHost: b\r\n\r\n", b"CONNECT a:1 HTTP/1.1\r\nHost: b\r\n\r\n", b"get / HTTP/1.1\r\nHost: b\r\n\r\n",
    b"GET / http/1.1\r\nHost: b\r\n\r\n", b"GET / HTTP/1.10\r\nHost: b\r\n\r\n", b"GET / HTTP/0.9\r\n\r\n", b"GET /\r\n", b"GET /?{a|b}^\\ HTTP/1.1\r\nHost: b\r\n\r\n", b"GET /#a HTTP/1.1\r\nHost: b\r\n\r\n", b"GET /a\\b HTTP/1.1\r\nHost: b\r\n\r\n", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n",
    b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03", b"\r\n\r\n" + GET, b"\r\n" * 5, b"\r\n", b"\n", b"\r", b"\0", b"",
    *[b"GET /" + b"a" * n + b" HTTP/1.1\r\nHost: a\r\n\r\n" for n in (LINE - 14, LINE - 13, 20_000, 200_000)],
    *[POST + b"A: " + b"a" * n + b"\r\n\r\n" for n in (LINE - 3, LINE - 2, 200_000)],
    *[POST + b"A: a\r\n" * n + b"\r\n" for n in (HEADERS - 1, HEADERS, 5000)],
    POST + (b"A: " + b"a" * 7000 + b"\r\n") * 5 + b"\r\n", GET * 500,
]
GOOD = GET + POST + b"Content-Length: 7\r\n\r\na\r\n\r\nb\xff" + b"\r\nHEAD /no?x HTTP/1.1\r\nhost:a\r\nConnection: a , CLOSE\r\n\r\n"
PIECES = [b"\r\n", b"\r", b"\n", b" ", b"\t", b":", b"\0", b"\xff", b",", b"0", b"1", b"9", b"Content-Length: 3\r\n", b"Host: a\r\n", b"\r\n\r\n", b"HTTP/1.1",
          b"Transfer-Encoding: chunked\r\n", b"3\r\nabc\r\n", b"0\r\n\r\n", b"Connection: close\r\n", b"Expect: 100-continue\r\n", b"/", b"?", b"#", b"\\", b"|", b"GET ", GET, b"abc"]


def at_random(rng):
    data = b"".join(rng.choice([GET, GOOD[len(GET):-60], GOOD[-60:], POST + b"Content-Length: 3\r\n\r\nabc", POST + b"Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n", POST + b"Expect: 100-continue\r\nContent-Length: 3\r\n\r\nabc",
                                b"GET / HTTP/1.0\r\n\r\n", b"PUT /echo HTTP/1.1\r\nHost: a\r\n\r\n"]) for _ in range(rng.randint(1, 4)))
    data = bytearray(data)
    for _ in range(rng.choice([0, 1, 1, 1, 2, 3, 8])):
        at = rng.randrange(len(data) + 1)
        data[at:at + rng.choice([0, 0, 1, 2, 10])] = rng.choice(PIECES)
    return bytes(data)


# ---- How it is sent

class Server:
    def __init__(self, command, folder, cores):
        self.errors = open(os.path.join(folder, "errors"), "w+")
        self.process = subprocess.Popen([*command, "127.0.0.1:0", "Hello, World!", "--cores", str(cores)], stdout=subprocess.PIPE, stderr=self.errors, text=True, preexec_fn=alarm.after(LONGEST))
        self.port = int(self.process.stdout.readline().removeprefix("port "))
        self.gate, self.opened = threading.Lock(), 0

    def connect(self):
        with self.gate:  # a new connection each two milliseconds at most
            time.sleep(0.002)
            self.opened += 1
        return dial(self.port)

    def said(self):
        self.errors.seek(0)
        return self.errors.read()

    def stop(self):
        self.process.kill()
        self.process.wait()
        self.process.stdout.close()
        self.errors.close()


def read_on(c):
    out = b""
    while data := c.recv(65536):
        out += data
    return out


def exchange(server, parts, pause=0.0):
    """Sends the parts, and nothing after them, while another thread reads what comes back."""
    with server.connect() as c, ThreadPoolExecutor(1) as other:
        got = other.submit(read_on, c)
        try:
            for part in parts:
                c.sendall(part)
                time.sleep(pause)
            c.shutdown(socket.SHUT_WR)
        except OSError:
            pass  # the server had enough
        return got.result()


def right(server, data, parts, pause=0.0):
    wanted, got = answers(data), exchange(server, parts, pause).replace(CONTINUE, b"")
    assert got == wanted, f"sent {data[:300]!r}\n  wanted {wanted[:400]!r}\n  got    {got[:400]!r}"


def known(server, rng, pool):
    return [pool.submit(right, server, data, [data]) for data in [GOOD, *BAD]]


def split(server, rng, pool):
    return [pool.submit(right, server, GOOD, [GOOD[:at], GOOD[at:]], 0.003) for at in range(1, len(GOOD))] + [
        pool.submit(right, server, GOOD, [GOOD[i:i + 1] for i in range(len(GOOD))], 0.001)]


def randomly(server, rng, pool):
    for _ in range(600):
        data = at_random(rng)
        cuts = sorted(rng.randrange(len(data) + 1) for _ in range(rng.choice([0, 0, 1, 3])))
        parts = [data[a:b] for a, b in zip([0, *cuts], [*cuts, len(data)])]
        yield pool.submit(right, server, data, parts, 0.002 if cuts else 0)


def resets(server, rng, pool):
    def leave():
        c = server.connect()
        c.sendall(GOOD[:rng.randrange(len(GOOD) + 1)])
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        c.close()
    return [pool.submit(leave) for _ in range(150)]


def slow(server, rng, pool):
    def until_closed(data, each, wanted):
        """Sends one byte after the other and never says that it is done."""
        with server.connect() as c:
            start, c_out = time.monotonic(), b""
            c.settimeout(each)
            for i in range(PATIENCE):
                try:
                    if i < len(data):
                        c.sendall(data[i:i + 1])
                    got = c.recv(65536)
                    if not got:
                        break
                    c_out += got
                except TimeoutError:
                    pass
                except (ConnectionResetError, BrokenPipeError):
                    break  # it was closed while this byte was on its way
            took = time.monotonic() - start
            assert c_out == wanted and 9 < took, f"slow {data[:20]!r}: {c_out!r} after {took:.1f} s"

    def never_reads():
        with server.connect() as c:
            c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
            c.settimeout(PATIENCE)
            start = time.monotonic()
            try:
                while True:
                    c.sendall((POST + b"Content-Length: 100000\r\n\r\n" + b"x" * 100_000) * 10)
            except (ConnectionResetError, BrokenPipeError):
                pass
            assert 9 < time.monotonic() - start, "a client that never reads is sent away too early"
    late = refusal(408)
    return [pool.submit(until_closed, *case) for case in [(b"", 1, b""), (b"G", 1, late), (GET, 1, late), (POST, 1, late)] * 5] + [pool.submit(never_reads) for _ in range(5)]


def many(server, rng, pool):
    """As many as may be open at once, all of them waiting, and then each is answered."""
    count = 120 if server.interpreted else 250
    everyone = [server.connect() for _ in range(count)]
    try:
        for turn in range(3):
            for c in everyone:
                c.sendall(GET[:10 + turn])
            for c in everyone:
                c.sendall(GET[10 + turn:])
            for c in everyone:
                got = b""
                while len(got) < len(answers(GET)):
                    got += c.recv(4096) or b"it was closed" * 100
                assert got == answers(GET), got
    finally:
        for c in everyone:
            c.close()
    return []


def ends(server):
    """It is asked to end: who has begun is answered, nobody new gets in, and who says nothing is waited for only so long."""
    last = GET.replace(b"\r\n\r\n", b"\r\nConnection: close\r\n\r\n")
    with server.connect() as busy, server.connect() as idle, crowd(server.port, AT_ONCE, b"Hello, World!"):
        for c in (busy, idle):
            c.sendall(GET)
            assert c.recv(4096) == answers(GET)
        busy.sendall(last[:20])
        start = time.monotonic()
        server.process.terminate()
        while True:
            try:
                socket.create_connection(("127.0.0.1", server.port), PATIENCE).close()
            except ConnectionRefusedError:
                break
            except ConnectionResetError:
                pass  # it came just when the listener was closed
            assert time.monotonic() < start + PATIENCE, "it still takes connections"
            time.sleep(0.05)
        busy.sendall(last[20:])
        assert (got := read_on(busy)) == answers(last), got
        assert idle.recv(1) == b"" and 4 < time.monotonic() - start, "the silent one was not left its time"
    assert (code := server.process.wait(PATIENCE)) == 0 and not server.said(), f"code {code}, {server.said()[:1500]}"


# How the server is built, or nothing when it is interpreted.
WAYS = {"machines": ["--sanitize"], "threads": ["--sanitize", "--threads"], "cores": ["--sanitize"], "run": None}
# With this one it is the sanitizer for threads, and the others have that for memory.
RACES = "races"
CORES = {"cores": 4, RACES: 4}
ATTACKS = [known, split, randomly, resets, slow, many, known]


def main():
    way, seed = (sys.argv[1:] + ["machines", "0"][len(sys.argv) - 1:])[:2]
    os.nice(10)
    folder, wrong = tempfile.mkdtemp(prefix="wave_http_", dir=os.environ.get("TMPDIR")), []
    try:
        command = [WAVE, "run", PROGRAM]
        if way == RACES:
            command = [os.path.join(folder, "server")]
            par.watched(folder, PROGRAM, *command, "thread")
        elif WAYS[way] is not None:
            command = [os.path.join(folder, "server")]
            subprocess.run([WAVE, "build", PROGRAM, *WAYS[way], "-o", *command], check=True, timeout=120)
        server = Server(command, folder, CORES.get(way, 1))
        server.interpreted = way == "run"
        try:
            for attack in ATTACKS:
                with ThreadPoolExecutor(AT_ONCE) as pool:
                    for done in list(attack(server, random.Random(int(seed)), pool)):
                        if why := done.exception():
                            wrong.append(f"{attack.__name__}: {type(why).__name__} {why}")
            if server.process.poll() is not None or server.said():
                wrong.append(f"the server ended or complained: {server.process.poll()} {server.said()[:1500]}")
            size = subprocess.run(["ps", "-o", "rss=", "-p", str(server.process.pid)], capture_output=True, text=True).stdout.strip()
            try:
                ends(server)
            except (AssertionError, OSError, subprocess.TimeoutExpired) as why:
                wrong.append(f"ends: {type(why).__name__} {why}")
            print(f"{way}: {server.opened} connections, {len(wrong)} wrong, {int(size or 0) // 1024} MiB at the end", *wrong[:5], sep="\n  ")
        finally:
            server.stop()
    finally:
        shutil.rmtree(folder)
    sys.exit(len(wrong) > 0)


if __name__ == "__main__":
    main()
