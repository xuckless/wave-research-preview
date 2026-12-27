#!/usr/bin/env python3
"""The traffic of a run, started by run.py: client.py FOLDER SEED.

It says on stdout, one JSON line each, every wrong answer and once a second what it has done. A line "end" on stdin stops the
checking, and the end of stdin stops the process. What it connects to is in FOLDER/servers.json.
"""
import asyncio, base64, collections, contextlib, hashlib, json, os, random, socket, ssl, struct, sys, threading, time

FOLDER, SEED = sys.argv[1], int(sys.argv[2])
# Nothing is judged by how long it took. This only keeps a lost answer from waiting for ever, and the clock stops in sleep.
PATIENCE = 600
MOST_OPEN = 64
# Good requests a second, by server: about 50 in all, with what the broken ones bring along.
RATES = {"chat": 7, "http": 15, "https": 10, "echo": 10}
# Seconds between two broken or unusual clients of one server.
BETWEEN = 3
SERVERS = json.load(open(os.path.join(FOLDER, "servers.json")))
TLS = ssl.create_default_context(cafile=os.path.join(FOLDER, "cert.pem"))

done, open_now, stale = collections.Counter(), collections.Counter(), collections.Counter()
wrong_count, tried = collections.Counter(), collections.Counter()
ending = False


class Wrong(Exception):
    pass


def say(**what):
    print(json.dumps(what), flush=True)


def wrong(server, what):
    if ending:
        return
    wrong_count[server] += 1
    # The first of each server in full, the others only counted: a server that is wrong all the time fills nothing.
    if wrong_count[server] <= 5:
        say(wrong=server, text=what[:4000])


def expect(what, found, right):
    if found != right:
        at = next((i for i, (a, b) in enumerate(zip(found, right)) if a != b), min(len(found), len(right))) if isinstance(found, (bytes, str)) else 0
        raise Wrong(f"{what}: from byte {at}: {found[:1500]!r} ({len(found) if hasattr(found, '__len__') else ''}), and not {right[:1500]!r}")


def soon(work):
    """For one answer, or for something that is short. Who stays for long has no such limit around all of it."""
    return asyncio.wait_for(work, PATIENCE)


async def guarded(server, what, work):
    try:
        await work
    except Wrong as e:
        wrong(server, f"{what}: {e}")
    except Exception as e:
        wrong(server, f"{what}: {type(e).__name__}: {e}")


# ---- Connections

places = asyncio.Semaphore(MOST_OPEN)


@contextlib.asynccontextmanager
async def connection(server, tls=None, small=False):
    """(reader, writer). `small` has little room for what comes, as a client that does not read."""
    at = SERVERS[server]
    use_tls = at["tls"] if tls is None else tls
    async with places:
        sock = socket.socket()
        sock.setblocking(False)
        if small:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        try:
            await soon(asyncio.get_running_loop().sock_connect(sock, ("127.0.0.1", at["port"])))
            r, w = await soon(asyncio.open_connection(sock=sock, ssl=TLS if use_tls else None,
                                                      server_hostname="localhost" if use_tls else None, limit=4096 if small else 1 << 16))
        except BaseException:
            sock.close()
            raise
        open_now[server] += 1
        try:
            yield r, w
        finally:
            open_now[server] -= 1
            w.close()
            with contextlib.suppress(Exception):
                await asyncio.wait_for(w.wait_closed(), 10)


async def to_end(r, most=4 << 20):
    """All that comes until the other side closes, however it closes."""
    got = b""
    with contextlib.suppress(ConnectionError, ssl.SSLError):
        while len(got) < most and (part := await r.read(65536)):
            got += part
    return got


def reset(w):
    """Hangs up without a goodbye, with a reset."""
    w.get_extra_info("socket").setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
    w.transport.abort()


# ---- HTTP

def reply(status, words, kind, body, close):
    head = f"HTTP/1.1 {status} {words}\r\nContent-Type: {kind}\r\nContent-Length: {len(body)}\r\n"
    return head.encode() + (b"Connection: close\r\n" if close else b"") + b"\r\n" + body


PLAIN, HTML, OCTETS = "text/plain; charset=utf-8", "text/html; charset=utf-8", "application/octet-stream"
STATUS = {200: "OK", 400: "Bad Request", 404: "Not Found", 408: "Request Timeout", 413: "Content Too Large", 414: "URI Too Long",
          431: "Request Header Fields Too Large", 500: "Internal Server Error", 501: "Not Implemented"}


def refused(status):
    return reply(status, STATUS[status], PLAIN, f"{status} {STATUS[status]}\n".encode(), True)


def read_file(*parts):
    with open(os.path.join(FOLDER, *parts), "rb") as f:
        return f.read()


FILES = {name: read_file("site", "files", name) for name in sorted(os.listdir(os.path.join(FOLDER, "site", "files")))}
# What the interpreter made of the same templates, see run.py. MARK stands where the one who asks has put something.
PAGES = {name: read_file("expected", name) for name in ("post", "visits", "search", "search_empty")}
ESCAPES = {"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&#34;", "'": "&#39;"}
LETTERS = "ab cdefgh&<>\"'=+%?/#;é中"


def site_target(rng):
    """(target, status, kind, body) of a request to the site."""
    def searched():
        q = "".join(rng.choice(LETTERS) for _ in range(rng.choice([0, 1, 8, 60])))
        coded = "".join(f"%{b:02X}" for b in q.encode())
        page = PAGES["search"].replace(b"MARK", "".join(ESCAPES.get(c, c) for c in q).encode()) if q else PAGES["search_empty"]
        return f"/search?q={coded}", 200, HTML, page

    name = rng.choice(list(FILES)[:-1] if rng.random() < 0.97 else list(FILES)[-1:])
    return rng.choice([
        lambda: ("/page/post", 200, HTML, PAGES["post"]),
        lambda: ("/page/visits", 200, HTML, PAGES["visits"]),
        searched,
        searched,
        lambda: (f"/files/{name}", 200, OCTETS, FILES[name]),
        lambda: (f"/files/{name}", 200, OCTETS, FILES[name]),
        lambda: ("/files/not-there", 404, PLAIN, b"no such file\n"),
        lambda: ("/files/%2e%2e/values.json", 400, PLAIN, b"no address\n"),
        lambda: ("/nothing", 404, PLAIN, b"there is nothing here\n"),
    ])()


def request(target, close):
    return f"GET {target} HTTP/1.1\r\nHost: localhost\r\n{'Connection: close' + chr(13) + chr(10) if close else ''}\r\n".encode()


def site_ask(server, rng, close):
    """(request, the whole answer it must get)"""
    if server == "chat":
        return request("/", close), reply(200, "OK", PLAIN, b"a chat: connect with a WebSocket\n", close)
    target, status, kind, body = site_target(rng)
    return request(target, close), reply(status, STATUS[status], kind, body, close)


async def good_http(server, rng):
    ask, right = site_ask(server, rng, True)
    async with connection(server) as (r, w):
        w.write(ask)
        expect(ask.split(b"\r\n")[0], await to_end(r), right)
    done[server] += 1


async def long_http(server, rng, pace):
    """One connection for many requests. One that was closed while it rested is no wrong answer."""
    while True:
        async with connection(server) as (r, w):
            for used in range(rng.randrange(20, 400)):
                await pace()
                ask, right = site_ask(server, rng, False)
                w.write(ask)
                try:
                    found = await soon(r.readexactly(len(right)))
                except asyncio.IncompleteReadError as e:
                    found = e.partial
                except ConnectionError:
                    found = b""
                if not found and used:
                    stale[server] += 1
                    break
                expect(ask.split(b"\r\n")[0], found, right)
                done[server] += 1


# A broken client costs only itself: each of these asks a good one while it is still there.

async def hang_in_request(server, rng):
    ask = request("/page/post", False)
    async with connection(server) as (r, w):
        w.write(ask[:rng.randrange(1, len(ask) - 1)])
        await w.drain()
        await good_http(server, rng)
        if rng.random() < 0.5:
            reset(w)


async def hang_in_answer(server, rng):
    target = f"/files/{max(FILES, key=lambda n: len(FILES[n]))}" if server != "chat" else "/"
    async with connection(server, small=True) as (r, w):
        w.write(request(target, False))
        await r.read(rng.randrange(1, 40))
        await good_http(server, rng)
        reset(w)


async def slow_request(server, rng):
    """All of it comes within the time for a head, a byte at a time."""
    ask, right = site_ask(server, rng, True)
    async with connection(server) as (r, w):
        start = time.monotonic()
        step = max(1, len(ask) // 40)
        for i in range(0, len(ask), step):
            w.write(ask[i:i + step])
            await asyncio.sleep(0.05)
        await good_http(server, rng)
        found = await to_end(r)
        # On a machine that stood still for that long, the server was right to give up.
        if time.monotonic() - start < 10:
            expect("a slow request", found, right)
    done[server] += 1


async def too_slow_request(server, rng):
    """Never ends its head: it is sent away."""
    async with connection(server) as (r, w):
        w.write(b"GET / HTTP/1.1\r\nHost: a")
        await good_http(server, rng)
        expect("a head that never ends", await to_end(r), refused(408))


async def slow_answer(server, rng):
    name = max(FILES, key=lambda n: len(FILES[n]))
    right = reply(200, "OK", OCTETS, FILES[name], True)
    async with connection(server, small=True) as (r, w):
        start = time.monotonic()
        w.write(request(f"/files/{name}", True))
        found = b""
        for _ in range(100):
            found += await r.read(4096)
            await asyncio.sleep(0.02)
        await good_http(server, rng)
        found += await to_end(r)
        if time.monotonic() - start < 15:
            expect("a slow reader", found, right)
    done[server] += 1


async def trap(server, rng):
    async with connection(server) as (r, w):
        w.write(request("/trap", False))
        expect("the planted trap", await to_end(r), refused(500))
    done[server] += 1
    await good_http(server, rng)


POST = "POST /x HTTP/1.1\r\nHost: a\r\n"
BROKEN = [
    (f"{POST}Content-Length: 1\r\nContent-Length: 2\r\n\r\n", 400),
    (f"{POST}Content-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n", 400),
    ("GET / HTTP/1.1\r\n\r\n", 400),
    ("GET / HTTP/1.1\nHost: a\n\n", 400),
    (f"{POST}Transfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", 501),
    (f"GET /{'a' * 9000} HTTP/1.1\r\n", 414),
    (f"GET / HTTP/1.1\r\nHost: a\r\nX: {'a' * 9000}\r\n\r\n", 431),
    (f"{POST}Content-Length: 9000000\r\n\r\n", 413),
]


async def broken_http(server, rng):
    ask, status = rng.choice(BROKEN)
    async with connection(server) as (r, w):
        w.write(ask.encode())
        found = await to_end(r)
        # What the chat allows in a body is the default of 1 MB, so it refuses the same.
        expect(f"broken request {ask[:60]!r}", found, refused(status))
    await good_http(server, rng)


async def garbage(server, rng):
    """Bytes that are nothing, to HTTP or to TLS."""
    async with connection(server, tls=False) as (r, w):
        w.write(rng.randbytes(rng.randrange(1, 3000)) + (b"\r\n\r\n" if rng.random() < 0.7 else b""))
        await good(server, rng)
        with contextlib.suppress(ConnectionError):
            w.write_eof()
        found = await to_end(r)
        if found.startswith(b"HTTP/1.1 2"):
            raise Wrong(f"garbage was answered with {found[:200]!r}")


def hello():
    """The first bytes of a TLS client."""
    out = ssl.MemoryBIO()
    tls = TLS.wrap_bio(ssl.MemoryBIO(), out, server_hostname="localhost")
    with contextlib.suppress(ssl.SSLWantReadError):
        tls.do_handshake()
    return out.read()


async def hang_in_handshake(server, rng):
    first = hello()
    cut = rng.choice([rng.randrange(1, len(first)), len(first)])
    async with connection(server, tls=False) as (r, w):
        w.write(first[:cut])
        if cut == len(first):
            await r.read(rng.randrange(1, 600))
        await good(server, rng)
        if rng.random() < 0.5:
            reset(w)


async def broken_handshake(server, rng):
    first = bytearray(hello())
    for _ in range(rng.randrange(1, 5)):
        first[rng.randrange(len(first))] ^= 1 << rng.randrange(8)
    async with connection(server, tls=False) as (r, w):
        w.write(bytes(first))
        await good(server, rng)
        with contextlib.suppress(ConnectionError):
            w.write_eof()
        await to_end(r)


async def broken_record(server, rng):
    """A handshake that is right, and then a record that is not."""
    async with connection(server, tls=False) as (r, w):
        came, out = ssl.MemoryBIO(), ssl.MemoryBIO()
        tls = TLS.wrap_bio(came, out, server_hostname="localhost")
        while True:
            try:
                tls.do_handshake()
                break
            except ssl.SSLWantReadError:
                w.write(out.read())
                came.write(await r.read(65536) or b"")
        w.write(out.read())
        w.write(b"\x17\x03\x03\x00\x40" + rng.randbytes(64))
        await good(server, rng)
        await to_end(r)


# ---- WebSockets

def frame(data, op=1, fin=True, mask=True, rsv=0):
    n = len(data)
    head = bytes([(0x80 if fin else 0) | rsv | op])
    bit = 0x80 if mask else 0
    head += bytes([bit | n]) if n < 126 else bytes([bit | 126]) + struct.pack(">H", n) if n < 65536 else bytes([bit | 127]) + struct.pack(">Q", n)
    if not mask:
        return head + data
    key = os.urandom(4)
    return head + key + (int.from_bytes(data, "big") ^ int.from_bytes((key * (n // 4 + 1))[:n], "big")).to_bytes(n, "big")


async def upgrade(r, w, path):
    key = base64.b64encode(os.urandom(16))
    w.write(b"GET " + path.encode() + b" HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
            b"Sec-WebSocket-Version: 13\r\nSec-WebSocket-Key: " + key + b"\r\n\r\n")
    head = await r.readuntil(b"\r\n\r\n")
    accept = base64.b64encode(hashlib.sha1(key + b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest())
    if not head.startswith(b"HTTP/1.1 101 ") or b"Sec-WebSocket-Accept: " + accept not in head:
        raise Wrong(f"no upgrade: {head[:300]!r}")


async def receive(r, w):
    """The next message or close as (op, payload). Pings are answered."""
    while True:
        a, b = await r.readexactly(2)
        if a & 0x70 or not a & 0x80 or b & 0x80:
            raise Wrong(f"a frame begins with {a:#x} {b:#x}")
        n = b & 127
        if n > 125:
            n = int.from_bytes(await r.readexactly(2 if n == 126 else 8), "big")
        data = await r.readexactly(n)
        if a & 15 != 9:
            return a & 15, data
        w.write(frame(data, 10))


async def closes(r, w, code):
    op, data = await receive(r, w)
    expect("a close", (op, data[:2]), (8, struct.pack(">H", code)))
    w.write(frame(data[:2], 8))


@contextlib.asynccontextmanager
async def socket_of(server, path, small=False):
    async with connection(server, small=small) as (r, w):
        await soon(upgrade(r, w, path))
        yield r, w


# What must end a connection, and with which code.
BAD_FRAMES = [
    (lambda rng: frame(b"x", mask=False), 1002),
    (lambda rng: frame(b"x", rsv=0x40), 1002),
    (lambda rng: frame(b"x", op=3), 1002),
    (lambda rng: frame(b"x", op=0), 1002),
    (lambda rng: frame(b"x", op=9, fin=False), 1002),
    (lambda rng: frame(b"\xff\xfe"), 1007),
    (lambda rng: b"\x82\xff" + struct.pack(">Q", 1 << 40) + rng.randbytes(4), 1009),
    (lambda rng: frame(struct.pack(">H", 999), 8), 1002),
]


async def bad_frame(server, rng, path, good_one):
    make, code = rng.choice(BAD_FRAMES)
    async with socket_of(server, path) as (r, w):
        sent = make(rng)
        w.write(sent)
        op, data = await receive(r, w)
        # The chat may have a line on the way first.
        while server == "chat" and op == 1:
            op, data = await receive(r, w)
        expect(f"after {sent[:20]!r}", (op, data[:2]), (8, struct.pack(">H", code)))
        await good_one(server, rng)
    done[server] += 1


async def hang_in_frame(server, rng, path, good_one):
    whole = frame(rng.randbytes(rng.choice([10, 1000, 70_000])), 2)
    async with socket_of(server, path) as (r, w):
        w.write(whole[:rng.randrange(1, len(whole))])
        await w.drain()
        await good_one(server, rng)
        if rng.random() < 0.5:
            reset(w)


# ---- The echo

def message(rng):
    if rng.random() < 0.5:
        return 2, rng.randbytes(rng.choice([0, 1, 125, 126, 4000, 65536]))
    return 1, "".join(rng.choice(LETTERS) for _ in range(rng.choice([1, 20, 125, 126, 3000]))).encode()


async def echoes(r, w, rng):
    op, data = message(rng)
    if op == 1 and data in (b"trap", b"bye"):
        return
    if rng.random() < 0.1:
        half = len(data) // 2
        w.write(frame(data[:half], op, fin=False) + frame(b"between", 9) + frame(data[half:], 0))
        expect("a pong", await receive(r, w), (10, b"between"))
    else:
        w.write(frame(data, op))
    expect("an echo", await receive(r, w), (op, data))
    done["echo"] += 1


async def good_echo(server, rng):
    async with socket_of(server, "/chat") as (r, w):
        for _ in range(rng.randrange(1, 4)):
            await echoes(r, w, rng)
        w.write(frame(struct.pack(">H", 1000), 8))
        await closes(r, w, 1000)


async def long_echo(server, rng, pace, rest=0):
    while True:
        async with socket_of(server, "/chat") as (r, w):
            for _ in range(rng.randrange(50, 2000) if not rest else 5):
                await pace()
                if rest:
                    # Rests for longer than the server waits before it pings.
                    start = time.monotonic()
                    while time.monotonic() - start < rest:
                        with contextlib.suppress(asyncio.TimeoutError):
                            a, b = await asyncio.wait_for(r.readexactly(2), 1)
                            expect("a ping of one who rests", a, 0x89)
                            w.write(frame(await r.readexactly(b & 127), 10))
                await soon(echoes(r, w, rng))
            w.write(frame(struct.pack(">H", 1000), 8))
            await soon(closes(r, w, 1000))


async def echo_trap(server, rng):
    async with socket_of(server, "/chat") as (r, w):
        w.write(frame(b"trap"))
        await closes(r, w, 1011)
    done[server] += 1
    await good_echo(server, rng)


async def echo_bye(server, rng):
    async with socket_of(server, "/chat") as (r, w):
        w.write(frame(b"bye"))
        expect("a goodbye", await receive(r, w), (1, b"see you"))
        await closes(r, w, 1000)
    done[server] += 1


async def echo_gone(server, rng):
    async with socket_of(server, "/chat") as (r, w):
        await echoes(r, w, rng)
        if rng.random() < 0.5:
            reset(w)


# ---- The chat

class Member:
    def __init__(self, tag):
        self.tag, self.number, self.heard, self.sent, self.closed = tag, None, {}, 0, None


class Room:
    """Who is there, and what was said. One line is on its way at a time, so a member who reads never lags behind."""

    def __init__(self):
        self.members, self.settled, self.lines = {}, set(), {}
        self.numbers, self.gone = {}, set()
        self.one, self.news, self.count = asyncio.Lock(), asyncio.Event(), 0

    def hears(self, m, data):
        text = data.decode()
        if text.endswith(" left"):
            number = int(text[:-5])
            if any(x.number == number for x in self.settled):
                raise Wrong(f"{m.tag} was told that {text}, who is there")
            self.gone.add(number)
        else:
            number, words = text.split(": ", 1)
            tag, seq = words.split(" ", 2)[:2]
            number, seq = int(number), int(seq)
            expect(f"what {m.tag} heard", words, self.lines.get((tag, seq), f"nothing was said as {tag} {seq}"))
            expect(f"the number of {tag}", number, self.numbers.setdefault(tag, number))
            sender = self.members.get(tag)
            if sender:
                sender.number = number
            expect(f"the order in which {m.tag} heard {tag}", seq, m.heard.get(tag, seq - 1) + 1)
            m.heard[tag] = seq
        self.news.set()
        self.news = asyncio.Event()

    async def listens(self, m, r, w):
        try:
            while True:
                op, data = await receive(r, w)
                if op != 1:
                    m.closed = (op, data[:2])
                    return
                self.hears(m, data)
        except asyncio.CancelledError:
            raise
        except Wrong as e:
            wrong("chat", str(e))
        except Exception as e:
            m.closed = (type(e).__name__, str(e))
        finally:
            self.news.set()
            self.news = asyncio.Event()

    def line(self, m, size):
        seq, m.sent = m.sent, m.sent + 1
        words = f"{m.tag} {seq} " + "x" * size
        self.lines[m.tag, seq] = words
        # Far more than can still be on its way, also to one who has only just come.
        if len(self.lines) > 500:
            del self.lines[next(iter(self.lines))]
        return seq, frame(words.encode())

    async def says(self, m, w, size=20):
        """Says a line and waits until all who are there have it. The lock is held."""
        seq, data = self.line(m, size)
        w.write(data)
        await w.drain()
        waiting = self.settled | {m}
        while late := [x for x in waiting if x.heard.get(m.tag, -1) < seq]:
            for x in late:
                if x.closed:
                    self.settled.discard(x)
                    raise Wrong(f"{x.tag} was let go or cut off before it heard {m.tag} {seq}: {x.closed}")
            await self.news.wait()
        done["chat"] += 1

    def new(self):
        self.count += 1
        m = Member(f"m{self.count}")
        self.members[m.tag] = m
        return m

    @contextlib.asynccontextmanager
    async def member(self, lock):
        """Joins and says a line. `lock` is `self.one`, or nothing for whoever holds it already."""
        m = self.new()
        try:
            async with socket_of("chat", "/") as (r, w):
                listening = asyncio.create_task(self.listens(m, r, w))
                try:
                    async with lock:
                        await soon(self.says(m, w))
                        self.settled.add(m)
                    yield m, w, listening
                finally:
                    self.settled.discard(m)
                    listening.cancel()
                    with contextlib.suppress(asyncio.CancelledError):
                        await listening
        finally:
            del self.members[m.tag]


async def stays(room, rng, pace):
    while True:
        async with room.member(room.one) as (m, w, _):
            for _ in range(rng.randrange(50, 600)):
                await pace()
                async with room.one:
                    await soon(room.says(m, w, rng.choice([5, 50, 500])))


async def visits(room, rng, pace):
    """Comes, talks and goes: without a word, with a close, or by /bye."""
    how = rng.choice(["silent", "reset", "close", "bye"])
    async with room.member(room.one) as (m, w, listening):
        for _ in range(rng.randrange(0, 5)):
            await pace()
            async with room.one:
                await room.says(m, w)
        async with room.one:
            room.settled.discard(m)
            if how == "reset":
                reset(w)
            elif how == "close":
                w.write(frame(struct.pack(">H", 1000), 8))
                await listening
                expect("the answer to a close", m.closed, (8, struct.pack(">H", 1000)))
            elif how == "bye":
                w.write(frame(b"/bye"))
                await listening
                expect("after /bye", m.closed, (8, struct.pack(">H", 1000)))


async def does_not_read(room):
    """Joins and reads nothing. The room lets it go, and nobody who reads loses a line."""
    async with connection("chat", small=True) as (r, w):
        await upgrade(r, w, "/")
        async with room.one:
            if not room.settled:
                return
            witness, quiet = next(iter(room.settled)), room.new()
            try:
                seq, data = room.line(quiet, 20)
                w.write(data)
                while witness.heard.get(quiet.tag) != seq and witness in room.settled:
                    await room.news.wait()
                async with room.member(contextlib.nullcontext()) as (talker, its, _):
                    for _ in range(1000):
                        if quiet.number in room.gone:
                            break
                        await room.says(talker, its, 16_000)
                    else:
                        raise Wrong("one who reads nothing was not let go after 1000 lines of 16 KB")
            finally:
                del room.members[quiet.tag]
        rest = await receive(r, w)
        while rest[0] == 1:
            rest = await receive(r, w)
        expect("what one who did not read got at last", (rest[0], rest[1][:2]), (8, struct.pack(">H", 1000)))


async def chat_gone(server, rng):
    """Joins and is gone before it has said anything."""
    async with socket_of("chat", "/") as (r, w):
        if rng.random() < 0.5:
            reset(w)


async def good(server, rng):
    """One good exchange with a server, of its own kind."""
    await (good_echo if server == "echo" else good_http)(server, rng)


async def forever(server, what, work, pause):
    while True:
        await guarded(server, what, work())
        await asyncio.sleep(pause)


def pacer(rate):
    """Gives each caller the next moment, and catches up no more than a second after standing still."""
    at = time.monotonic()

    async def pace():
        nonlocal at
        at = max(at + 1 / rate, time.monotonic() - 1)
        await asyncio.sleep(at - time.monotonic())
    return pace


# What is broken or unusual, by server: how often it comes against the others, and what it is.
def odd_ones(server, room, rng, pace):
    on = lambda f: (f, server, rng)
    pages = [(3, *on(hang_in_request)), (3, *on(hang_in_answer)), (2, *on(slow_request)), (1, *on(too_slow_request)),
             (4, *on(broken_http)), (3, *on(garbage))]
    wire = [(3, *on(hang_in_handshake)), (3, *on(broken_handshake)), (2, *on(broken_record))]
    sockets = lambda path, good_one: [(3, bad_frame, server, rng, path, good_one), (3, hang_in_frame, server, rng, path, good_one)]
    return {
        "chat": lambda: pages + sockets("/", good_http) + [(6, visits, room, rng, pace), (2, *on(chat_gone)), (0.5, does_not_read, room)],
        "http": lambda: pages + [(2, *on(slow_answer)), (4, *on(trap))],
        "https": lambda: pages + wire + [(2, *on(slow_answer)), (4, *on(trap))],
        "echo": lambda: wire + sockets("/chat", good_echo) + [(4, *on(echo_trap)), (3, *on(echo_bye)), (3, *on(echo_gone)), (2, *on(garbage))],
    }[server]()


async def odd(server, table, rng):
    weights = [row[0] for row in table]
    running = set()
    while True:
        await asyncio.sleep(BETWEEN)
        # Some of these take long, so the next does not wait for them. No more than a few are there at once.
        if len(running) < 4:
            _, work, *args = rng.choices(table, weights)[0]
            tried[f"{server} {work.__name__}"] += 1
            task = asyncio.create_task(guarded(server, work.__name__, soon(work(*args))))
            running.add(task)
            task.add_done_callback(running.discard)


def traffic(server, room):
    """All that comes to one server, each part as something to run for ever."""
    rng = lambda what: random.Random(f"{SEED} {server} {what}")
    pace = pacer(RATES[server])

    def short(work, many):
        def each(dice):
            async def once():
                await pace()
                await soon(work(server, dice))
            return forever(server, work.__name__, once, 0)
        return [each(rng(f"short {i}")) for i in range(many)]

    def stay(what, many, work):
        return [forever(server, what, work(rng(f"long {i}")), 1) for i in range(many)]

    steady = {
        "chat": lambda: stay("a member", 6, lambda dice: lambda: stays(room, dice, pace)),
        "echo": lambda: stay("a long session", 3, lambda dice: lambda: long_echo(server, dice, pace)) + short(good_echo, 2)
        + stay("one who rests", 1, lambda dice: lambda: long_echo(server, dice, pacer(1), 75)),
    }.get(server, lambda: stay("a long connection", 2, lambda dice: lambda: long_http(server, dice, pace)) + short(good_http, 3))()
    dice = rng("odd")
    return steady + [odd(server, odd_ones(server, room, dice, pace), dice)]


async def reports():
    while True:
        say(done=done, open=open_now, stale=stale, wrong_count=wrong_count, tried=tried)
        await asyncio.sleep(1)


async def main():
    loop, stop = asyncio.get_running_loop(), asyncio.Event()

    def commands():
        global ending
        for line in sys.stdin:
            ending = ending or line.strip() == "end"
        loop.call_soon_threadsafe(stop.set)

    threading.Thread(target=commands, daemon=True).start()
    room = Room()
    running = [asyncio.create_task(t) for t in [reports(), *(t for server in SERVERS for t in traffic(server, room))]]
    await stop.wait()
    os._exit(0)


asyncio.run(main())
