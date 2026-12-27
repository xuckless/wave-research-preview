#!/usr/bin/env python3
"""`websocket` over real connections: the clients of node and bun against `websocket.serve` and `https.serve_sockets`, ours against
the server of bun and against one written here from RFC 6455, and broken frames cut at every byte.

    python3 tests/websockets/sockets.py    after `cargo build`

The certificates are made here each time. Only 127.0.0.1 is used. A node or a bun that is not there is left out, and said.
"""
import base64, hashlib, os, shutil, signal, socket, struct, subprocess, sys, tempfile, threading

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path += [os.path.join(ROOT, "tools"), os.path.join(ROOT, "tests", "tls"), os.path.join(ROOT, "tests", "https")]
import alarm, cache
from https import Server, said
from tls import certificates
from https import PATIENCE

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
MAGIC = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
NODE, BUN = shutil.which("node"), shutil.which("bun")
# What node and bun say of ours.
SPOKEN = ["echo: same 10 1000", "many: in order 3000", "bye: see you 1000", "trap: 1011", "large: 1009", "other: refused"]


def framed(first, payload, mask=b"\x07\x63\xc8\x01"):
    n = len(payload)
    size = bytes([n | (0x80 if mask else 0)]) if n < 126 else bytes([126 | (0x80 if mask else 0)]) + struct.pack(">H", n)
    return bytes([first]) + size + mask + (bytes(b ^ mask[i % 4] for i, b in enumerate(payload)) if mask else payload)


# Broken frames, and the code of the close frame that answers each.
BROKEN = [
    ("no mask", b"\x81\x02hi", 1002),
    ("a reserved bit", framed(0xc1, b""), 1002),
    ("an opcode that there is not", framed(0x83, b""), 1002),
    ("a ping in fragments", framed(0x09, b""), 1002),
    ("a long ping", framed(0x89, b"a" * 126), 1002),
    ("a continuation of nothing", framed(0x80, b""), 1002),
    ("a new message inside one", framed(0x01, b"a") + framed(0x81, b"b"), 1002),
    ("a length said too long", b"\x82\xfe\x00\x05\x01\x02\x03\x04", 1002),
    ("too much by its length", b"\x82\xff\x00\x00\x00\x00\x01\x00\x00\x00", 1009),
    ("a close of one byte", framed(0x88, b"\x03"), 1002),
    ("a close code that may not be sent", framed(0x88, b"\x03\xed"), 1002),
    ("text that is no UTF-8", framed(0x81, b"\xff"), 1007),
    ("half a pair, before the message ends", framed(0x01, b"\xed\xa0"), 1007),
    ("a character that never ends", framed(0x01, b"\xe2") + framed(0x80, b"\x82"), 1007),
]


def reads(c, n):
    got = b""
    while len(got) < n:
        more = c.recv(n - len(got))
        if not more:
            raise EOFError(got)
        got += more
    return got


def frame(c):
    """The next frame: its first byte, whether it had a mask, and what it holds."""
    first, second = reads(c, 2)
    size = second & 0x7f
    if size > 125:
        size = int.from_bytes(reads(c, 2 if size == 126 else 8), "big")
    mask = reads(c, 4) if second & 0x80 else bytes(4)
    return first, bool(second & 0x80), bytes(b ^ mask[i % 4] for i, b in enumerate(reads(c, size)))


def head(c):
    got = b""
    while not got.endswith(b"\r\n\r\n"):
        got += reads(c, 1)
    return got.decode()


def accept(key):
    return base64.b64encode(hashlib.sha1(key.encode() + MAGIC).digest()).decode()


def joined(port, extra=b"", version="13"):
    c = socket.create_connection(("127.0.0.1", int(port)), timeout=PATIENCE)
    key = base64.b64encode(os.urandom(16)).decode()
    c.sendall(f"GET /chat HTTP/1.1\r\nHost: a\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Version: {version}\r\nSec-WebSocket-Key: {key}\r\n\r\n".encode() + extra)
    reply = head(c)
    if reply.startswith("HTTP/1.1 101"):
        assert accept(key) in reply, reply
    return c, reply.split("\r\n")[0]


def closes(c):
    """The messages until the close frame, and its code."""
    got = []
    while True:
        first, masked, payload = frame(c)
        assert not masked
        if first == 0x88:
            return got, int.from_bytes(payload[:2], "big")
        got.append((first, payload))


def queued(path, here, there):
    """The bytes that lie unread for the socket from port `there` to port `here`, by the list of the system."""
    with open(path) as f:
        for line in f.readlines()[1:]:
            local, remote, _, queues = line.split()[1:5]
            if local.endswith(f":{here:04X}") and remote.endswith(f":{there:04X}"):
                return int(queues.split(":")[1], 16)
    return 0


def taken(c):
    """Waits until the server has read all that was sent, so that what comes next comes to it by itself. A system that keeps no
    list of its sockets gives no way to tell, and there parts may arrive together."""
    while os.path.exists("/proc/net/tcp") and queued("/proc/net/tcp", c.getpeername()[1], c.getsockname()[1]):
        os.sched_yield()


def broken(port):
    """Each broken frame, sent in two parts that are cut at each byte, and byte by byte."""
    wrong, count = [], 0
    for what, sent, code in BROKEN:
        cuts = range(1, len(sent)) if len(sent) < 40 else [1, 2, 3, 6, len(sent) - 1]
        for parts in [*[[sent[:cut], sent[cut:]] for cut in cuts], [bytes([b]) for b in sent]]:
            c, _ = joined(port)
            with c:
                for part in parts:
                    c.sendall(part)
                    taken(c)
                got = closes(c)
                count += 1
                if got != ([], code):
                    wrong.append(f"{what} in parts of {[len(p) for p in parts][:4]}: {got}, and not {code}")
    return count, wrong


def by_hand(port):
    """What a client by hand hears: the handshake, what may stand between fragments, and a rest that is pinged."""
    c, status = joined(port, framed(0x81, b"early"))
    with c:
        yield "a handshake with a frame behind it", (status, frame(c)[2]), ("HTTP/1.1 101 Switching Protocols", b"early")
        c.sendall(framed(0x01, b"Hel") + framed(0x89, b"there?") + framed(0x8a, b"") + framed(0x80, b"lo"))
        yield "a ping between fragments", [frame(c), frame(c)], [(0x8a, False, b"there?"), (0x81, False, b"Hello")]
        yield "a rest", frame(c)[0], 0x89
        c.sendall(framed(0x8a, b""))
        yield "a rest again", frame(c)[0], 0x89
        # No answer this time.
        yield "and nobody there", closes(c), ([], 1001)
    c, status = joined(port, version="8")
    c.close()
    yield "another version", status, "HTTP/1.1 426 Upgrade Required"


def rfc_server(script):
    """A server of one connection that does `script` with it, and keeps what it found."""
    listener = socket.create_server(("127.0.0.1", 0))
    listener.settimeout(PATIENCE)
    found = []

    def serves():
        with listener, listener.accept()[0] as c:
            c.settimeout(PATIENCE)
            request = head(c)
            key = next(line.split(": ")[1] for line in request.split("\r\n") if line.lower().startswith("sec-websocket-key"))
            try:
                script(c, f"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept(key)}\r\n\r\n".encode(), found)
            except (EOFError, ConnectionError) as e:
                found.append(("gone", type(e).__name__))

    thread = threading.Thread(target=serves, daemon=True)
    thread.start()
    return str(listener.getsockname()[1]), thread, found


def fragments(c, reply, found):
    whole = reply + framed(0x01, b"Hel", b"") + framed(0x89, b"?", b"") + framed(0x00, b"l", b"") + framed(0x80, b"o", b"")
    for i in range(0, len(whole), 3):
        c.sendall(whole[i:i + 3])
    found.append(frame(c))
    c.sendall(framed(0x88, struct.pack(">H", 1000), b""))
    found.append(frame(c))


def sends(data):
    def script(c, reply, found):
        c.sendall(reply + data)
        found.append(frame(c)[0::2])
    return script


def cut(c, reply, _found):
    c.sendall(reply + b"\x81\x05Hel")


# What the server here does, what ours says of it, and what it then finds.
RFC = [
    ("fragments with a ping between them", fragments, "pinged\ntext 5 Hello\nclosed 1000", [(0x8a, True, b"?"), (0x88, True, b"\x03\xe8")]),
    ("a frame with a mask", sends(framed(0x81, b"hi")), "err bad_mask", [(0x88, b"\x03\xea")]),
    ("text that is no UTF-8", sends(framed(0x81, b"\xff", b"")), "err not_utf8", [(0x88, b"\x03\xef")]),
    ("an end without a close frame", cut, "err cut_short", []),
]


def main():
    folder, wrong, count, left_out = tempfile.mkdtemp(prefix="wave_sockets_", dir=os.environ.get("TMPDIR")), [], 0, []
    at = lambda name: os.path.join(folder, name)

    def expect(what, found, right):
        nonlocal count
        count += 1
        if found != right:
            wrong.append(f"{what}: {found!r}, and not {right!r}")

    try:
        certificates(folder)
        sockets = at("sockets")
        subprocess.run([WAVE, "build", os.path.join(HERE, "main.wave"), "--sanitize", "-o", sockets], check=True, timeout=1800)
        secure = [sockets, "secure", at("ec.pem"), at("ec.key")]
        # The clients of others against ours, with a long rest so that a slow machine is not pinged.
        for name, tool in (("node", NODE), ("bun", BUN)):
            if not tool:
                left_out.append(name)
                continue
            for scheme, start in (("ws", [sockets, "server"]), ("wss", secure)):
                server = Server([*start, "1000", str(1000 * PATIENCE)])
                done = subprocess.run([tool, os.path.join(HERE, "client.mjs"), f"{scheme}://localhost:{server.port}", at("root.pem")], capture_output=True, text=True, timeout=5 * PATIENCE,
                                      env={**os.environ, "NODE_EXTRA_CA_CERTS": at("root.pem")})
                expect(f"{name} over {scheme}", done.stdout.split("\n")[:-1], SPOKEN)
                server.process.send_signal(signal.SIGTERM)
                expect(f"ours ends after {name} over {scheme}", server.ends(), ("ended", 0, []))
        # No ping comes between the parts of a broken frame, however long they take.
        server = Server([sockets, "server", "500", str(1000 * PATIENCE)])
        rows, found = broken(server.port)
        count += rows
        wrong += found
        server.process.send_signal(signal.SIGTERM)
        expect("ours ends after the broken frames", server.ends(), ("ended", 0, []))
        # This one pings who rests, and a client has that long to answer it.
        server = Server([sockets, "server", "500", "5000"])
        for what, got, right in by_hand(server.port):
            expect(what, got, right)
        # Whoever is there when it is asked to end hears that.
        c, _ = joined(server.port)
        with c:
            server.process.send_signal(signal.SIGTERM)
            expect("at the end", closes(c), ([], 1001))
        expect("ours ends with a client there", server.ends(), ("ended", 0, []))
        # Ours as the client.
        for scheme, keys in (("ws", []), ("wss", [at("ec.pem"), at("ec.key")])):
            if not BUN:
                break
            server = Server([BUN, os.path.join(HERE, "server.mjs"), *keys])
            url = f"{scheme}://localhost:{server.port}/"
            for says, right in [(["hello", "hé ☺", "ping", "big", "data"], "text 5 hello\ntext 7 hé ☺\npinged\ntext 4 ping\ntext 200000 " + "y" * 20 + "\ndata 70000\nclosed 1000"),
                                (["one", "bye"], "text 3 one\nclosed 1000")]:
                expect(f"ours asks bun over {scheme} {says}", said([sockets, "client", url, at("root.pem"), *says]), right)
            server.process.kill()
            server.process.wait()
        for what, script, right, then in RFC:
            port, thread, found = rfc_server(script)
            expect(f"ours hears {what}", said([sockets, "client", f"ws://localhost:{port}/", ""]), right)
            thread.join(PATIENCE)
            expect(f"ours answers {what}", found, then)
        print(f"{count} rows, {len(wrong)} wrong" + "".join(f", without {name}" for name in left_out), *wrong[:30], sep="\n  ")
    finally:
        shutil.rmtree(folder)
    sys.exit(len(wrong) > 0)


if __name__ == "__main__":
    main()
