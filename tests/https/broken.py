#!/usr/bin/env python3
"""Broken messages, cut anywhere and with bytes changed, at running servers for HTTP, for TLS and for WebSockets.

    python3 tests/https/broken.py [SEED]    after `cargo build`

After each of them a good client is served. None of them is answered with a 500 or with 1011: a trap in a reader would cost
its own connection only, and would still be a bug. The bytes are changed as the seed says, so what fails once fails again.
"""
import os, random, re, shutil, socket, ssl, subprocess, sys, tempfile

from cores import PATIENCE, ROOT, WAVE, Peer, certificates, serves

CHANGED, CUTS = 120, 60
# What a server says where its session ended in a mistake: the status, or the close frame.
MISTAKE = re.compile(rb"HTTP/1\.1 500 |\x88.\x03\xf3", re.DOTALL)
TELLING = [0, 1, 0x7e, 0x7f, 0x80, 0xff, *b"\r\n :0123456789,;"]

ASKS = [
    b"GET / HTTP/1.1\r\nHost: localhost\r\nUser-Agent: x\r\nAccept: */*\r\n\r\n",
    b"POST / HTTP/1.1\r\nHost: localhost\r\nContent-Length: 11\r\nConnection: close\r\n\r\nhello there",
    b"POST / HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5;a=b\r\nhello\r\n0\r\nX-After: y\r\n\r\n",
    b"GET /a%20b?c=d HTTP/1.1\r\nHost: localhost\r\n\r\nHEAD / HTTP/1.0\r\n\r\n",
]
UPGRADE = (b"GET /chat HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: keep-alive, Upgrade\r\n"
           b"Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n")


def framed(first, payload):
    mask = b"\x11\x22\x33\x44"
    n = len(payload)
    length = bytes([0x80 | n]) if n < 126 else b"\xfe" + n.to_bytes(2, "big") if n < 1 << 16 else b"\xff" + n.to_bytes(8, "big")
    return bytes([first]) + length + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(payload))


FRAMES = [
    framed(0x81, b"hello"),
    # Signs of two, three and four bytes.
    framed(0x81, "".join(map(chr, [0x67, 0xfc, 0xdf, 0x20, 0x2603, 0x20, 0x1f600])).encode()),
    framed(0x82, bytes(range(200))),
    framed(0x82, bytes(70_000)),
    framed(0x01, b"one ") + framed(0x89, b"ping") + framed(0x00, b"two ") + framed(0x8a, b"") + framed(0x80, b"three"),
    framed(0x88, (1000).to_bytes(2, "big") + b"done"),
]


def broken(seeds, rng):
    """Each seed cut at its every byte, or at some if it is long, and then with a few things changed."""
    for seed in seeds:
        for at in range(len(seed)) if len(seed) <= CUTS else sorted(rng.sample(range(len(seed)), CUTS)):
            yield seed[:at]
        for _ in range(CHANGED):
            out = bytearray(seed)
            for _ in range(rng.randint(1, 4)):
                if not out:
                    break
                # Heads are at the front, so that is where most of the changes go.
                at = min(rng.randrange(len(out)), rng.randrange(len(out)))
                match rng.randrange(5):
                    case 0: out[at] ^= 1 << rng.randrange(8)
                    case 1: out[at] = rng.choice(TELLING)
                    case 2: del out[at:at + rng.randint(1, 8)]
                    case 3: out[at:at] = out[at:at + rng.randint(1, 8)]
                    case 4: out[at:at] = bytes(rng.choice(TELLING) for _ in range(rng.randint(1, 8)))
            yield bytes(out)


def rest(sock):
    """All that still comes, until the server closes."""
    got = b""
    try:
        while more := sock.recv(65536):
            got += more
    except (ConnectionResetError, BrokenPipeError):
        pass
    return got


def sends(sock, data):
    """Sends and says that this was all. A server that has closed already takes no more."""
    try:
        sock.sendall(data)
        sock.shutdown(socket.SHUT_WR)
    except OSError:
        pass


class Sealed:
    """TLS whose bytes are in hand before they are sent."""

    def __init__(self, port, roots, greet=True):
        self.socket = socket.create_connection(("127.0.0.1", port), timeout=PATIENCE)
        self.come, self.go = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.tls = ssl.create_default_context(cafile=roots).wrap_bio(self.come, self.go, server_hostname="localhost")
        if greet:
            while not self.shaken():
                self.socket.sendall(self.go.read())
                self.takes()

    def shaken(self):
        try:
            self.tls.do_handshake()
            return True
        except ssl.SSLWantReadError:
            return False

    def takes(self):
        more = self.socket.recv(65536)
        if not more:
            raise EOFError
        self.come.write(more)

    def seals(self, plain):
        self.tls.write(plain)
        return self.go.read()

    def opened(self):
        """All that comes, opened."""
        self.come.write(rest(self.socket))
        self.come.write_eof()
        got = b""
        try:
            while more := self.tls.read(65536):
                got += more
        except ssl.SSLError:
            pass
        return got


def tried(cases, good):
    count = 0
    for case, got in cases:
        assert not MISTAKE.search(got), (case[:200], len(case), got[:200])
        try:
            good()
        except Exception as e:
            raise AssertionError(f"no good answer after {case[:200]!r} ({len(case)} bytes)") from e
        count += 1
    return count


def over_tcp(port, data, before=b""):
    with socket.create_connection(("127.0.0.1", port), timeout=PATIENCE) as sock:
        if before:
            sock.sendall(before)
            got = b""
            while b"\r\n\r\n" not in got:
                got += sock.recv(65536)
        sends(sock, data)
        return rest(sock)


def plain_http(port, rng):
    def good():
        peer = Peer(port)
        peer.asks("/")
        assert peer.answered() == (404, b"nothing here\n")
        peer.close()

    return tried(((case, over_tcp(port, case)) for case in broken([*ASKS, UPGRADE], rng)), good)


def web_frames(port, rng):
    def good():
        peer = Peer(port).upgrades("/chat")
        peer.says("still")
        assert peer.hears() == "still"
        peer.close()

    return tried(((case, over_tcp(port, case, before=UPGRADE)) for case in broken(FRAMES, rng)), good)


def room_frames(port, rng):
    def good():
        peer = Peer(port).upgrades("/")
        peer.says("still")
        while not str(peer.hears()).endswith(": still"):
            pass
        peer.close()

    return tried(((case, over_tcp(port, case, before=UPGRADE.replace(b"/chat", b"/"))) for case in broken(FRAMES, rng)), good)


def under_tls(port, roots, rng):
    def good():
        peer = Peer(port, roots)
        peer.asks("/")
        assert peer.answered() == (200, b"hello")
        peer.close()

    def inside(case):
        """Broken HTTP in TLS that is in order."""
        peer = Sealed(port, roots)
        with peer.socket:
            sends(peer.socket, peer.seals(case) if case else b"")
            return peer.opened()

    count = tried(((case, inside(case)) for case in broken(ASKS[:2], rng)), good)
    # Broken TLS. Whoever fails at it is held for a while, so nothing of it is waited for. First the first flight.
    hello = Sealed(port, roots, greet=False)
    assert not hello.shaken()
    first = hello.go.read()
    hello.socket.close()

    def opens(case):
        with socket.create_connection(("127.0.0.1", port), timeout=PATIENCE) as sock:
            sends(sock, case)
        return b""

    count += tried(((case, opens(case)) for case in broken([first], rng)), good)

    # Then the second flight and a record behind it, which only the connection that made them can be sent.
    def later(second):
        peer = Sealed(port, roots, greet=False)
        with peer.socket:
            while not peer.shaken():
                peer.socket.sendall(peer.go.read())
                peer.takes()
            sealed = peer.go.read()
            if not second:
                peer.socket.sendall(sealed)
                sealed = peer.seals(ASKS[0])
            sends(peer.socket, rng.choice(list(broken([sealed], rng))))
        return b""

    for second in (True, False):
        what = b"a changed second flight" if second else b"a changed record"
        count += tried(((what, later(second)) for _ in range(CUTS + CHANGED)), good)
    return count


def main():
    seed = int((sys.argv[1:] + ["1"])[0])
    folder = tempfile.mkdtemp(prefix="wave_broken_", dir=os.environ.get("TMPDIR"))
    try:
        certificates(folder)
        chain, key, roots = (os.path.join(folder, n) for n in ("ec.pem", "ec.key", "root.pem"))

        def built(program, name):
            out = os.path.join(folder, name)
            subprocess.run([WAVE, "build", os.path.join(ROOT, program), "--sanitize", "-o", out], check=True, timeout=1800)
            return out

        https = built("tests/https/main.wave", "https")
        sockets = built("tests/websockets/main.wave", "sockets")
        chat = built("examples/room.wave", "room")
        for what, command, work in (
            ("HTTP", [sockets, "server", "200", "600000"], plain_http),
            ("WebSocket frames", [sockets, "server", "200", "600000"], web_frames),
            ("WebSocket frames at a room", [chat], room_frames),
            ("TLS", [https, "server", chain, key, "600000", "100000", "1"], lambda port, rng: under_tls(port, roots, rng)),
        ):
            def broke(port):
                print(f"{what}: {work(port, random.Random(seed))} broken messages, and a good client served after each", flush=True)
                return []

            serves(command, broke)
    finally:
        shutil.rmtree(folder)


if __name__ == "__main__":
    main()
