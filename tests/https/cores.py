#!/usr/bin/env python3
"""What serves over TLS and the WebSocket servers, on four cores under the thread sanitizer, with several clients at once.

    python3 tests/https/cores.py    after `cargo build`

`wave build --sanitize` makes each program as it always does, the C of packages included, with a `clang` in front that watches
threads where it would watch addresses. Nothing here is decided by a clock: the limits only keep a hang from lasting.
"""
import base64, os, shutil, signal, socket, ssl, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path += [os.path.join(ROOT, "tools"), os.path.join(ROOT, "tests", "tls")]
import alarm, cache
from tls import certificates

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
CORES, CLIENTS, ROUNDS, PATIENCE = 4, 12, 6, 600


def built(folder, program, name):
    out = os.path.join(folder, name)
    wrapped = os.path.join(folder, "bin")
    if not os.path.isdir(wrapped):
        os.mkdir(wrapped)
        with open(os.path.join(wrapped, "clang"), "w") as f:
            f.write(f'#!/bin/bash\nexec {shutil.which("clang")} "${{@/address,undefined/thread}}"\n')
        os.chmod(os.path.join(wrapped, "clang"), 0o755)
    # A cache of its own: what is in it is not what its names say.
    env = {**os.environ, "PATH": f"{wrapped}:{os.environ['PATH']}", "WAVE_CACHE": os.path.join(folder, "cache")}
    subprocess.run([WAVE, "build", os.path.join(ROOT, program), "--sanitize", "-o", out], check=True, timeout=1800, env=env)
    with open(out, "rb") as f:
        assert b"__tsan_init" in f.read(), f"{name} is not watched"
    return out


class Peer:
    """A client by hand, over TCP or TLS."""

    def __init__(self, port, roots=None):
        self.socket = socket.create_connection(("127.0.0.1", port), timeout=PATIENCE)
        if roots:
            self.socket = ssl.create_default_context(cafile=roots).wrap_socket(self.socket, server_hostname="localhost")
        self.got = b""

    def more(self):
        more = self.socket.recv(65536)
        if not more:
            raise EOFError(self.got)
        self.got += more

    def reads(self, n):
        while len(self.got) < n:
            self.more()
        out, self.got = self.got[:n], self.got[n:]
        return out

    def head(self):
        while b"\r\n\r\n" not in self.got:
            self.more()
        head, self.got = self.got.split(b"\r\n\r\n", 1)
        return head.decode()

    def asks(self, path="/", body=b""):
        self.socket.sendall(f"GET {path} HTTP/1.1\r\nHost: localhost\r\nContent-Length: {len(body)}\r\n\r\n".encode() + body)

    def answered(self):
        head = self.head()
        length = next(int(line.split(":")[1]) for line in head.split("\r\n") if line.lower().startswith("content-length:"))
        return int(head.split()[1]), self.reads(length)

    def upgrades(self, path):
        key = base64.b64encode(os.urandom(16)).decode()
        self.socket.sendall(f"GET {path} HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                            f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n".encode())
        assert " 101 " in self.head()
        return self

    def says(self, text, kind=1):
        mask, data = os.urandom(4), text.encode()
        length = bytes([0x80 | len(data)]) if len(data) < 126 else bytes([0x80 | 126]) + len(data).to_bytes(2, "big")
        self.socket.sendall(bytes([0x80 | kind]) + length + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(data)))

    def hears(self):
        """The next message, or the code of the close frame."""
        while True:
            first, n = self.reads(2)
            if n == 126:
                n = int.from_bytes(self.reads(2), "big")
            payload = self.reads(n)
            if first & 15 == 8:
                return int.from_bytes(payload[:2], "big")
            if first & 15 == 1:
                return payload.decode()

    def close(self):
        self.socket.close()


def at_once(work):
    with ThreadPoolExecutor(CLIENTS) as pool:
        list(pool.map(work, range(CLIENTS)))


def web(port, roots, path, hello):
    """Requests on kept connections, and among them some that break off or are no HTTP."""

    def one(n):
        for _ in range(ROUNDS):
            peer = Peer(port, roots)
            if n % 4 == 1:
                peer.socket.sendall(b"GET / HT")
            elif n % 4 == 2:
                peer.socket.sendall(b"no request at all\r\n\r\n")
                assert peer.answered()[0] == 400
            elif n % 4 == 3 and roots:
                # Under the TLS, so that it is no record.
                under = socket.socket(fileno=os.dup(peer.socket.fileno()))
                under.sendall(b"\x17\x03\x03\x00\x20" + b"j" * 32)
                under.close()
            else:
                for _ in range(3):
                    peer.asks(path)
                    assert peer.answered() == hello
            peer.close()

    at_once(one)


def echoes(port, roots):
    """Messages that come back, a mistake in `talk`, a goodbye, and who goes in the middle of a frame."""

    def one(n):
        for _ in range(ROUNDS):
            peer = Peer(port, roots).upgrades("/chat")
            for i in range(8):
                text = f"{n}-{i}-" + "x" * (i * 300)
                peer.says(text)
                assert peer.hears() == text
            if n % 4 == 1:
                peer.says("trap")
                assert peer.hears() == 1011
            elif n % 4 == 2:
                peer.says("bye")
                assert [peer.hears(), peer.hears()] == ["see you", 1000]
            elif n % 4 == 3:
                peer.socket.sendall(b"\x81\x85\x01\x02")
            peer.close()

    at_once(one)


def stays(port, roots, path):
    """One that is there when the server is asked to end."""
    return Peer(port, roots).upgrades(path)


def room(port):
    """Eight members say something at once, as often as each has heard all of the round before. So eight lines are offered to each,
    which is what its channel holds, and nobody is let go."""
    members = []
    for n in range(8):
        member = Peer(port).upgrades("/")
        member.says(f"hello {n}")
        # Joined, once its own line has come back.
        while not member.hears().endswith(f"hello {n}"):
            pass
        members.append(member)
    # Nothing of the hellos still waits for anybody when the rounds begin.
    for member in members[:-1]:
        while not member.hears().endswith(f"hello {len(members) - 1}"):
            pass

    def heard(member, word):
        got = set()
        while len(got) < len(members):
            line = member.hears()
            if line.split(": ", 1)[-1].startswith(word):
                got.add(line.split(": ", 1)[1])
        return got

    def rounds(of):
        with ThreadPoolExecutor(len(members)) as pool:
            for r in range(ROUNDS):
                word = f"{of}-{r}-"
                list(pool.map(lambda n: members[n].says(f"{word}{n}"), range(len(members))))
                said = {f"{word}{n}" for n in range(len(members))}
                assert list(pool.map(lambda m: heard(m, word), members)) == [said] * len(members)

    rounds("all")
    members.pop(3).close()
    rounds("fewer")
    leaving = members.pop()
    leaving.says("/bye")
    while (last := leaving.hears()) != 1000:
        assert isinstance(last, str), last
    leaving.close()
    rounds("fewest")
    return members


def serves(command, work):
    """One server does the work and is asked to end. What is still there then hears it."""
    with tempfile.TemporaryFile() as errors:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=errors, text=True, preexec_fn=alarm.after(10 * PATIENCE))
        try:
            said = process.stdout.readline()
            assert said.startswith("port "), said
            there = work(int(said.split()[1]))
            process.send_signal(signal.SIGTERM)
            for peer in there:
                while (last := peer.hears()) != 1001:
                    assert isinstance(last, str), last
                peer.close()
            process.wait(PATIENCE)
        finally:
            process.kill()
            process.wait()
            errors.seek(0)
            wrote = errors.read().decode(errors="replace")
            # First what the sanitizer said, since that is why the work failed.
            assert "Sanitizer" not in wrote, wrote[:6000]
        assert process.returncode == 0, (process.returncode, wrote[-2000:])


def main():
    folder = tempfile.mkdtemp(prefix="wave_tls_cores_", dir=os.environ.get("TMPDIR"))
    try:
        certificates(folder)
        chain, key, roots = (os.path.join(folder, n) for n in ("ec.pem", "ec.key", "root.pem"))
        https = built(folder, "tests/https/main.wave", "https")
        sockets = built(folder, "tests/websockets/main.wave", "sockets")
        chat = built(folder, "examples/room.wave", "room")

        def plain(port):
            web(port, None, "/", (404, b"nothing here\n"))
            echoes(port, None)
            return [stays(port, None, "/chat") for _ in range(CORES)]

        def secure(port):
            web(port, roots, "/", (404, b"nothing here\n"))
            echoes(port, roots)
            return [stays(port, roots, "/chat") for _ in range(CORES)]

        def only_https(port):
            web(port, roots, "/", (200, b"hello"))
            return []

        def counted(port):
            seen = []

            def one(_):
                peer = Peer(port, roots)
                for _ in range(ROUNDS):
                    peer.asks("/count")
                    status, body = peer.answered()
                    assert status == 200, (status, body)
                    seen.append(int(body))
                peer.close()

            at_once(one)
            assert sorted(seen) == list(range(1, CLIENTS * ROUNDS + 1)), sorted(seen)
            return []

        for what, command, work in (
            ("https that asks outside", [https, "counting", chain, key, "600000", "1000", str(CORES)], counted),
            ("https", [https, "server", chain, key, "600000", "1000", str(CORES)], only_https),
            ("ws", [sockets, "server", "1000", "600000", str(CORES)], plain),
            ("https and wss", [sockets, "secure", chain, key, "1000", "600000", str(CORES)], secure),
            ("a room", [chat, "-c", str(CORES)], room),
        ):
            serves(command, work)
            print(f"{what}: {CORES} cores, several clients, nothing found")
    finally:
        shutil.rmtree(folder)


if __name__ == "__main__":
    main()
