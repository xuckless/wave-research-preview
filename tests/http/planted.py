#!/usr/bin/env python3
"""A mistake put into what reads the bytes of strangers, of HTTP and of WebSocket frames, in a copy of the library: whoever's bytes run into it hears a `500` or is
closed, and all others go on.

    python3 tests/http/planted.py    after `cargo build`
"""
import os, re, socket, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path += [os.path.join(ROOT, "tools")]
import alarm, cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
# What keeps a hang from lasting. Nothing here depends on how fast the machine is.
PATIENCE = 600
# The modules of the library that are copied, and what the copies are called.
COPIES = {"http": "web", "websocket": "socks"}
# What is put in front of a line of one of them.
PLANTS = [
    ("http", "    let colon = try colon_in(line)\n    let at = len(r.raw)\n", "    assert line[0] != 'Z'\n"),
    ("websocket", "    s.at += head + size\n", "    assert size == 0 or payload[0] != 'Z'\n"),
]
MAIN = """import net
import socks
import term
import web

fn page(m: web.message, _s: i64) -> web.reply needs { alloc } {
    assert web.path(m.head) != "/trap"
    if web.path(m.head) == "/chat" { socks.accept(m.head) } else { web.text(200, web.path(m.head)) }
}

fn echo(ask: mut fn(vec[socks.message]) -> option[socks.message] needs { suspend, alloc }, _s: i64) -> vec[socks.message] needs { suspend, alloc } {
    var out: vec[socks.message] = []
    while true {
        let m = match await ask(out) { some(m) => m, none => break }
        out = [move m]
    }
    []
}

pub fn main() needs { suspend, par, io, alloc } {
    let l = await net.listen("127.0.0.1:0") catch _ { return }
    term.print("{net.port(l)}")
    var most = web.server_defaults()
    // Who waits beside the others is not closed for that, however slow the others are.
    most.idle = sec(600)
    await socks.serve(move l, most, socks.defaults(), 0, page, echo) catch _ { }
}
"""


def asked(path="/", method="GET", fields=""):
    return f"{method} {path} HTTP/1.1\r\nHost: a\r\n{fields}\r\n".encode()


PLANTED = asked(fields="Zap: 1\r\n")
# What one client sends in its turns, the statuses that it hears before it is closed, and how the last of them ends.
ROWS = [
    ("a field that the reader trips over", [PLANTED], [500], b"500 Internal Server Error\n"),
    ("behind a request that came with it", [asked() + PLANTED], [200, 500], b"500 Internal Server Error\n"),
    ("after one that was answered", [asked(), PLANTED], [200, 500], b"500 Internal Server Error\n"),
    ("in the answer to `HEAD`, which has no body", [asked("/trap", "HEAD")], [500], b"\r\n\r\n"),
]


def framed(words, mask=b"\x07\x63\xc8\x01"):
    """A frame of text as a client sends it, shorter than 126 bytes."""
    return bytes([0x81, 0x80 | len(words)]) + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(words))


def echoed(words):
    return bytes([0x81, len(words)]) + words


# The close frame with 1011, which says that the server made a mistake.
BROKE = b"\x88\x02\x03\xf3"
# What a client of a WebSocket sends at once, and all that it then hears.
FRAMES = [
    ("a message that the reader of frames trips over", framed(b"Zap"), BROKE),
    ("behind a message that came with it", framed(b"hi") + framed(b"Zap"), echoed(b"hi") + BROKE),
]


def switched(port):
    c = dial(port)
    c.sendall(asked("/chat", fields="Upgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"))
    got = b""
    while not got.endswith(b"\r\n\r\n"):
        more = c.recv(1)
        assert more, got
        got += more
    assert got.startswith(b"HTTP/1.1 101"), got
    return c


def reads(c, n):
    got = b""
    while len(got) < n:
        more = c.recv(n - len(got))
        if not more:
            break
        got += more
    return got


def copies(folder):
    for module, name in COPIES.items():
        with open(os.path.join(ROOT, "src", "std", module + ".wave")) as f:
            text = f.read()
        for where, anchor, planted in PLANTS:
            if where == module:
                assert text.count(anchor) == 1, f"{module} has not one line to plant in front of: {anchor!r}"
                text = text.replace(anchor, planted + anchor)
        for other, renamed in COPIES.items():
            text = re.sub(rf"^import {other}$", f"import {renamed}", text, flags=re.M)
            text = re.sub(rf"\b{other}\.(?=[a-z_])", f"{renamed}.", text)
        # A type of the library that another module is in the name of needs no module in front, and one of a copy does.
        if module != "http":
            text = re.sub(r"(?<![\w.])http_err\b", "web.http_err", text)
        with open(os.path.join(folder, name + ".wave"), "w") as f:
            f.write(text)
    with open(os.path.join(folder, "main.wave"), "w") as f:
        f.write(MAIN)


def dial(port):
    return socket.create_connection(("127.0.0.1", port), timeout=PATIENCE)


def reply(c):
    """One reply that does not end the connection."""
    got = b""
    while b"\r\n\r\n" not in got or len(got.partition(b"\r\n\r\n")[2]) < int(re.search(rb"Content-Length: (\d+)", got)[1]):
        more = c.recv(4096)
        assert more, got
        got += more
    return got


def rest(c):
    got = b""
    while more := c.recv(4096):
        got += more
    return got


def main():
    folder, wrong = tempfile.mkdtemp(prefix="wave_planted_", dir=os.environ.get("TMPDIR")), []
    copies(folder)
    program = os.path.join(folder, "server")
    subprocess.run([WAVE, "build", os.path.join(folder, "main.wave"), "--sanitize", "-o", program], check=True, timeout=1800)
    with open(os.path.join(folder, "errors"), "w+") as errors:
        server = subprocess.Popen([program], stdout=subprocess.PIPE, stderr=errors, text=True, preexec_fn=alarm.after(10 * PATIENCE))
        try:
            port = int(server.stdout.readline())
            bystander = dial(port)

            def goes_on(after):
                bystander.sendall(asked("/still"))
                if not reply(bystander).startswith(b"HTTP/1.1 200"):
                    wrong.append(f"{after}: the one beside it was not answered")

            goes_on("at the start")
            for name, turns, statuses, end in ROWS:
                with dial(port) as c:
                    got = b""
                    for turn in turns[:-1]:
                        c.sendall(turn)
                        got += reply(c)
                    c.sendall(turns[-1])
                    got += rest(c)
                heard = [int(s) for s in re.findall(rb"HTTP/1\.1 (\d+)", got)]
                if heard != statuses or not got.endswith(end):
                    wrong.append(f"{name}: heard {got!r}")
                goes_on(name)
            talking = switched(port)

            def talks_on(after):
                talking.sendall(framed(b"still"))
                if reads(talking, 7) != echoed(b"still"):
                    wrong.append(f"{after}: the one beside it was not echoed")

            talks_on("at the start")
            for name, sent, expected in FRAMES:
                with switched(port) as c:
                    c.sendall(sent)
                    got = reads(c, len(expected))
                if got != expected:
                    wrong.append(f"{name}: heard {got!r}")
                talks_on(name)
                goes_on(name)
            talking.close()
            bystander.close()
            errors.seek(0)
            traps = errors.read().count("trap:")
            if server.poll() is not None or traps != len(ROWS + FRAMES):
                wrong.append(f"the server ended with {server.poll()}, after {traps} traps for {len(ROWS + FRAMES)} rows")
        finally:
            server.kill()
            server.wait()
    print(f"{len(ROWS + FRAMES)} rows, {len(wrong)} wrong")
    for line in wrong:
        print(" ", line)
    sys.exit(bool(wrong))


main()
