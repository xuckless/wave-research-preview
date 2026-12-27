#!/usr/bin/env python3
"""The package `https` against Go's crypto/tls and net/http, each as the server of the other, with TLS 1.2 and 1.3.

    python3 tests/https/https.py    after `cargo build`

The certificates are made here each time. Only 127.0.0.1 is used.
"""
import os, shutil, signal, socket, subprocess, sys, tempfile, threading

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path += [os.path.join(ROOT, "tools"), os.path.join(ROOT, "tests", "tls")]
import alarm, cache, go
from concurrent.futures import ThreadPoolExecutor
from tls import NOW, KEYS, certificates, openssl

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
HERE = os.path.dirname(os.path.abspath(__file__))
VERSIONS = ["12", "13"]
NAMES = {"12": "TLS 1.2", "13": "TLS 1.3"}


def ok(status, body, version, reused="false"):
    return f'{status} "{body}" {NAMES[version]} http/1.1 reused={reused} resumed=false'


# Go asks ours: what it does, and what it then says.
GO_ASKS = [
    ("get", lambda v: ok(200, "hello", v)),
    ("post", lambda v: ok(200, "100000 bytes, same true", v)),
    ("twice", lambda v: f"{ok(200, 'hello', v)}; {ok(200, 'hello', v, 'true')}; {ok(200, 'hello', v)}"),
    ("mistakes", lambda v: '; '.join(f'500 "500 Internal Server Error\\n"' for _ in range(4)) + '; 404 "nothing here\\n"; 200 "hello"'),
    ("large", lambda v: '200 "1048576 bytes, same false"'),
    ("many", lambda v: 'map[200 "hello":64]'),
    ("refused", lambda v: "HTTP/1.1 400 Bad Request; close_notify"),
    ("cut", lambda v: 'cut; 200 "hello"'),
    ("cut_reply", lambda v: 'cut; 200 "hello"'),
    ("no_tls", lambda v: 'HTTP in the answer: false; 200 "hello"'),
]
# These are about what the server does when a time is up, so they go to one that has little of it.
TIMED = [
    ("silent", "0 bytes; waited"),
    ("trickle", "waited"),
    ("idle", "close_notify; waited"),
]
# These take as long as the pause of `tls`, so they are asked once, beside all the others.
ONCE = [("forged", '200 "hello"; sealed here: HTTP/1.1 200 OK; other answers []')]
# In milliseconds: the little, and what keeps a hang from lasting, in seconds. No row depends on how fast the machine is.
LITTLE, PATIENCE = "5000", 600
# Certificate, roots, the name that Go asks for, and what it says of it. Ours hears that it was refused.
REFUSED = [("ec", "root", "example.org", "err another name"), ("ec", "other", "localhost", "err unknown root"),
           ("past", "root", "localhost", "err not valid now"), ("future", "root", "localhost", "err not valid now")]
# Ours asks Go: certificate, roots, path, body, and what it says.
WE_ASK = [
    ("ec", "root", "/", "", "200 5 hello"),
    ("rsa", "root", "/", "", "200 5 hello"),
    ("ec", "root", "/echo", "x" * 70_000, "200 70000 " + "x" * 20),
    ("ec", "root", "/pieces", "", "200 13 one two three"),
    ("ec", "root", "/whole", "", "200 9 all of it"),
    ("ec", "root", "/cut", "", "err the connection ended before the other side said so"),
    ("ec", "root", "/short", "", "err cut_short"),
    ("ec", "root", "/junk", "", "err what came is broken, or is no TLS"),
    ("elsewhere", "root", "/", "", "err the certificate is for another name"),
    ("ec", "other", "/", "", "err the certificate comes from nobody who is trusted"),
    ("past", "root", "/", "", "err the certificate has expired"),
    ("future", "root", "/", "", "err the certificate is not valid yet"),
]


class Server:
    """A server that says `port N` first, and ends with the test."""

    def __init__(self, command):
        self.errors = tempfile.TemporaryFile()
        self.process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=self.errors, text=True, preexec_fn=alarm.after(10 * PATIENCE))
        said = self.process.stdout.readline()
        assert said.startswith("port "), (command, said)
        self.port = said.split()[1]

    def wrote(self):
        self.errors.seek(0)
        return self.errors.read().decode(errors="replace")

    def ends(self):
        """What it said at the end, its exit code, and what a sanitizer found."""
        try:
            out = self.process.communicate(timeout=PATIENCE)[0]
        finally:
            self.process.kill()
        return out.strip(), self.process.returncode, [line for line in self.wrote().splitlines() if "Sanitizer" in line or "runtime error" in line]


def said(command):
    done = subprocess.run(command, capture_output=True, text=True, timeout=3 * PATIENCE)
    errors = [line for line in done.stderr.splitlines() if "Sanitizer" in line or "runtime error" in line]
    return done.stdout.strip() if not done.returncode and not errors else f"{done.returncode} {done.stdout} {done.stderr[-2000:]}"


def never_speaks():
    """A server that takes a connection and says nothing, until whoever came leaves."""
    listener = socket.create_server(("127.0.0.1", 0))
    listener.settimeout(PATIENCE)

    def waits():
        with listener, listener.accept()[0] as c:
            c.settimeout(PATIENCE)
            while c.recv(4096):
                pass

    threading.Thread(target=waits, daemon=True).start()
    return str(listener.getsockname()[1])


def main():
    if not go.GO:
        print("there is no Go here, so nothing was asked")
        return
    folder, wrong, count = tempfile.mkdtemp(prefix="wave_https_", dir=os.environ.get("TMPDIR")), [], 0
    at = lambda name: os.path.join(folder, name)

    def expect(what, found, right):
        nonlocal count
        count += 1
        if found != right:
            wrong.append(f"{what}: {found!r}, and not {right!r}")

    try:
        certificates(folder)
        with open(at("elsewhere.names"), "w") as f:
            f.write("subjectAltName=DNS:example.org\nbasicConstraints=critical,CA:FALSE\n")
        openssl("req", "-newkey", *KEYS["ec"], "-nodes", "-keyout", at("elsewhere.key"), "-out", at("request"), "-subj", "/CN=example.org")
        openssl("x509", "-req", "-in", at("request"), "-CA", at("root.pem"), "-CAkey", at("root.key"), "-extfile", at("elsewhere.names"), "-not_before", NOW[0], "-not_after", NOW[1], "-out", at("elsewhere.pem"))
        talks, peer = at("talks"), at("peer")
        subprocess.run([WAVE, "build", os.path.join(HERE, "main.wave"), "--sanitize", "-o", talks], check=True, timeout=1800)
        go.build(os.path.join(HERE, "peer.go"), peer, folder)

        def ours(chain, sessions="1000", cores="1", time=str(1000 * PATIENCE)):
            return Server([talks, "server", at(chain + ".pem"), at(chain + ".key"), time, sessions, cores])

        def asks(server, roots, name, version, what):
            return said([peer, "client", server.port, at(roots + ".pem"), name, version, what])

        for cores in ("1", "4"):
            server, hurried = ours("ec", cores=cores), ours("ec", cores=cores, time=LITTLE)
            with ThreadPoolExecutor(8) as beside:
                asked = [(f"{version} {what}", beside.submit(asks, server, "root", "localhost", version, what), right)
                         for version in VERSIONS for what, right in (ONCE if cores == "1" else [])]
                asked += [(f"{version} {what}", beside.submit(asks, hurried, "root", "localhost", version, what), right)
                          for version in VERSIONS for what, right in TIMED]
                for version in VERSIONS:
                    for what, right in GO_ASKS:
                        expect(f"Go asks on {cores} core(s), {version} {what}", asks(server, "root", "localhost", version, what), right(version))
                for what, found, right in asked:
                    expect(f"Go asks on {cores} core(s), {what}", found.result(), right)
            for each in (server, hurried):
                each.process.send_signal(signal.SIGTERM)
                expect(f"ours ends on {cores} core(s)", each.ends(), ("ended", 0, []))
        # One place alone: whoever is silent or broken gives it back.
        server = ours("rsa", sessions="1", time=LITTLE)
        for what, right in [("silent", "0 bytes; waited"), ("cut", 'cut; 200 "hello"'), ("trickle", "waited"), ("get", ok(200, "hello", "13"))]:
            expect(f"Go asks a server with one place, {what}", asks(server, "root", "localhost", "13", what), right)
        server.process.send_signal(signal.SIGTERM)
        expect("ours ends with one place", server.ends(), ("ended", 0, []))
        for version in VERSIONS:
            server = ours("ec")
            client = subprocess.Popen([peer, "client", server.port, at("root.pem"), "localhost", version, "last"], stdout=subprocess.PIPE, text=True, preexec_fn=alarm.after(PATIENCE))
            client.stdout.readline()
            assert server.process.stdout.readline() == "slow\n"
            server.process.send_signal(signal.SIGTERM)
            expect(f"Go hears the last reply, {version}", client.communicate(timeout=PATIENCE)[0].strip(), "HTTP/1.1 200 OK; close_notify; refused=true")
            expect(f"ours ends behind it, {version}", server.ends(), ("ended", 0, []))
        for chain, roots, name, right in REFUSED:
            server = ours(chain)
            for version in VERSIONS:
                expect(f"Go asks {version} {chain} {roots} {name}", asks(server, roots, name, version, "get"), right)
            server.process.send_signal(signal.SIGTERM)
            expect(f"ours ends after it refused {chain} {roots} {name}", server.ends(), ("ended", 0, []))
        for version in VERSIONS:
            for chain, roots, path, body, right in WE_ASK:
                server = Server([peer, "serve", at(chain + ".pem"), at(chain + ".key"), version])
                expect(f"ours asks {version} {chain} {roots} {path}", said([talks, "client", at(roots + ".pem"), str(1000 * PATIENCE), "POST" if body else "GET", f"https://localhost:{server.port}{path}", body]), right)
                server.process.kill()
                server.process.wait()
        for what, port, right in [("silent", never_speaks(), "err timed_out")]:
            expect(f"ours asks a {what} server", said([talks, "client", at("root.pem"), "1000", "GET", f"https://localhost:{port}/", ""]), right)
        print(f"{count} rows, {len(wrong)} wrong", *wrong[:30], sep="\n  ")
    finally:
        shutil.rmtree(folder)
    sys.exit(len(wrong) > 0)


if __name__ == "__main__":
    main()
