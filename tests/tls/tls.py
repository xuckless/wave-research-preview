#!/usr/bin/env python3
"""The package `tls` beside the tool `openssl`, as client and as server, with TLS 1.2 and 1.3, and in one program with the OpenSSL
of the system. What must not go well has to fail for both of them.

    python3 tests/tls/tls.py    after `cargo build`

The certificates are made here each time. Only 127.0.0.1 is used.
"""
import ctypes.util, glob, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import alarm, cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
PATIENCE = 30
VERSIONS = {"-tls1_2": 0x303, "-tls1_3": 0x304}
KEYS = {"ec": ["ec", "-pkeyopt", "ec_paramgen_curve:P-256"], "rsa": ["rsa:2048"]}
# macOS has this one, which is no file, and wants its number to be named.
OF_THE_SYSTEM = "/usr/lib/libssl.48.dylib" if sys.platform == "darwin" else ctypes.util.find_library("ssl")
PAST, NOW, FUTURE = ("20200101000000Z", "20210101000000Z"), ("20200101000000Z", "21200101000000Z"), ("21190101000000Z", "21200101000000Z")
# Chain, roots, the name that is asked for, what ours says of it as a client, what `openssl` says of it as one, and what the
# server hears of that.
CASES = [
    ("ec", "root", "localhost", None, None, None),
    ("rsa", "root", "localhost", None, None, None),
    ("ec", "root", "example.org", "the certificate is for another name", "hostname mismatch", "certificate"),
    ("ec", "other", "localhost", "the certificate comes from nobody who is trusted", "unable to get local issuer certificate", "does not trust"),
    ("past", "root", "localhost", "the certificate has expired", "certificate has expired", "has expired"),
    ("future", "root", "localhost", "the certificate is not valid yet", "certificate is not yet valid", "certificate"),
]
# What each side speaks, and what they agree on.
PROTOCOLS = [("h2,http/1.1", "http/1.1", "http/1.1"), ("http/1.1", "h2,http/1.1", "http/1.1"), ("http/1.1", "", ""), ("", "http/1.1", "")]


def openssl(*args):
    done = subprocess.run(["openssl", *args], capture_output=True, text=True, timeout=PATIENCE)
    assert done.returncode == 0, done.stderr


def certificates(folder):
    at = lambda name: os.path.join(folder, name)
    for root in ("root", "other"):
        openssl("req", "-x509", "-newkey", *KEYS["ec"], "-nodes", "-keyout", at(root + ".key"), "-out", at(root + ".pem"), "-subj", f"/CN={root}", "-days", "30",
                "-addext", "keyUsage=critical,keyCertSign")
    with open(at("names"), "w") as f:
        f.write("subjectAltName=DNS:localhost\nbasicConstraints=critical,CA:FALSE\n")
    for name, key, (begin, end) in (("ec", "ec", NOW), ("rsa", "rsa", NOW), ("past", "ec", PAST), ("future", "ec", FUTURE)):
        openssl("req", "-newkey", *KEYS[key], "-nodes", "-keyout", at(name + ".key"), "-out", at("request"), "-subj", "/CN=localhost")
        openssl("x509", "-req", "-in", at("request"), "-CA", at("root.pem"), "-CAkey", at("root.key"), "-extfile", at("names"), "-not_before", begin, "-not_after", end, "-out", at(name + ".pem"))


def ours_asks(talks, at, version, case, asks="", speaks=""):
    chain, roots, name, *_ = case
    server = subprocess.Popen(["openssl", "s_server", "-accept", "127.0.0.1:0", "-naccept", "1", "-cert", at(chain + ".pem"), "-key", at(chain + ".key"), version, "-rev",
                               *(["-alpn", speaks] if speaks else [])], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, preexec_fn=alarm.after(10 * PATIENCE))
    try:
        while not (port := re.search(r"^ACCEPT .*:(\d+)$", line := server.stdout.readline(), re.M)):
            assert line, "openssl does not serve"
        done = subprocess.run([talks, "client", port[1], name, at(roots + ".pem"), asks], capture_output=True, text=True, timeout=PATIENCE)
        assert not done.returncode and not done.stderr, done
        return done.stdout.strip(), server.communicate(timeout=PATIENCE)[0]
    finally:
        server.kill()
        server.wait()


def ours_serves(talks, at, version, case, asks="", speaks="", more=()):
    chain, roots, name, *_ = case
    server = subprocess.Popen([talks, "server", at(chain + ".pem"), at(chain + ".key"), speaks, "1"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=alarm.after(10 * PATIENCE))
    try:
        port = server.stdout.readline().removeprefix("port ").strip()
        client = subprocess.Popen(["openssl", "s_client", "-connect", f"127.0.0.1:{port}", "-servername", name, "-verify_hostname", name, "-CAfile", at(roots + ".pem"), "-verify_return_error", version, "-quiet", "-no_ign_eof",
                                   *(["-alpn", asks] if asks else []), *more], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=alarm.after(10 * PATIENCE))
        try:
            back = ""
            try:
                client.stdin.write("a line of text\n")
                client.stdin.flush()
                back = client.stdout.readline()
                client.stdin.close()
            except BrokenPipeError:
                pass  # it had refused before that
            client.stdin = None
            said = client.communicate(timeout=PATIENCE)[1]
            out, err = server.communicate(timeout=PATIENCE)
            assert not server.returncode and not err, (server.returncode, err)
            return out.strip(), back.strip() or said
        finally:
            client.kill()
            client.wait()
    finally:
        server.kill()
        server.wait()


def main():
    folder, wrong, count = tempfile.mkdtemp(prefix="wave_tls_", dir=os.environ.get("TMPDIR")), [], 0
    at = lambda name: os.path.join(folder, name)
    talks = at("talks")

    def expect(what, found, right):
        nonlocal count
        count += 1
        if not right:
            wrong.append(f"{what}: {found}")

    try:
        certificates(folder)
        subprocess.run([WAVE, "build", os.path.join(ROOT, "tests", "tls", "main.wave"), "--sanitize", "-o", talks], check=True, timeout=300)
        for version in VERSIONS:
            for case in CASES:
                *what, ours, theirs, heard = case
                said, _ = ours_asks(talks, at, version, case)
                expect(f"ours asks {version} {what}", said, said == (f"err {ours}" if ours else "ok <> txet fo enil a"))
                told, said = ours_serves(talks, at, version, case)
                expect(f"ours serves {version} {what}", (told, said), told == "ok <> a line of text" and said == "a line of text" if not theirs else theirs in said and heard in told and told.startswith("err "))
            for asks, speaks, both in PROTOCOLS:
                said, _ = ours_asks(talks, at, version, CASES[0], asks, speaks)
                expect(f"ours asks {version} {asks!r} of {speaks!r}", said, said.startswith(f"ok <{both}> "))
                told, _ = ours_serves(talks, at, version, CASES[0], asks, speaks)
                expect(f"ours serves {version} {speaks!r} to {asks!r}", told, told.startswith(f"ok <{both}> "))
        for old in ("-tls1", "-tls1_1"):
            # The tool has them, but does not use them by itself.
            told, said = ours_serves(talks, at, old, CASES[0], more=["-cipher", "ALL:@SECLEVEL=0"])
            expect(f"ours serves {old}", (told, said), told == "err the two sides have no version or cipher in common" and "alert protocol version" in said)
        said, _ = ours_asks(talks, lambda name: "system" if name == "root.pem" else at(name), "-tls1_3", CASES[0])
        expect("ours asks with the roots of the system", said, said == f"err {CASES[3][3]}")
        # Each OpenSSL that is here, in one program with ours.
        libraries = sorted({*map(os.path.realpath, glob.glob("/opt/homebrew/opt/openssl*/lib/libssl.dylib")), OF_THE_SYSTEM} - {None})
        for library in libraries:
            for version in VERSIONS.values():
                done = subprocess.run([talks, "beside", library, at("root.pem"), at("ec.pem"), at("ec.key"), str(version)], capture_output=True, text=True, timeout=PATIENCE)
                expect(f"{library} {version:#x} in one program", done, (done.returncode, done.stdout, done.stderr) == (0, "client hello true\nserver hello true\n", ""))
        print(f"{count} rows, {len(wrong)} wrong, {len(libraries)} OpenSSL in one program with ours", *wrong[:20], sep="\n  ")
    finally:
        shutil.rmtree(folder)
    sys.exit(len(wrong) > 0)


if __name__ == "__main__":
    main()
