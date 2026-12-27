"""Forms that `curl` sends, and some by hand, are read by `mime`, and Go and Python read what `mime` makes. With single bytes
changed, `mime` finds the same as Go, or refuses the form.

  python3 tests/mime/forms.py          the forms below, some broken ones, and types alone, under the sanitizers
  python3 tests/mime/forms.py SECONDS  more broken ones, for so long

`cargo build` comes first. Without Go or `curl` the rest is done.
"""
import email, email.policy, http.server, os, random, shutil, struct, subprocess, sys, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
READ, MAKE, TYPE = 0, 1, 2
FORM = b"multipart/form-data; boundary="
B = b"----WebKitFormBoundary7MA4YWxk"


def part(disposition, data=b"", *more):
    return b"\r\n".join([b"Content-Disposition: form-data; " + disposition, *more, b"", data])


def form(*parts, boundary=B):
    return b"".join(b"--" + boundary + b"\r\n" + p + b"\r\n" for p in parts) + b"--" + boundary + b"--\r\n"


def told(*entries):
    return "ok" + "".join(f" {n.encode().hex()},{'-' if f is None else f.encode().hex()},{k.encode().hex()},{d.hex()}" for n, f, k, d in entries)


PLAIN = "text/plain"
ONE = part(b'name="a"', b"in a")
TOLD_ONE = ("a", None, PLAIN, b"in a")


def by_hand():
    """The type, the form, and what has to be said of it: all of it, or a part of why it is refused."""
    kind = FORM + B
    # As browsers send it, also a file that was not chosen.
    yield kind, form(ONE, part(b'name="f"; filename="\xc3\xa9 1.png"', b"\x89PNG\r\n\r\n--", b"Content-Type: image/png"), part(b'name="g"; filename=""', b"", b"Content-Type: application/octet-stream")), told(TOLD_ONE, ("f", "é 1.png", "image/png", b"\x89PNG\r\n\r\n--"), ("g", "", "application/octet-stream", b""))
    yield kind, form(), "ok"
    # What .NET sends: no quotes, and the name in two ways.
    yield b'multipart/form-data; boundary="' + B + b'"', form(b"Content-Type: text/plain; charset=utf-8\r\nContent-Disposition: form-data; name=a; filename=b.txt; filename*=utf-8''%C3%A9.txt\r\n\r\nx"), told(("a", "é.txt", PLAIN, b"x"))
    yield kind, form(part(b"name=\"a\"; filename*=UTF-8'en'%2e%2E%2fx%0A")), told(("a", "x_", PLAIN, b""))
    yield kind, form(part(b'name="a"; filename="q\\"\\\\r"; size=3', b"", b"X-Other: what", b"content-transfer-encoding: Binary")), told(("a", "r", PLAIN, b""))
    # No data at all, where one end of a line is both that of the head and that in front of the boundary.
    yield kind, b"--" + B + b'\r\nContent-Disposition: form-data; name="a"\r\n\r\n--' + B + b"--", told(("a", None, PLAIN, b""))
    yield kind, b"\r\n" + form(ONE) + b"\r\n \r\n", told(TOLD_ONE)
    yield kind, form(ONE).replace(B + b"\r", B + b" \t\r"), told(TOLD_ONE)
    yield kind, form(part(b'name="a"', b"\r\n--" + B[:-1] + b"\r\r\n\r--" + B)), told(("a", None, PLAIN, b"\r\n--" + B[:-1] + b"\r\r\n\r--" + B))
    # Names of files that lead elsewhere, or show something else than they are.
    for sent, safe in ((b"/etc/passwd", "passwd"), (b"../../x", "x"), (b"C:\\new\\x", "x"), (b"C:x", "x"), (b"..", ""), (b".", ""), (b"a/", ""), (b"a\\\\", ""), (b"x\xe2\x80\xaegpj.exe", "x_gpj.exe"), (b"a\tb", "a_b"), (b".htaccess", ".htaccess"), (b"%2e%2e%2fx", "%2e%2e%2fx")):
        yield kind, form(part(b'name="a"; filename="' + sent + b'"')), told(("a", safe, PLAIN, b""))
    for data in (b"", b"--", b"--" + B, b"--" + B + b"-", form(ONE)[:-4], form(ONE)[:-20], b"--" + B + b"\r\nContent-Disp", b"\r", b"\r\n"):
        yield kind, data, "ends too early"
    yield kind, form(ONE)[:-1], "ends too early"
    yield kind, form(ONE)[:-2] + b"\n", "something follows the end"
    yield kind, form(ONE) + b"x", "something follows the end"
    yield kind, form(ONE) + form(ONE), "something follows the end"
    for data in (b"x" * 99, b"before\r\n" + form(ONE), form(ONE, boundary=b"other"), b"\n" + form(ONE), b"\r\n\r\n" + form(ONE)):
        yield kind, data, "the boundary has to be here"
    yield kind, form(part(b'name="a"', b"x\r\n--" + B + b"y")), "its line goes on"
    yield kind, form(ONE).replace(b"\r\n", b"\n"), "its line goes on"
    yield kind, form(ONE).replace(B + b"\r", B + b"-\r"), "its line goes on"
    # Heads that two could read in two ways.
    for d in (b'name="a"; name="b"', b'name="a"; filename="b"; filename="c"', b'name="a"; NAME="a"'):
        yield kind, form(part(d)), "said already"
    yield kind, form(part(b'name="a"', b"", b'Content-Disposition: form-data; name="b"')), "said already"
    yield kind, form(part(b'name="a"', b"", b"Content-Type: a/b", b"content-type: a/c")), "said already"
    for d in (b"", b"filename=x", b"names=x"):
        yield kind, form(part(d)), "no field of a form with a name"
    yield kind, form(b"\r\nx"), "no field of a form with a name"
    yield kind, form(b"Content-Disposition: attachment; name=a\r\n\r\n"), "no field of a form with a name"
    yield kind, form(ONE).replace(B + b"\r", B + b" --\r", 1), "its line goes on"
    for d in (b"name=", b"; name=a", b'name="a', b"name a", b"name =a", b"name= a", b'name="a" filename="b"', b"name=\xc3\xa9", b"filename=a b; name=a", b"name=\"a\"; filename*=x", b"name=\"a\"; filename*=utf-8''%4"):
        yield kind, form(part(d)), "err byte"
    for d in (b"name=\"a\"; filename*0=x", b"name=b; name*=utf-8''a", b"name=a; filename*=latin1''a"):
        yield kind, form(part(d)), "is not supported"
    for line in (b" folded: x", b"X-A : x", b"no colon", b": x", b"X: a\0b", b"X: a\nb", b"X: a\rb"):
        yield kind, form(part(b"name=a", b"", line)), "no name, colon and value"
    yield kind, form(part(b"name=a", b"", b"X: \xff")), "no UTF-8"
    yield kind, form(part(b"name=a", b"", b"Content-Type: text")), "no type"
    yield kind, form(part(b"name=a", b"", b"Content-Transfer-Encoding: base64")), "is not supported"
    yield kind, form(part(b"name=a", b"", b"X: " + b"x" * 5000)), "more than 4096 bytes"
    yield kind, form(part(b"name=a", b"", *[b"X: x"] * 1000)), "more than 4096 bytes"
    yield kind, form(*[ONE] * 1001), "more than 1000 parts"
    for k in (b"multipart/form-data", FORM, FORM + b"x" * 71, FORM + b'"a "', FORM + b'"a\\"b"'):
        yield k, form(ONE), "err byte"
    for k in (b"multipart/mixed; boundary=a", b"application/x-www-form-urlencoded", FORM + b"a; boundary*=b"):
        yield k, form(ONE), "is not supported"


def types():
    """What a `Content-Type` can be, and whether it is one."""
    for good in (b"text/html", b" Text/HTML; Charset=UTF-8", b"a/b;c=d;e=\"f;\\\" g\"", b"a/b;", b"a/b ;c=d ", b'a/b; c=""', b"application/vnd.x+json;q=0.5", b"x/y; p=\"C:\\new\\f\""):
        yield good, True
    for bad in (b"", b"text", b"/html", b"text/", b"text/html/x", b"te xt/html", b"text/html,a/b", b"a/b; c", b"a/b; ; c=d", b"a/b;;", b"a/b; c=", b"a/b; =d", b"a/b; c=d=e", b"a/b; c=\"d", b"a/b; c=\"d\"e", b"a/b; c=1; c=1", b"a/b; c=1; C=2", b"a/b; c=\"1\n\"", b"a/b; c*0=1"):
        yield bad, False


def by_curl(folder):
    """What the `curl` of this machine sends to this program."""
    if not shutil.which("curl"):
        return
    sent = []

    class Keeper(http.server.BaseHTTPRequestHandler):
        def do_POST(self):
            sent.append((self.headers["Content-Type"].encode("latin-1"), self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(204)
            self.end_headers()

        def log_message(self, *_):
            pass

    data = bytes(range(256)) * 200 + b"\r\n--\r\n--------------------------"
    with open(f"{folder}/x y.png", "wb") as f:
        f.write(data)
    server = http.server.HTTPServer(("127.0.0.1", 0), Keeper)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    address = f"http://127.0.0.1:{server.server_port}/"
    fields = [(["a=one", f"b=@{folder}/x y.png"], [("a", None, PLAIN, b"one"), ("b", "x y.png", "image/png", data)]),
              ([f"b=@{folder}/x y.png;filename=../é.txt;type=text/x-this;headers=\"X-A: b\"", "c=", "é=ü"], [("b", "é.txt", "text/x-this", data), ("c", None, PLAIN, b""), ("é", None, PLAIN, "ü".encode())])]
    for options, wanted in fields:
        # No setting of whoever works here, and no `Expect`, for which the server above would have to answer twice.
        subprocess.run(["curl", "-q", "-s", "--noproxy", "*", "-H", "Expect:", *[a for o in options for a in ("-F", o)], address], check=True)
        yield *sent[-1], told(*wanted)
    server.shutdown()
    server.server_close()


def pack(cases):
    return b"".join(struct.pack("<BIII", what, size, len(kind), len(rest)) + kind + rest for what, size, kind, rest in cases)


def run(program, folder, cases):
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        f.write(pack(cases))
    ran = subprocess.run([program, path], capture_output=True, text=True)
    lines = ran.stdout.split("\n")[:-1]
    if ran.returncode or len(lines) != len(cases):
        return [], [f"it ended with {ran.returncode} after {len(lines)} of {len(cases)}: {ran.stderr[:2000]}"]
    return lines, []


def safe(name):
    """What `safe_name` does, for the signs that come here."""
    name = name[max(name.rfind("/"), name.rfind("\\")) + 1:]
    while len(name) >= 2 and name[1] == ":" and name[0].isascii() and name[0].isalpha():
        name = name[2:]
    return "" if name in (".", "..") else "".join("_" if ord(c) < 32 or 127 <= ord(c) <= 160 or ord(c) in (0xAD, 0x202E) else c for c in name)


def of_go(line):
    """The line of Go with the names made safe, or None if it holds what is no UTF-8."""
    try:
        parts = [e.split(",") for e in line.split()[1:]]
        return "ok" + "".join(f" {n},{f if f == '-' else safe(bytes.fromhex(f).decode()).encode().hex()},{k},{d}" for n, f, k, d in parts)
    except UnicodeDecodeError:
        return None


def broken(chance, sound):
    signs = [b"\r", b"\n", b"\r\n", b"-", b"--", b'"', b"\\", b";", b"=", b" ", b"\t", b"/", b":", b"*", b"'", b"%", b"\0", b"", b"name=b", b"filename=c", b"filename*=utf-8''%41", b"\r\n\r\n", B, b"\r\n--" + B, b"\r\nContent-Type: a/b", b"\xc3\xa9"]
    while True:
        kind, data, _ = chance.choice(sound)
        for _ in range(chance.choice([1, 1, 2, 3])):
            at = chance.randrange(len(data) + 1)
            data = data[:at] + chance.choice(signs + [bytes([chance.randrange(256)])]) + data[at + chance.choice([0, 1, 1, 2, 5]):]
        yield kind, data


def compare(program, go, folder, forms):
    """How many are taken, how many only by Go, and what is wrong. Cut into small parts it has to be the same."""
    sizes = [[1, 3, 17, 100][i % 4] for i in range(len(forms))]
    lines, wrong = run(program, folder, [(READ, len(d) + 1, k, d) for k, d in forms])
    again, also = run(program, folder, [(READ, n, k, d) for (k, d), n in zip(forms, sizes)])
    theirs, bad = run(go, folder, [(READ, 1, k, d) for k, d in forms]) if go else ([None] * len(forms), [])
    wrong += also + bad
    taken = stricter = 0
    for (kind, data), line, parts, other in zip(forms, lines, again, theirs):
        if line != parts:
            wrong.append(f"at once {line[:300]}, and in parts {parts[:300]}: {data[:900]}")
        ok = line.startswith("ok")
        taken += ok
        if go and ok and of_go(other) != line:
            wrong.append(f"Go finds {other[:300]}, here {line[:300]}: {data[:900]}")
        stricter += bool(go) and not ok and other.startswith("ok")
    return taken, stricter, wrong


def compare_making(program, go, folder):
    """What is made of these is read by Go and by Python."""
    whole = [("a", None, PLAIN, b"one"), ('q" \\ é', None, PLAIN, b""), ("f", 'é "1".png', "image/png", bytes(range(256)) * 9), ("f", "b", 'text/x; a="b c"', b"\r\n--a boundary:"), ("", "c", PLAIN, b"\r\n")]
    lines, wrong = run(program, folder, [(MAKE, 1, b"", told(*whole[:n])[3:].encode()) for n in range(1, 6)] + [(MAKE, 1, b"", told((n, f, k, b""))[3:].encode()) for n, f, k in (("a\nb", None, PLAIN), ("a", "", PLAIN), ("a", "b/c", PLAIN), ("a", "b\nc", PLAIN), ("a", "b", "text\r\nx:y/z"), ("a", "b", "text"))])
    if any(not line.startswith("err") for line in lines[5:]):
        wrong.append(f"what is no name is written: {lines[5:]}")
    kind = FORM + b'"a boundary:x"'
    for n, line in enumerate(lines[:5], 1):
        if line.startswith("err"):
            wrong.append(f"it is not made: {line}")
            continue
        data = bytes.fromhex(line)
        wanted = told(*[(a, f, k.split(";")[0], d) for a, f, k, d in whole[:n]])
        for by in filter(None, (program, go)):
            said, bad = run(by, folder, [(READ, 5, kind, data)])
            wrong += bad + [f"{os.path.basename(by)} finds {s[:300]}, not {wanted[:300]}" for s in said if s != wanted]
        read = email.message_from_bytes(b"Content-Type: " + kind + b"\r\n\r\n" + data, policy=email.policy.HTTP).get_payload()
        if [p.get_payload(decode=True) for p in read] != [d for *_, d in whole[:n]]:
            wrong.append(f"Python finds other data in {data[:300]}")
    return wrong


def compare_types(program, go, folder):
    kinds = list(types())
    lines, wrong = run(program, folder, [(TYPE, 1, k, b"") for k, _ in kinds])
    theirs, bad = run(go, folder, [(TYPE, 1, k, b"") for k, _ in kinds]) if go else (lines, [])
    wrong += bad
    for (kind, good), line, other in zip(kinds, lines, theirs):
        here = " ".join(line.split()[:2] + sorted(line.split()[2:]))
        if line.startswith("ok") != good or good and here != other:
            wrong.append(f"{kind}: here {line}, in Go {other}")
    return wrong


def memory(program, folder):
    """How many MB it takes for what never ends: a line of a head, blanks behind a boundary, and data that looks like one."""
    start = b"--" + B
    cases = [(READ, 1000, FORM + B, start + b"\r\nX: " + b"x" * 10**7), (READ, 1000, FORM + B, start + b" " * 10**7), (READ, 1000, FORM + B, start + b"\r\n" + ONE + (b"\r\n--" + B[:-1]) * (10**7 // len(B)))]
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        f.write(pack(cases))
    begin = time.time()
    ran = subprocess.Popen([program, path], stdout=subprocess.DEVNULL)
    _, status, used = os.wait4(ran.pid, 0)
    assert status == 0
    return used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10), time.time() - begin


def build(folder):
    program, plain, source = os.path.join(folder, "wave"), os.path.join(folder, "plain"), os.path.join(HERE, "form.wave")
    subprocess.run([WAVE, "build", "--sanitize", source, "-o", program], check=True)
    subprocess.run([WAVE, "build", source, "-o", plain], check=True)
    if not shutil.which("go"):
        return program, plain, None
    go = os.path.join(folder, "go")
    env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
    subprocess.run([shutil.which("go"), "build", "-p", "1", "-o", go, os.path.join(HERE, "form.go")], check=True, env=env, cwd=folder)
    return program, plain, go


def main(seconds):
    with tempfile.TemporaryDirectory(prefix="mime_") as folder:
        program, plain, go = build(folder)
        cases = list(by_hand()) + list(by_curl(folder))
        lines, wrong = run(program, folder, [(READ, 64, k, d) for k, d, _ in cases])
        wrong += [f"not {w[:300]}, but {line[:300]}: {k} {d[:600]}" for (k, d, w), line in zip(cases, lines) if not (line == w if w.startswith("ok") else line.startswith("err") and w in line)]
        sound = [c for c in cases if c[2].startswith("ok")]
        wrong += compare(program, go, folder, [(k, d) for k, d, _ in cases])[2]
        wrong += compare_making(program, go, folder) + compare_types(program, go, folder)
        size, took = memory(plain, folder)
        # Three times 10 MB in one file, and the answer of the last as hex.
        if size > 200 or took > 600:
            wrong.append(f"{size:.0f} MB and {took:.1f} s for what never ends")
        seed = random.randrange(10**9) if seconds else 0
        more, count, taken, stricter, end = broken(random.Random(seed), [c for c in sound if len(c[1]) < 5000]), 0, 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            some = [next(more) for _ in range(6000)]
            also, only, wrong = compare(program, go, folder, some)
            count, taken, stricter = count + len(some), taken + also, stricter + only
        # Without these the numbers above would say nothing.
        if not wrong and not count / 40 < taken < count * 0.9:
            wrong = ["too many were taken or refused"]
        print(f"{len(cases)} forms by hand and by curl, and {count} broken ones from seed {seed}: {taken} are taken, and {stricter} by Go only. {size:.0f} MB at most. {len(wrong)} wrong" + ("" if go else "; there is no Go here, so nothing was compared with it"), *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(float(sys.argv[1]) if sys.argv[1:] else 0))
