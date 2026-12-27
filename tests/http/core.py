"""The core of `http` beside Go's net/http: what each reads and writes, broken messages, and how much memory a stranger can make it take.

  python3 tests/http/core.py [CASES] [SEED]       3000 if it is not said
  python3 tests/http/core.py minutes N [SEED]     new cases for so long

The program is built with the sanitizers, and reads each message as a whole, byte by byte, and cut in two at each place.
`cargo build` comes first. Nothing is fetched for Go, and what it builds is kept in target/go. Without a Go the rest is done.
"""
import collections, json, os, random, resource, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import alarm, cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
# What Go accepts and we refuse. Whatever is not here has to be accepted by both, or refused by both.
STRICTER = {
    "bad_line_end": "Go takes a line feed alone for the end of a line, and other programs do not",
    "bad_host": "Go leaves it to its server whether a request has one host, and takes another one than in the target",
    "two_lengths": "Go takes two that agree, and the next program may take the other one",
    "length_and_coding": "Go passes over the length, and the next program may go by it",
    "bad_length": "Go takes `Content-Length: 5, 5`, and an empty one in a reply",
    "bad_field": "Go takes a line that goes on from the one before",
    "bad_target": "Go takes a target that is only a name with `http:` in front, or a `#` or, in the path, a `\\`",
    "bad_chunk": "Go takes blanks behind the size of a chunk, and longer extensions",
    "bad_start": "Go takes other methods and words",
    "not_text": "Go hands on what is no UTF-8",
    "not_built": "Go gives `CONNECT`, another protocol and codings that it does not know to the program",
    "line_too_long": "a limit", "head_too_large": "a limit", "body_too_large": "a limit",
}

POST = "POST /a HTTP/1.1\r\nHost: a\r\n"
CHUNKS = POST + "Transfer-Encoding: chunked\r\n\r\n"
REQUESTS = [
    "GET / HTTP/1.1\r\nHost: a.b:80\r\n\r\n", "GET /a/%41?b=c&d HTTP/1.1\r\nHost: a\r\nAccept: */*\r\nA:  b c\t \r\nCookie: x=1; y=2\r\nCookie: z\r\n\r\n",
    "GET /[a]?b={c|d}^\\e HTTP/1.1\r\nHost: a\r\n\r\n", "GET /a#b HTTP/1.1\r\nHost: a\r\n\r\n", "GET /a\\b HTTP/1.1\r\nHost: a\r\n\r\n", "GET http://a/b?c HTTP/1.1\r\nHost: a\r\n\r\n", "OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n", "GET / HTTP/1.0\r\n\r\n", "HEAD / HTTP/1.1\r\nHost: [::1]:8080\r\nConnection: x, Close\r\n\r\n",
    POST + "Content-Length: 5\r\n\r\nh\r\n\ti", POST + "Expect: 100-continue\r\nContent-Length: 0\r\n\r\n", "\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n",
    CHUNKS + "5\r\nhello\r\nA;x=\"y\"\r\n0123456789\r\n0\r\n\r\n", CHUNKS + "0005\r\nhello\r\n0\r\nX-Sum: 1\r\n\r\n", CHUNKS + "0\r\n\r\n",
    # Known for smuggling: https://portswigger.net/web-security/request-smuggling and RFC 9112, 11.2.
    POST + "Content-Length: 5\r\nContent-Length: 5\r\n\r\nhello", POST + "Content-Length: 5\r\nContent-Length: 6\r\n\r\nhello", POST + "Content-Length: 5, 5\r\n\r\nhello",
    POST + "Content-Length: 6\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nG", POST + "Transfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n0\r\n\r\n",
    POST + "Transfer-Encoding : chunked\r\n\r\n0\r\n\r\n", POST + " Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n", POST + "Transfer-Encoding:\x0bchunked\r\n\r\n0\r\n\r\n",
    POST + "Transfer-Encoding: xchunked\r\n\r\n0\r\n\r\n", POST + "Transfer-Encoding: identity, chunked\r\n\r\n0\r\n\r\n", POST + "Transfer-Encoding: chunked\r\nTransfer-Encoding: x\r\n\r\n0\r\n\r\n",
    POST + "Transfer-Encoding\r\n: chunked\r\n\r\n0\r\n\r\n", POST + "X: y\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", POST + "X: y\rTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
    POST + "Content-Length: +5\r\n\r\nhello", POST + "Content-Length: 0x5\r\n\r\nhello", POST + "Content-Length: 5 5\r\n\r\nhello", POST + "Content-Length:\r\n\r\n", POST + "Content_Length: 5\r\n\r\n",
    CHUNKS + "5 \r\nhello\r\n0\r\n\r\n", CHUNKS + "5\nhello\r\n0\r\n\r\n", CHUNKS + "5;a\nb\r\nhello\r\n0\r\n\r\n", CHUNKS + "0x5\r\nhello\r\n0\r\n\r\n", CHUNKS + "5\r\nhelloX0\r\n\r\n", CHUNKS + "5\r\nhello\n0\r\n\r\n",
    CHUNKS + "10000000000000005\r\nhello\r\n0\r\n\r\n", CHUNKS + "-1\r\n\r\n", CHUNKS + "0\r\nA : b\r\n\r\n", CHUNKS + "0\r\n\n",
    POST + "Host: b\r\n\r\n", "GET http://b/ HTTP/1.1\r\nHost: a\r\n\r\n", "GET / HTTP/1.1\r\n\r\n", "GET / HTTP/1.1\r\nHost: a/b\r\n\r\n", "GET / HTTP/1.1\r\nHost: a, b\r\n\r\n",
    "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\n\r\n", "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nA: \xff\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\nA: \0\r\n\r\n",
]
REPLIES = [
    ("GET", "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi"), ("HEAD", "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n"), ("GET", "HTTP/1.1 200\r\n\r\nall of it"), ("GET", "HTTP/1.0 200 OK\r\n\r\nall\r\n"),
    ("GET", "HTTP/1.1 304 Not Modified\r\nContent-Length: 9\r\n\r\n"), ("POST", "HTTP/1.1 204 No Content\r\n\r\n"), ("GET", "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n"),
    ("GET", "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nSet-Cookie: a\r\nset-cookie: b\r\n\r\n2\r\nhi\r\n0\r\n\r\n"), ("GET", "HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\n\r\n"),
    ("GET", "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nhi"), ("GET", "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\n"),
    ("GET", "HTTP/2.0 200 OK\r\n\r\n"), ("GET", "HTTP/1.1 20 OK\r\n\r\n"), ("GET", "HTTP/1.1 99999 OK\r\n\r\n"), ("GET", "ICY 200 OK\r\n\r\n"), ("GET", "HTTP/1.1 302 Found\r\nLocation: /b\r\nConnection: close\r\n\r\n"),
]
PIECES = ["\r\n", "\r", "\n", " ", "\t", ":", "\0", "\xff", ",", "0", "1", "9", "/", "?", "*", "#", "\\", "|", "{", "Content-Length: 3\r\n", "Host: a\r\n", "\r\n\r\n", "HTTP/1.1", "HTTP/1.0", "Transfer-Encoding: chunked\r\n", "Connection: close\r\n", "GET ", ";a=b", "3\r\nabc\r\n", "a" * 300, "http://", "\x7f", "\xc3\xa9"]


def broken():
    if random.random() < 0.6:
        kind, data = "requests", "".join(random.choices(REQUESTS, k=random.randint(1, 3)))
    else:
        kind, data = random.choice(REPLIES)
    for _ in range(random.choice([0, 1, 1, 1, 2, 3, 6])):
        at = random.randrange(len(data) + 1)
        data = data[:at] + random.choice([*PIECES, ""]) + data[at + random.choice([0, 0, 1, 2, 10]):]
    return kind, data.encode("latin-1")


def exchange():
    """A message that both have to write so that both read it."""
    text = lambda letters, most: "".join(random.choices(letters, k=random.randint(1, most)))
    parts = [text("ab\r\n0é", 40) * random.choice([1, 1, 1, 500]) for _ in range(random.randint(0, 3))]
    size = random.choice(["exactly", "chunks"]) if parts else "nothing"
    status = random.choice([0, 0, 200, 201, 301, 404, 503])
    names = random.sample(["Accept", "X-One", "x-two", "Cookie", "Etag", "Content-Type", "a!#$%&'*+-.^_`|~9"], random.randint(0, 4))
    return {"method": random.choice(["GET", "PUT", "POST", "DELETE", "HEAD"] if status else ["PUT", "POST", "PATCH"] if parts else ["GET", "HEAD", "DELETE", "POST"]), "target": "/" + random.choice("ab") + text("ab/", 4) + random.choice(["", "?a=b&c"]),
            "status": status, "fields": [{"name": n, "value": text("abc=;,\"/", 9) + random.choice(["", " z", "é"])} for n in names], "size": size, "parts": parts}


def run(program, how, folder, lines):
    asked = os.path.join(folder, "asked")
    with open(asked, "w") as f:
        f.writelines(line + "\n" for line in lines)
    ran = subprocess.run([program, how, asked], capture_output=True, timeout=600)
    out = ran.stdout.decode().split("\n")[:-1]
    if ran.returncode or ran.stderr or len(out) != len(lines):
        sys.exit(f"{program} {how} ended with {ran.returncode} after {len(out)} of {len(lines)}, at {lines[min(len(out), len(lines) - 1)][:500]}: {ran.stderr.decode()[-3000:]}")
    return out


def compared(cases, ours, theirs, stricter):
    """What is wrong. `stricter` counts why we refuse what Go accepts."""
    wrong = []
    for case, a, b in zip(cases, ours, theirs):
        (*a, end), (*b, other_end) = a.split("|"), b.split("|")
        if "differs" in end:
            wrong.append((case, end))
        elif a != b[:len(a)]:
            wrong.append((case, a + [end], b + [other_end]))
        # Go found a whole message where we stopped.
        elif end != "over" and len(b) > len(a):
            stricter[end] += 1
            if end not in STRICTER:
                wrong.append((case, end, b))
        elif end == "over" and (len(b) > len(a) or other_end != "over"):
            wrong.append((case, end, b, other_end))
    return wrong


def floods(program):
    """The most memory, in MiB, that a reader takes while so much comes that no end of it is in sight."""
    out = {}
    # Linux counts what this process had when it made the other one.
    before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1 << 10) if sys.platform == "linux" else 0
    for kind, ends in {"requests": "took true false", "body": "took true true", "large chunks": "took true true", "chunks": "took true true", "line": "line_too_long", "fields": "head_too_large",
                       "names": "head_too_large", "value": "head_too_large", "trailers": "head_too_large", "extension": "bad_chunk", "extensions": "bad_chunk"}.items():
        for much in (1, 512):
            said = subprocess.Popen([program, "flood", kind, str(much)], stdout=subprocess.PIPE, preexec_fn=alarm.after(600))
            text = said.stdout.read().decode().strip()
            _, status, used = os.wait4(said.pid, 0)
            said.returncode = status
            assert status == 0 and (text == ends or much == 1), (kind, status, text)
            out[kind, much] = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10), text
    print("; ".join(f"{kind}: {out[kind, 1][0]:.1f} and {out[kind, 512][0]:.1f} MiB after 1 and 512 ({out[kind, 512][1]})" for kind, much in out if much == 1))
    return [f"{kind} takes more the more comes" for kind, much in out if much == 1 and out[kind, 512][0] > out[kind, 1][0] + 1 or out[kind, much][0] > max(8, before + 1)]


def one_round(program, go, folder, count, stricter):
    cases = [("requests", r.encode("latin-1")) for r in REQUESTS] + [(m, r.encode("latin-1")) for m, r in REPLIES] + [broken() for _ in range(count)]
    lines = [f"{kind} {data.hex()}" for kind, data in cases]
    ours = run(program, "read", folder, lines)
    if not go:
        return [(c, a) for c, a in zip(cases, ours) if "differs" in a]
    wrong = compared(cases, ours, run(go, "read", folder, lines), stricter)
    said = [exchange() for _ in range(count // 4)]
    kinds = [c["method"] if c["status"] else "requests" for c in said]
    # Each reads what the other one wrote, and both find what was meant.
    for writer, reader in ((program, go), (go, program), (program, program)):
        written = run(writer, "write", folder, [json.dumps(c) for c in said])
        found = run(reader, "read", folder, [f"{kind} {data}" for kind, data in zip(kinds, written)])
        for case, data, got in zip(said, written, found):
            body = "" if case["method"] == "HEAD" and case["status"] else "".join(case["parts"]).encode().hex()
            message, _, end = got.partition("|")
            first, *_, fields, had = message.split(" ") if message.count(" ") == 4 else ("", "", "")
            fields = {tuple(bytes.fromhex(x).decode() for x in f.split("=")) for f in fields.split(",") if f}
            meant = {(f["name"].lower(), f["value"]) for f in case["fields"]}
            start = str(case["status"]) if case["status"] else f"{case['method']} {case['target']} "
            if end != "over" or had != body or not bytes.fromhex(first).decode().startswith(start) or not meant <= fields or {n for n, _ in fields - meant} - {"content-length", "connection"}:
                wrong.append((case, bytes.fromhex(data), got))
    return wrong


def main():
    minutes = sys.argv[1:2] == ["minutes"]
    given = [int(a) for a in sys.argv[1 + minutes:]]
    count, seed = given + [3000, 1][len(given):]
    random.seed(seed)
    with tempfile.TemporaryDirectory(prefix="wave_core_") as folder:
        program, plain, go = os.path.join(folder, "wave"), os.path.join(folder, "plain"), shutil.which("go") and os.path.join(folder, "go")
        source = os.path.join(HERE, "core.wave")
        subprocess.run([WAVE, "build", source, "--sanitize", "-o", program], check=True)
        subprocess.run([WAVE, "build", source, "-o", plain], check=True)
        if go:
            env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
            subprocess.run([shutil.which("go"), "build", "-p", "1", "-o", go, os.path.join(HERE, "core.go")], check=True, env=env, cwd=folder)
        wrong, stricter, done, end = floods(plain), collections.Counter(), 0, time.time() + 60 * count * minutes
        while not done or minutes and time.time() < end and not wrong:
            wrong += one_round(program, go, folder, 3000 if minutes else count, stricter)
            done += 1
    for w in wrong[:10]:
        print(w)
    print(f"{done} rounds, {len(wrong)} wrong" + ("; we refuse what Go takes: " + ", ".join(f"{why} {n}" for why, n in stricter.most_common()) if go else "; there is no Go here, so nothing was compared with it"))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
