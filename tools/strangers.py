#!/usr/bin/env python3
"""Gives bytes to each function of the library that reads what a stranger sends, and lets nothing trap.

Usage: strangers.py [SECONDS] [SEED]

It starts from real files, messages and addresses, and changes a few bytes in each, or puts two together. `strangers.wave`
reads them, compiled with sanitizers, and also asks what must hold whatever was read, such as that no name of an archive
leads out of its folder.
"""
import gzip, io, random, re, subprocess, sys, tarfile, tempfile, time, zipfile, zlib
from pathlib import Path

import cache

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target" / "debug" / "wave"
CASES = 4000
SLOW = 60


def archives():
    text = b"to be or not to be, that is the question\n" * 20
    for form in tarfile.USTAR_FORMAT, tarfile.GNU_FORMAT, tarfile.PAX_FORMAT:
        out = io.BytesIO()
        with tarfile.open(fileobj=out, mode="w", format=form) as t:
            for name, kind in ("a", tarfile.REGTYPE), ("b" + "/long" * 25, tarfile.REGTYPE), ("d", tarfile.DIRTYPE), ("d/l", tarfile.SYMTYPE), ("é", tarfile.LNKTYPE):
                e = tarfile.TarInfo(name)
                e.type, e.linkname, e.mtime = kind, "../a" if kind == tarfile.SYMTYPE else "a", 1.5
                e.size = len(text) if kind == tarfile.REGTYPE else 0
                t.addfile(e, io.BytesIO(text))
        yield out.getvalue()
    for how in zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED:
        out = io.BytesIO()
        with zipfile.ZipFile(out, "w", how) as z:
            z.writestr("a", text)
            z.writestr("d/é", text[:50])
            z.writestr("e/", b"")
        yield out.getvalue()


def packed():
    for data in b"", b"a", b"to be or not to be " * 30, bytes(range(256)) * 3, random.randbytes(300):
        for level in 0, 1, 9:
            yield gzip.compress(data, level)
            yield zlib.compress(data, level)
            yield zlib.compress(data, level)[2:-4]


def patterns():
    for line in (ROOT / "tests/pattern/re2-search.txt").read_text().splitlines():
        if line.startswith('"') and "\\" not in line:
            yield line[1:-1].encode() + b"\nabcab xyz abc\n12-34 foo.bar@example.com"
    yield rb"(?i)(?<user>[\w.]+)@(\w+\.)+\w{2,5}$" + b"\nfoo.bar@example.com"


REQUEST = b"POST /a%2Fb/../c?q=1&r HTTP/1.1\r\nHost: a.com:80\r\nAccept: */*\r\n"
FORM = b'multipart/form-data; boundary=xx\n--xx\r\nContent-Disposition: form-data; name="a"\r\n\r\n1\r\n--xx\r\n' \
       b"Content-Disposition: form-data; name=\"f\"; filename=\"C:\\\\a\\\\b.txt\"; filename*=utf-8''%e2%82%ac.txt\r\nContent-Type: text/plain\r\n\r\nx\r\n--x\r\n--xx--\r\n"

# What each kind of `strangers.wave` begins with.
SEEDS = {
    "u": [b"https://me:pw@example.com:8443/a/%2e%2e%2fb/c%5c..?q=a%20b&q=+&=#top", b"//x/../a/./b", b"/a/..%2f..%2fetc%2fpasswd", b"http://[::ffff:1.2.3.4]:80/", b"mailto:a@b", b"../a?b", b"a=1&b&&c=%26"],
    "n": [b"a/**/[b-d]?*.txt\na/x/../c1.txt", b"/a//b/./c/..", b"C:\\a\\..\\con.txt", b"..\n../..", "a\x1b[2J\u202e\u009b\né\"{}\\".encode(), b'"a\\n\\u{1f600}"', b"2024-02-29T23:59:60.5+01:00", b"Sun, 06 Nov 1994 08:49:37 GMT", b"-9223372036854775808", b"1e-400"],
    "r": [b"00ffAb", b"aGVsbG8=", b"_-8", b"\xff\xc3\xa9\xed\xa0\x80\xf4\x90"] + [p.read_bytes() for p in map(Path, ("/usr/share/zoneinfo/Europe/Berlin", "/usr/share/zoneinfo/UTC")) if p.exists()],
    "j": [p.read_bytes() for p in sorted((ROOT / "tests/json/JSONTestSuite/test_parsing").glob("*.json")) if p.stat().st_size < 3000] + [b"a[1].b[\"c d\"]", (ROOT / "tests/people.json").read_bytes()[:2000]],
    "c": [b'a,b,"c, ""d"""\r\n1,,\n"x\ny",z\r"', b"\xef\xbb\xbfa\n\n,"],
    "d": list(packed()),
    "a": list(archives()),
    "f": [FORM, b'text/html; charset="a\\"b"; x=y', b"multipart/form-data; boundary=\"a b\"\n--a b--"],
    "h": [REQUEST + b"Content-Length: 5\r\n\r\nhelloGET / HTTP/1.0\r\n\r\n", REQUEST + b"Transfer-Encoding: chunked\r\n\r\n5;a=b\r\nhello\r\n0\r\nx: y\r\n\r\n", b"GET //x/admin HTTP/1.1\r\nHost: a\r\n\r\n",
          b"GET http://A.com:80/x/b?c HTTP/1.1\r\nHost: a.com:80\r\n\r\n", b"GET https://a.com?c=/ HTTP/1.1\r\nHost: a.com\r\n\r\n", b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokHTTP/1.1 304 \r\n\r\n", b"HTTP/1.0 200\r\n\r\nall of it"],
    "p": list(patterns()),
}
PIECES = [b"\0", b"\xff", b"\n", b"\r\n", b"/", b"//", b"..", b"%2f", b"%2e", b"\\", b'"', b"[", b"]", b"{0}", b"{,1000}", b"*", b"(", b")", b"|", b"^", b"99999999999999999999", b"-1", b"\x7f\xff\xff\xff",
          b"\xff\xff\xff\xff\xff\xff\xff\xff", b"\x80\0\0\0", "\u202e".encode(), b"\xc2\x9b", b":", b";", b"=", b",", b"0"]


def changed(r, seeds):
    s = bytearray(r.choice(seeds))
    for _ in range(r.choice((0, 1, 1, 2, 3, 8))):
        at = r.randrange(len(s) + 1)
        to = min(at + r.choice((1, 1, 2, 4, 8, 100)), len(s))
        what = r.randrange(6)
        if what == 0:
            del s[at:to]
        elif what == 1:
            s[at:at] = r.choice(PIECES)
        elif what == 2:
            s[at:to] = r.randbytes(to - at)
        elif what == 3:
            s[at:at] = s[at:to] * r.choice((1, 2, 50))
        elif what == 4 and at < len(s):
            s[at] ^= 1 << r.randrange(8)
        else:
            other = r.choice(seeds)
            s[at:] = other[r.randrange(len(other) + 1):]
    return bytes(s[:30000])


def ran(program, folder, cases):
    """What went wrong, and in which case."""
    path = folder / "cases"
    path.write_bytes(b"".join(b"%c%08d%s" % (kind.encode(), len(data), data) for kind, data in cases))
    begun = time.time()
    try:
        r = subprocess.run([program, path], capture_output=True, text=True, timeout=SLOW, errors="replace")
        if r.returncode == 0:
            return None, None
        said, out = r.stderr, r.stdout
    except subprocess.TimeoutExpired as e:
        said, out = f"stopped after {time.time() - begun:.0f} seconds", (e.stdout or b"").decode()
    at, last = 0, int(out.split()[-1])
    for case in cases:
        if at == last:
            return said, case
        at += 9 + len(case[1])


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else random.randrange(1 << 32)
    r = random.Random(seed)
    end = time.time() + seconds
    done, found = 0, {}
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        program = folder / "strangers"
        subprocess.run([WAVE, "build", ROOT / "tools/strangers.wave", "--sanitize", "-o", program], check=True)
        while time.time() < end:
            cases = [(kind, changed(r, SEEDS[kind])) for kind in SEEDS for _ in range(CASES // len(SEEDS))]
            while cases:
                said, case = ran(program, folder, cases)
                if said is None:
                    break
                where = (re.findall(r"\S+\.wave:\d+", said) or [said[:80]])[0]
                if where not in found:
                    found[where] = case
                    print(f"{said[:1500]}\n  {case[0]} {case[1][:600]!r}\n")
                cases = cases[cases.index(case) + 1:]
            done += CASES
    print(f"{done} inputs, {len(found)} mistakes, seed {seed}")
    sys.exit(bool(found))


main()
