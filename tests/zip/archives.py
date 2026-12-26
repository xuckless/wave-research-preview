"""What Python's `zipfile` and the system's `zip` make is listed and unpacked by `zip`, and the other way round: Python and
`unzip -t` read what `zip` makes. With single bytes changed, both have to find the same files, or `zip` refuses the archive.

  python3 tests/zip/archives.py          this repository, a package of Python, and archives made to deceive, under the sanitizers
  python3 tests/zip/archives.py SECONDS  more broken ones, for so long

`cargo build` comes first.
"""
import collections, glob, io, os, random, shutil, struct, subprocess, sys, tempfile, time, warnings, zipfile, zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
# Python warns where entries lie over each other, and reads them.
warnings.simplefilter("ignore")
LIST, MAKE = 0, 1
TIME = (2024, 2, 29, 13, 37, 58)


def read(path, most=-1):
    with open(path, "rb") as f:
        return f.read(most)


class Pipe(io.RawIOBase):
    """Cannot go back, so the sizes are written behind the data."""

    def __init__(self):
        self.data = bytearray()

    def writable(self):
        return True

    def write(self, b):
        self.data += b
        return len(b)


def made(files, way=zipfile.ZIP_DEFLATED, comment=b"", pipe=False, large=False, before=b""):
    """What `zipfile` makes of names and contents. A name that is a tuple has the mode of its file behind it."""
    out = Pipe() if pipe else io.BytesIO()
    out.write(before)
    with zipfile.ZipFile(out, "w" if pipe or not before else "a", way) as z:
        for name, data in files:
            name, mode = name if isinstance(name, tuple) else (name, 0)
            info = zipfile.ZipInfo(name, TIME)
            info.external_attr = mode << 16
            info.compress_type = way
            with z.open(info, "w", force_zip64=large) as f:
                f.write(data)
        z.comment = comment
    return bytes(out.data if pipe else out.getvalue())


def by_python(data):
    """Name, size, sum and time of each file, or None."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            found = []
            for i in z.infolist():
                content = z.read(i)
                # It does not see that there is less than it was told, or that the packed data has no end or goes on.
                if len(content) != i.file_size:
                    return None
                if i.compress_type:
                    begin = i.header_offset + 30 + sum(struct.unpack("<HH", data[i.header_offset + 26:i.header_offset + 30]))
                    p = zlib.decompressobj(-15)
                    if p.decompress(data[begin:begin + i.compress_size]) != content or not p.eof or p.unused_data:
                        return None
                name = i.orig_filename.encode("utf-8" if i.flag_bits & 0x800 else "cp437")
                found.append((name, len(content), zlib.crc32(content), "-".join(map(str, i.date_time))))
            return found
    except Exception:
        # It has many ways to refuse one, down to an error of `struct`.
        return None


def sources():
    return [(os.path.relpath(p, ROOT), read(p)) for p in sorted(glob.glob(f"{ROOT}/src/std/*.wave") + glob.glob(f"{ROOT}/tests/run/m*.wave"))]


def by_the_system():
    """What the `zip` of this machine makes of a folder, with its own fields for times and owners, from files and through a pipe."""
    if not shutil.which("zip"):
        return
    with tempfile.TemporaryDirectory(prefix="zip_") as folder:
        os.makedirs(f"{folder}/in/deep")
        for name, data in sources()[:6]:
            with open(f"{folder}/in/deep/{os.path.basename(name)}", "wb") as f:
                f.write(data)
        os.symlink("deep", f"{folder}/in/link")
        for options in (["-r"], ["-ry"], ["-r0"], ["-rfz"]):
            # Links as links cannot go through a pipe, and with `-fz` the large end is missing then, though the small one asks for it.
            if options[0] in ("-r", "-r0"):
                yield subprocess.run(["zip", "-q", *options, "-", "in"], cwd=folder, capture_output=True, check=True).stdout
            subprocess.run(["zip", "-q", *options, "out.zip", "in"], cwd=folder, capture_output=True, check=True)
            yield read(f"{folder}/out.zip")
            os.remove(f"{folder}/out.zip")


def sound():
    """Archives that every reader takes."""
    files = sources()
    some = [("a.txt", b"a" * 1000), ("dir/", b""), ("dir/b", b"b"), ("empty", b""), ("\u00fcber/\u4e2d.txt", bytes(range(256)) * 9), (("link", 0o120777), b"a.txt"), (("pipe", 0o10644), b"")]
    for way in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED):
        for pipe in (False, True):
            for large in (False, True):
                yield made(some, way, pipe=pipe, large=large)
    yield made(files)
    yield made([])
    yield made(some, comment=b"what a comment")
    yield made(some, before=b"#!/bin/sh\nexit\n")
    # So many need the large end.
    yield made([(f"{i}", b"") for i in range(65_540)], zipfile.ZIP_STORED)
    try:
        import ensurepip
        yield from map(read, glob.glob(os.path.join(os.path.dirname(ensurepip.__file__), "_bundled", "*.whl")))
    except ImportError:
        pass
    yield from by_the_system()


# Entries made by hand, of which each number may be another in the head or in the list.
Entry = collections.namedtuple("Entry", "name data head listed where", defaults=[{}, {}, None])


def by_hand(entries, comment=b"", between=b"", behind=b"", **end):
    out, listed = b"", b""
    for e in entries:
        base = dict(flags=0, method=0, time=0, date=0x21, crc=zlib.crc32(e.data), packed=len(e.data), size=len(e.data), name=e.name, extra=b"", needs=20, made=20, attr=0, disk=0)
        h, c = {**base, **e.head}, {**base, **e.listed}
        at = len(out) if e.where is None else e.where
        if e.where is None:
            out += struct.pack("<IHHHHHIIIHH", 0x04034B50, 20, *(h[k] for k in ("flags", "method", "time", "date", "crc", "packed", "size")), len(h["name"]), len(h["extra"])) + h["name"] + h["extra"] + e.data + h.get("tail", b"")
        listed += struct.pack("<IHHHHHHIIIHHHHHII", 0x02014B50, c["made"], c["needs"], *(c[k] for k in ("flags", "method", "time", "date", "crc", "packed", "size")),
                              len(c["name"]), len(c["extra"]), 0, c["disk"], 0, c["attr"] << 16, c.get("at", at)) + c["name"] + c["extra"]
    begin = len(out)
    n = end.get("count", len(entries))
    return out + listed + between + struct.pack("<IHHHHIIH", 0x06054B50, end.get("disk", 0), end.get("disk", 0), n, end.get("total", n), end.get("size", len(listed)), end.get("begin", begin), len(comment)) + comment + behind


def to_deceive():
    """Archives, and what has to be said of them. `ok` is that they are taken."""
    a, b = Entry(b"a", b"what is in a"), Entry(b"b", b"and in b")
    empty = by_hand([])
    yield "ok", by_hand([a, b])
    yield "ok", by_hand([])
    yield "no zip", b""
    yield "no zip", empty[:-1]
    yield "no zip", by_hand([a], behind=b"x")
    # A comment that is an end, one that only begins like one, and one that is a whole archive.
    yield "could be the end as well", by_hand([a], comment=empty)
    yield "ok", by_hand([a], comment=empty + b"x")
    yield "could be the end as well", by_hand([a], comment=by_hand([b]))
    yield "ok", by_hand([a], comment=b"PK\5\6" * 9)
    # Two entries with one head, one in the data of another, one that reaches into the next, and one that reaches into the list.
    yield "lies over another", by_hand([a, Entry(b"a", a.data, where=0)])
    inner = by_hand([b])[:31 + len(b.data)]
    yield "lies over another", by_hand([Entry(b"a", inner), Entry(b"b", b.data, where=31)])
    yield "lies over another", by_hand([Entry(b"a", a.data, dict(packed=50, size=50), dict(packed=50, size=50)), b])
    yield "lies over another", by_hand([Entry(b"a", a.data, dict(packed=13, size=13), dict(packed=13, size=13))])
    yield "ok", by_hand([b, a])
    # The head says something else than the list.
    for what, other in dict(packed=11, size=11, crc=1, name=b"c", method=8, flags=0x800).items():
        yield "do not agree", by_hand([Entry(b"a", a.data, {what: other}), b])
        if what != "name":
            yield "do not agree", by_hand([Entry(b"a", a.data, {}, {what: other}), b])
    for what, other in dict(crc=0, packed=0, size=0).items():
        yield "do not agree", by_hand([Entry(b"a", a.data, {what: other}), b])
    # Sizes behind the data.
    crc, n = zlib.crc32(a.data), len(a.data)
    zeros, later = dict(crc=0, packed=0, size=0, flags=8), dict(flags=8)
    for tail in (struct.pack("<IIII", 0x08074B50, crc, n, n), struct.pack("<III", crc, n, n), struct.pack("<IIQQ", 0x08074B50, crc, n, n), struct.pack("<IQQ", crc, n, n)):
        yield "ok", by_hand([Entry(b"a", a.data, {**zeros, "tail": tail}, later), b])
        yield "ok", by_hand([Entry(b"a", a.data, {**later, "tail": tail}, later), b])
        yield "do not agree", by_hand([Entry(b"a", a.data, {**zeros, "tail": tail[:-1] + b"\1"}, later), b])
        yield "do not agree", by_hand([Entry(b"a", a.data, {**zeros, "size": 5, "tail": tail}, later), b])
    yield "do not agree", by_hand([Entry(b"a", a.data, zeros, later)])
    # Numbers of eight bytes, where they are needed and where they are missing.
    full = 0xFFFFFFFF
    extra = lambda *numbers: struct.pack("<HH", 1, 8 * len(numbers)) + b"".join(struct.pack("<Q", x) for x in numbers)
    head = dict(packed=full, size=full, extra=extra(n, n))
    yield "ok", by_hand([Entry(b"a", a.data, head, dict(packed=full, size=full, at=full, extra=extra(n, n, 0)))])
    yield "ok", by_hand([Entry(b"a", a.data, {}, dict(at=full, extra=b"xx\3\0abc" + extra(0)))])
    yield "ok", by_hand([Entry(b"a", a.data, dict(extra=b"\0\0\0"), dict(extra=b"\0"))])
    yield "do not agree", by_hand([Entry(b"a", a.data, {**head, "extra": extra(n, n + 1)})])
    yield "do not agree", by_hand([Entry(b"a", a.data, {**head, "extra": extra(n)})])
    yield "list of entries is broken", by_hand([Entry(b"a", a.data, {}, dict(at=full, size=full, extra=extra(0)))])
    yield "list of entries is broken", by_hand([Entry(b"a", a.data, {}, dict(extra=extra(0) + extra(0)))])
    yield "list of entries is broken", by_hand([Entry(b"a", a.data, {}, dict(extra=b"ab\5\0abcd"))])
    yield "no such entry", by_hand([Entry(b"a", a.data, {}, dict(at=full, extra=extra(2**64 - 1)))])
    yield "no such entry", by_hand([Entry(b"a", a.data, {}, dict(at=1))])
    # The end says something else than the list.
    for end in (dict(count=0), dict(count=2), dict(size=5), dict(begin=0), dict(begin=full), dict(size=full)):
        yield "list of entries is broken", by_hand([a], **end)
    yield "list of entries is broken", by_hand([a], between=b"x")
    for end in (dict(disk=1), dict(total=2)):
        yield "one of several parts", by_hand([a], **end)
    yield "one of several parts", by_hand([Entry(b"a", a.data, {}, dict(disk=1))])
    # The large end, right and with each number wrong.
    listed = len(by_hand([a])) - 22 - 31 - n
    def large(count=1, size=listed, begin=31 + n, at=31 + n + listed, record=44, small=dict(count=65535, size=full, begin=full), disk=0):
        between = struct.pack("<IQHHIIQQQQ", 0x06064B50, record, 45, 45, disk, 0, count, count, size, begin) + struct.pack("<IIQI", 0x07064B50, 0, at, 1)
        return by_hand([a], between=between, **small)
    yield "ok", large()
    yield "ok", large(small={})
    for wrong in (dict(count=2), dict(size=listed + 1), dict(begin=0), dict(at=0), dict(at=2**63), dict(record=45), dict(small=dict(count=2)), dict(small=dict(begin=3))):
        yield "list of entries is broken", large(**wrong)
    yield "one of several parts", large(disk=1)
    # Names that lead elsewhere.
    for name in (b"", b"/", b"/etc/passwd", b"../a", b"a/../../b", b"a/..", b"..", b".", b"./a", b"a/./b", b"a//b", b"C:a", b"c:/a", b"a:b", b"a\\b", b"\\a", b"..\\a", b"a\0b", b"a\0"):
        yield "somewhere else", by_hand([Entry(name, b"")])
    for name in (b"..a", b"a..", b".a", b"a.", b"...", b"ab:c", b"1:a", b"a b", b"\xc3\xa9"):
        yield "ok", by_hand([Entry(name, b"")])
    yield "no UTF-8", by_hand([Entry(b"\x82", b"")])
    # Two that would be one file, or a file in what is none.
    link = dict(attr=0o120777, made=3 << 8 | 20)
    for names in ([b"a", b"a"], [b"a", b"A"], [b"x/Ab", b"b", b"X/aB"], [b"a", b"a/"], [b"a/", b"A/"], [b"a", b"a/b"], [b"A/b/c", b"a-", b"a"], [b"a/b", b"c", b"a/B/c/d"]):
        yield "would be the same file", by_hand([Entry(name, b"") for name in names])
    yield "would be the same file", by_hand([Entry(b"a", b"/etc", {}, link), Entry(b"a/passwd", b"")])
    for names in ([b"a/", b"a/b"], [b"a/b", b"a/"], [b"a", b"ab", b"a-/b"], [b"a/b", b"a/c", b"b"], [b"\xc3\xa9", b"\xc3\x89"]):
        yield "ok", by_hand([Entry(name, b"") for name in names])
    # Folders.
    yield "a folder has no data", by_hand([Entry(b"a/", b"x")])
    yield "do not agree", by_hand([Entry(b"a/", b"", {}, link)])
    yield "do not agree", by_hand([Entry(b"a", a.data, dict(extra=struct.pack("<HHBI", 0x7075, 6, 1, zlib.crc32(b"a")) + b"c"))])
    yield "ok", by_hand([Entry(b"a", a.data, dict(extra=struct.pack("<HHBI", 0x7075, 6, 1, zlib.crc32(b"a")) + b"a"))])
    # What is not supported, by its name.
    for flag in (1, 0x40, 0x2000):
        yield "is encrypted", by_hand([Entry(b"a", a.data, dict(flags=flag), dict(flags=flag))])
    for method, name in {9: "Deflate64", 12: "bzip2", 14: "LZMA", 93: "Zstandard", 99: "AES", 77: "method 77"}.items():
        yield f"packed by {name}, which", by_hand([Entry(b"a", a.data, dict(method=method), dict(method=method))])
    yield "by patches", by_hand([Entry(b"a", a.data, dict(flags=32), dict(flags=32))])
    yield "after 6.3", by_hand([Entry(b"a", a.data, {}, dict(needs=64))])
    # What is in it: other bytes, fewer and more than it says, and some behind the end of it.
    yield "checksum is not right", by_hand([Entry(b"a", a.data, dict(crc=1), dict(crc=1))])
    p = zlib.compressobj(9, 8, -15)
    small = p.compress(bytes(5000)) + p.flush()
    for size, more, says in ((5000, b"", "ok"), (4999, b"", "more than 4999 bytes"), (5001, b"", "length is not right"), (5000, b"x", "nothing may follow"), (5000, None, "end is missing")):
        data = small[:-1] if more is None else small + more
        sizes = dict(method=8, crc=zlib.crc32(bytes(size)), size=size)
        yield says, by_hand([Entry(b"a", data, sizes, sizes)])


def broken(chance):
    """Small archives with a few bytes changed: the numbers, the names and the data."""
    text = read(f"{ROOT}/SPEC.md", 100_000)
    while True:
        at = chance.randrange(len(text) - 500)
        files = [("a/b.txt", text[at:at + 60]), ("c", b""), ("d/", b""), (("e", 0o120777), b"c"), ("\u00e9", text[at:at + 400])]
        whole = made(chance.sample(files, chance.randrange(1, 5)), chance.choice([0, 8]), chance.choice([b"", b"note"]), chance.random() < 0.3, chance.random() < 0.3)
        for _ in range(40):
            changed = bytearray(whole)
            for _ in range(chance.choice([1, 1, 1, 2])):
                changed[chance.randrange(len(changed))] ^= chance.choice([1 << chance.randrange(8), chance.randrange(1, 256)])
            yield bytes(changed)


def run(program, folder, cases):
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        for what, data in cases:
            f.write(struct.pack("<BI", what, len(data)) + data)
    ran = subprocess.run([program, path], capture_output=True, text=True)
    lines = ran.stdout.split("\n")[:-1]
    if ran.returncode or len(lines) != len(cases):
        return [], [f"it ended with {ran.returncode} after {len(lines)} of {len(cases)}: {ran.stderr[:2000]}"]
    return lines, []


def of_line(line):
    return [(bytes.fromhex(name), int(size), int(crc), when) for name, _, size, crc, when in (e.split(",") for e in line.split()[1:])]


def compare(program, folder, archives, all_taken):
    """How many are taken, how many only by Python, and what is wrong. Only Python may take what `zip` refuses for its shape, but
    never a file whose data is broken."""
    lines, wrong = run(program, folder, [(LIST, a) for a in archives])
    taken, stricter = 0, 0
    for data, line in zip(archives, lines):
        python = by_python(data)
        if line.startswith("ok"):
            taken += 1
            if python != of_line(line):
                wrong.append(f"Python finds {str(python)[:300]}, here {line[:300]}: {data[:600].hex()}")
        elif all_taken or python is not None and line.startswith('err in "'):
            wrong.append(f"Python takes it, here {line[:300]}: {data[:600].hex()}")
        else:
            stricter += python is not None
    return taken, stricter, wrong


def compare_making(program, folder, archives):
    """What is made of these is read by Python, and by `unzip` if it is there."""
    lines, wrong = run(program, folder, [(MAKE, a) for a in archives])
    for data, line in zip(archives, lines):
        if line.startswith("err"):
            wrong.append(f"it is not made: {line[:300]}")
            continue
        here = bytes.fromhex(line)
        if by_python(here) != by_python(data):
            wrong.append(f"Python finds something else in what was made of {data[:100].hex()}")
        # It says so when an archive is empty.
        if shutil.which("unzip") and len(here) > 22:
            path = os.path.join(folder, "made.zip")
            with open(path, "wb") as f:
                f.write(here)
            ran = subprocess.run(["unzip", "-tqq", path], capture_output=True, text=True, errors="replace")
            if ran.returncode:
                wrong.append(f"unzip: {(ran.stdout + ran.stderr)[:300]}")
    return wrong


def main(seconds):
    with tempfile.TemporaryDirectory(prefix="zip_") as folder:
        program = os.path.join(folder, "archive")
        subprocess.run([WAVE, "build", "--sanitize", os.path.join(ROOT, "tests", "zip", "archive.wave"), "-o", program], check=True)
        whole = list(sound())
        _, _, wrong = compare(program, folder, whole, True)
        wrong += compare_making(program, folder, whole)
        wanted, tricks = zip(*to_deceive())
        lines, badly = run(program, folder, [(LIST, t) for t in tricks])
        wrong += badly + [f"not `{w}`, but {line[:300]}: {t[:600].hex()}" for w, t, line in zip(wanted, tricks, lines) if not (line.startswith("ok") if w == "ok" else w in line and line.startswith("err"))]
        seed = random.randrange(10**9) if seconds else 0
        more, count, taken, stricter, end = broken(random.Random(seed)), 0, 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            some = [next(more) for _ in range(8000)]
            also, only, wrong = compare(program, folder, some, False)
            count, taken, stricter = count + len(some), taken + also, stricter + only
        # Without these the numbers above would say nothing.
        if not wrong and not 0 < taken < count / 2:
            wrong = ["too many were taken or refused"]
        print(f"{len(whole)} sound ones, {len(tricks)} made by hand, and {count} broken ones from seed {seed}: {taken} are taken, and {stricter} by Python only. {len(wrong)} wrong", *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(float(sys.argv[1]) if sys.argv[1:] else 0))
