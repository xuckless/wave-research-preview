"""What Python's `tarfile` and the system's `tar` make is read by `tar`, and the other way round: both read what `tar` makes.
With single bytes changed, `tar` finds the same as Python, or refuses the archive.

  python3 tests/tar/archives.py          this repository, all formats of Python, and archives made to deceive, under the sanitizers
  python3 tests/tar/archives.py SECONDS  more broken ones, for so long

`cargo build` comes first.
"""
import glob, io, os, random, shutil, struct, subprocess, sys, tarfile, tempfile, time, zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
READ, MAKE, ANY = 0, 1, 2
KINDS = {tarfile.REGTYPE: "regular", tarfile.AREGTYPE: "regular", tarfile.CONTTYPE: "regular", tarfile.LNKTYPE: "hard_link", tarfile.SYMTYPE: "symlink", tarfile.CHRTYPE: "device", tarfile.BLKTYPE: "device", tarfile.DIRTYPE: "directory", tarfile.FIFOTYPE: "pipe"}


def read(path):
    with open(path, "rb") as f:
        return f.read()


def short(name):
    while name.startswith("./"):
        name = name[2:]
    return "" if name == "." else name


class Info(tarfile.TarInfo):
    """Python takes the front of a name also from heads of GNU and of before `ustar`, which have something else there. Go does not."""

    @staticmethod
    def mended(buf):
        if len(buf) == 512 and buf[257:263] != b"ustar\0" and any(buf[345:500]) and tarfile.nti(buf[148:156]) in tarfile.calc_chksums(buf):
            buf = buf[:345] + bytes(155) + buf[500:]
            buf = buf[:148] + b"%06o\0 " % (sum(buf) - sum(buf[148:156]) + 256) + buf[156:]
        return buf

    @classmethod
    def frombuf(cls, buf, *more):
        return super().frombuf(cls.mended(buf), *more)

    # What newer versions of Python call.
    @classmethod
    def _frombuf(cls, buf, *more, **named):
        return super()._frombuf(cls.mended(buf), *more, **named)


def by_python(data):
    """Name, kind, size, sum, time, mode and link of each entry, or None."""
    try:
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:", tarinfo=Info) as t:
            found = []
            for i in t.getmembers():
                kind = KINDS.get(i.type)
                if kind is None or i.sparse is not None:
                    return None
                content = t.extractfile(i).read() if kind == "regular" else b""
                if kind == "regular" and len(content) != i.size:
                    return None
                raw = lambda s: s.encode("utf-8", "surrogateescape")
                link = i.linkname if kind in ("symlink", "hard_link") else ""
                name = short(i.name)
                if name or kind != "directory":
                    found.append((raw(name), kind, len(content), zlib.crc32(content), int(i.mtime // 1), i.mode & 0xFFF, raw(short(link) if kind == "hard_link" else link)))
            return found
    except Exception:
        return None


def sources():
    return [(os.path.relpath(p, ROOT), read(p)) for p in sorted(glob.glob(f"{ROOT}/src/std/*.wave") + glob.glob(f"{ROOT}/tests/run/m*.wave"))]


def info(name, data=b"", type=tarfile.REGTYPE, link="", when=1709213878, mode=0o644, **records):
    i = tarfile.TarInfo(name)
    i.type, i.linkname, i.mtime, i.mode, i.size, i.pax_headers = type, link, when, mode, len(data), records
    i.uid, i.gid, i.uname, i.gname = 501, 20, "someone", "staff"
    return i, data


def made(entries, format, **all):
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w", format=format, pax_headers=all or None) as t:
        for i, data in entries:
            t.addfile(i, io.BytesIO(data))
    return out.getvalue()


def some(long):
    """Of each kind. In `ustar` there is no room for a long name without a `/` at the right place."""
    a = "deep/" * 30 + "x" * 60
    more = [info("n" * 101), info("m/" * 300 + "e"), info("l1", type=tarfile.SYMTYPE, link="k" * 200), info("l2", type=tarfile.LNKTYPE, link="n" * 101), info("\u4e2d.txt", b"z" * 512), info("old", when=-3)] if long else []
    return [info("a.txt", b"a" * 1000), info("dir/", type=tarfile.DIRTYPE, mode=0o755), info("dir/b", b"b" * 512), info("empty", mode=0o4755), info("\u00fcber/c", bytes(range(256)) * 9), info(a, b"deep"),
            info("dir/link", type=tarfile.SYMTYPE, link="../a.txt"), info("hard", type=tarfile.LNKTYPE, link="a.txt"), info("pipe", type=tarfile.FIFOTYPE), info("null", type=tarfile.CHRTYPE), info("dir/", type=tarfile.DIRTYPE)] + more


def by_the_system():
    if not shutil.which("tar"):
        return
    formats = [[], ["--format", "ustar"], ["--format", "pax"]] + ([["--format", "gnutar"]] if b"bsdtar" in subprocess.run(["tar", "--version"], capture_output=True).stdout else [["--format", "gnu"]])
    with tempfile.TemporaryDirectory(prefix="tar_") as folder:
        os.makedirs(f"{folder}/in/deep/{'d' * 90}")
        for name, data in sources()[:6]:
            with open(f"{folder}/in/deep/{os.path.basename(name)}", "wb") as f:
                f.write(data)
        os.symlink("deep", f"{folder}/in/link")
        os.link(f"{folder}/in/deep/bits.wave", f"{folder}/in/other")
        os.mkfifo(f"{folder}/in/pipe")
        with open(f"{folder}/in/deep/{'d' * 90}/{'\u00e9' * 60}", "w") as f:
            f.write("long")
        for options in formats:
            for what in ("in", "."):
                # What has no room in this format is left out with a complaint.
                yield subprocess.run(["tar", *options, "-c", "-f", "-", "-C", folder, what], capture_output=True, env={**os.environ, "COPYFILE_DISABLE": "1"}).stdout


def sound():
    """Archives that every reader takes."""
    yield made(some(False), tarfile.USTAR_FORMAT)
    yield made(some(True), tarfile.GNU_FORMAT)
    yield made(some(True), tarfile.PAX_FORMAT)
    yield made([info("a", b"x", when=1.75), info("b", when=-1.5, comment="what", path="other/name")], tarfile.PAX_FORMAT, comment="for all")
    yield made([info(n, d) for n, d in sources()], tarfile.PAX_FORMAT)
    for format in (tarfile.USTAR_FORMAT, tarfile.GNU_FORMAT, tarfile.PAX_FORMAT):
        yield made([], format)
    yield made([info(f"{i}") for i in range(20_000)], tarfile.USTAR_FORMAT)
    yield from by_the_system()


total = sum


def head(name=b"a", size=b"%011o\0", data=b"", type=b"0", link=b"", magic=b"ustar\x0000", front=b"", when=b"00000000000\0", mode=b"0000644\0", sum=None, fill=True, tail=b""):
    """One entry by hand, each field of which may be anything."""
    size = size % len(data) if b"%" in size else size
    b = name.ljust(100, b"\0") + mode + b"0000000\0" * 2 + size + when + b" " * 8 + type + link.ljust(100, b"\0") + magic + bytes(80) + (tail or front.ljust(155, b"\0") + bytes(12))
    assert len(b) == 512, len(b)
    b = b[:148] + (b"%06o\0 " % (total(b)) if sum is None else sum) + b[156:]
    return b + data + bytes(-len(data) % 512 if fill else 0)


END = bytes(1024)


def record(key, value):
    rest = len(key) + len(value) + 3
    size = rest + next(n for n in range(1, 9) if len(str(rest + n)) == n)
    return b"%d %s=%s\n" % (size, key, value)


def pax(*records, type=b"x"):
    return head(b"PaxHeaders/a", data=b"".join(records), type=type)


def to_deceive():
    """Archives, and what has to be said of them. `ok` is that they are taken."""
    a, b = head(b"a", data=b"in a"), head(b"b", data=b"and in b")
    long = lambda name, type=b"L": head(b"././@LongLink", data=name + b"\0", type=type, magic=b"ustar  \0")
    yield "ok", a + b + END
    yield "ok", END
    yield "ok", a + bytes(512)
    yield "ok", a + END + bytes(9000)
    for cut in (b"", a, a[:512], a[:100], a + b[:514], a + bytes(511), pax(record(b"path", b"b")), a + long(b"b")[:600]):
        yield "ends too early", cut
    yield "no entry follows", a + pax(record(b"path", b"b")) + END
    yield "no entry follows", long(b"b") + END
    # A second archive behind the first, which some read and others do not.
    yield "something follows the end", a + END + b + END
    yield "something follows the end", a + bytes(512) + b + END
    yield "something follows the end", a + END + b"x"
    yield "no head of an entry", b"what is no archive at all".ljust(2000)
    yield "no head of an entry", head(sum=b"000000\0 ") + END
    yield "no head of an entry", head(magic=b"what\0\x0000") + END
    yield "no head of an entry", a[:512] + b + END
    # Sizes: more than there is, more than is allowed, below nothing and no number.
    yield "ends too early", head(size=b"00000001000\0") + END[:300]
    yield "more than 67108864 bytes", head(size=b"77777777777\0") + END
    yield "more than 67108864 bytes", head(size=b"\x80" + bytes(4) + b"\x3f" + b"\xff" * 6) + END
    for size in (b"\xff" * 12, b"\x80" + b"\xff" * 11, b"-0000000001\0", b"0x000000001\0", b"0000 000001\0", b"00000000009\0"):
        yield "this is no number", head(size=size) + END
    yield "ok", head(size=b"          4\0", data=b"in a") + b + END
    yield "ok", head(size=b"\x80" + bytes(10) + b"\x04", data=b"in a") + b + END
    # A record says another size than the head. The record counts, as in Go, Python and both `tar`.
    yield "ok", pax(record(b"size", b"4")) + head(size=b"00000000000\0", data=b"in a") + b + END
    yield "more than 67108864 bytes", pax(record(b"size", b"999999999999999999")) + a + END
    for size in (b"-1", b"4x", b" 4", b"9999999999999999999"):
        yield "this record is broken", pax(record(b"size", size)) + a + END
    for records in (b"5 a=b", b"6 a=b", b"7 a=b\n", b"x a=b\n", b"6 ab \n", b"0 a=b\n", b"6  a=b\n", b"99999999999999999999 a=b\n", b"2 \n"):
        yield "this record is broken", pax(records) + a + END
    for key in (b"path", b"linkpath", b"size"):
        yield "this record is broken", pax(record(key, b"1"), type=b"g") + a + END
    yield "this record is broken", head(b"././@LongLink", data=b"no zero", type=b"L") + a + END
    # A second name behind the end of the records, where Python finds it.
    hidden = record(b"path", b"b") + record(b"path", b"c")
    yield "this record is broken", head(b"PaxHeaders/a", size=b"%011o\0" % (len(hidden) // 2), type=b"x") + hidden.ljust(512, b"\0") + a + END
    # Said twice, by two that others may believe.
    yield "said already", long(b"b") + long(b"c") + a + END
    yield "said already", pax(record(b"path", b"b")) + pax(record(b"path", b"c")) + a + END
    yield "said already", long(b"b") + pax(record(b"path", b"c")) + a + END
    yield "ok", long(b"b") + pax(record(b"mtime", b"5")) + a + END
    yield "longer than names", head(size=b"77777777777\0", type=b"x") + END
    yield "longer than names", head(size=b"77777777777\0", type=b"L") + END
    yield "longer than names", long(b"n" * 5000) + a + END
    yield "only a file has data", head(b"d", data=b"x", type=b"5") + END
    yield "only a file has data", head(b"d", data=b"x", type=b"2", link=b"a") + END
    yield "no UTF-8", head(b"\x82") + END
    # Names that lead elsewhere, in each of the places where one can stand.
    for name in (b"", b"/etc/passwd", b"../a", b"a/../../b", b"a/..", b"..", b"./..", b"a/./b", b"a//b", b"C:a", b"a\\b", b".//a", b"a/"):
        yield "somewhere else", head(name) + END
        if name:
            yield "somewhere else", long(name) + a + END
            yield "somewhere else", pax(record(b"path", name)) + a + END
    yield "somewhere else", pax(record(b"path", b"a\0b")) + a + END
    yield "somewhere else", head(b"a", front=b"..") + END
    for name in (b"..a", b"a..", b".a", b"...", b"./a", b"././a", b"ab:c"):
        yield "ok", head(name) + END
    # Links that lead out, also over another link.
    link = lambda name, to, type=b"2": head(name, type=type, link=to)
    for name, to in ((b"l", b".."), (b"l", b"/etc"), (b"d/l", b"../.."), (b"d/l", b"x/../../.."), (b"l", b"a/.."), (b"l", b"C:/"), (b"l", b"..\\a"), (b"l", b""), (b"l", b"././../a")):
        yield "is no place in this archive", link(name, to) + END
    yield "is no place in this archive", link(b"d/e/k", b"../..") + link(b"l", b"d/e/k/../..") + END
    yield "is no place in this archive", long(b"../../x", b"K") + link(b"d/l", b"a") + END
    for name, to in ((b"l", b"a"), (b"d/l", b".."), (b"d/l", b"../a/b"), (b"l", b"./x//y"), (b"l", b"."), (b"l", b"l")):
        yield "ok", link(name, to) + END
    yield "ok", a + link(b"h", b"a", b"1") + link(b"i", b"./h", b"1") + END
    for to in (b"b", b"../a", b"/a", b"a/", b"h", b""):
        yield "is no place in this archive", a + link(b"h", to, b"1") + END
    yield "is no place in this archive", link(b"l", b"a") + link(b"h", b"l", b"1") + END
    # Two that would be one file, or a file in what is none.
    d = lambda name: head(name, type=b"5")
    for one in (a + a, a + head(b"A"), a + head(b"./a"), a + head(b"a/b"), head(b"a/b") + a, link(b"a", b"b") + head(b"a/x"), link(b"a", b"b") + a, link(b"a", b"b") + d(b"a/"), d(b"a") + link(b"a", b"b"), head(b"x/Ab") + b + head(b"X/aB")):
        yield "would be the same file", one + END
    for one in (d(b"a/") + head(b"a/b") + d(b"a"), head(b"a/b") + d(b"a"), a + head(b"ab"), d(b"./") + a, d(b".") + a):
        yield "ok", one + END
    # What is not supported, by its name.
    yield "a file with holes", head(type=b"S") + END
    yield "a file with holes", pax(record(b"GNU.sparse.major", b"1")) + a + END
    for type in b"VMDNX\xff":
        yield "of the kind", head(type=bytes([type])) + END
    # Old ones without `ustar`, whose last bytes mean nothing, and those of GNU, where they are times.
    yield "ok", head(magic=bytes(8), tail=b"zz".ljust(167, b"\0")) + END
    yield "ok", head(magic=b"ustar  \0", tail=(b"%011o\0" % 7 * 2).ljust(167, b"\0")) + END
    yield "ok", head(b"d/", type=b"\0", magic=bytes(8)) + END
    # Go takes this for a folder, and Python for a file.
    yield "somewhere else", long(b"d/") + head(b"d/", type=b"\0", magic=bytes(8)) + END


def broken(chance):
    """Small archives with a few bytes changed, mostly with the sum made right again."""
    entries = some(True)
    while True:
        format = chance.choice([tarfile.USTAR_FORMAT, tarfile.GNU_FORMAT, tarfile.PAX_FORMAT])
        whole = made(chance.sample(some(False) if format == tarfile.USTAR_FORMAT else entries, chance.randrange(1, 5)), format)[:-8192 or None]
        blocks = [i for i in range(0, len(whole), 512) if whole[i + 257:i + 262] == b"ustar"]
        for _ in range(40):
            changed = bytearray(whole)
            for _ in range(chance.choice([1, 1, 1, 2])):
                block = chance.choice(blocks)
                at = chance.choice([block + chance.choice([0, 1, 100, 124, 130, 134, 135, 136, 147, 156, 157, 257, 263, 345]), block + chance.randrange(512), chance.randrange(len(changed))])
                changed[at] = chance.choice([0, 32, 46, 47, 48, 49, 53, 55, 0x80, 0xFF, changed[at] ^ 1 << chance.randrange(8), chance.randrange(256)])
            if chance.random() < 0.9:
                for i in blocks:
                    changed[i + 148:i + 156] = b" " * 8
                    changed[i + 148:i + 156] = b"%06o\0 " % sum(changed[i:i + 512])
            yield bytes(changed)


def run(program, folder, cases):
    """`cases` are what to do, in how large parts, and the archive."""
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        for what, size, data in cases:
            f.write(struct.pack("<BII", what, size, len(data)) + data)
    ran = subprocess.run([program, path], capture_output=True, text=True)
    lines = ran.stdout.split("\n")[:-1]
    if ran.returncode or len(lines) != len(cases):
        return [], [f"it ended with {ran.returncode} after {len(lines)} of {len(cases)}: {ran.stderr[:2000]}"]
    return lines, []


def of_line(line):
    fields = (e.split(",") for e in line.split()[1:])
    return [(bytes.fromhex(name), kind, int(size), int(crc), int(when), int(mode), bytes.fromhex(link)) for name, kind, size, crc, when, mode, link in fields]


def compare(program, folder, archives, all_taken):
    """How many are taken, how many only by Python, and what is wrong. Cut into small parts it has to be the same."""
    lines, wrong = run(program, folder, [(READ, len(a) + 1, a) for a in archives])
    sizes = [512 if len(a) > 200_000 else [1, 7, 511, 513][i % 4] for i, a in enumerate(archives)]
    again, also = run(program, folder, [(READ, n, a) for a, n in zip(archives, sizes)])
    wrong += also
    taken = stricter = 0
    for data, line, parts in zip(archives, lines, again):
        python = by_python(data)
        if line != parts:
            wrong.append(f"at once {line[:300]}, and in parts {parts[:300]}: {data[:1100].hex()}")
        if line.startswith("ok"):
            taken += 1
            if python != of_line(line):
                differ = next(((p, h) for p, h in zip(python or [], of_line(line)) if p != h), (python, line[:300]))
                wrong.append(f"Python finds {str(differ[0])[:300]}, here {str(differ[1])[:300]}: {data[:1100].hex()}")
        elif all_taken:
            wrong.append(f"it is refused: {line[:300]}")
        else:
            stricter += python is not None
    return taken, stricter, wrong


def compare_making(program, folder, archives):
    """What is made of these is read by Python and by the system."""
    lines, wrong = run(program, folder, [(MAKE, 1, a) for a in archives])
    for data, line in zip(archives, lines):
        if line.startswith("err"):
            wrong.append(f"it is not made: {line[:300]}")
            continue
        here, wanted = bytes.fromhex(line), [e for e in by_python(data) if e[1] != "device"]
        if by_python(here) != wanted:
            wrong.append(f"Python finds something else in what was made of {data[:100].hex()}")
        if shutil.which("tar"):
            ran = subprocess.run(["tar", "-t", "-f", "-"], input=here, capture_output=True)
            if ran.returncode or ran.stdout.count(b"\n") != len(wanted):
                wrong.append(f"tar: {ran.returncode} {ran.stdout.count(bytes([10]))} of {len(wanted)} {ran.stderr[:300]}")
    return wrong


def memory(program, folder):
    """How many MB it takes for an archive of 60 that says it is as large as is allowed, over and over, and has long names."""
    entry = lambda i: pax(record(b"path", b"%d/" % i + b"n/" * 2000 + b"e")) + head(b"a")
    path = os.path.join(folder, "cases")
    data = b"".join(map(entry, range(10_000)))
    with open(path, "wb") as f:
        for size in (b"00377777777\0", b"77777777777\0"):
            false = head(size=size)
            f.write(struct.pack("<BII", READ, 65536, len(false)) + false)
        f.write(struct.pack("<BII", ANY, 65536, len(data)) + data)
    ran = subprocess.Popen([program, path], stdout=subprocess.DEVNULL)
    _, status, used = os.wait4(ran.pid, 0)
    assert status == 0
    return used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10), len(data) / 1e6


def main(seconds):
    with tempfile.TemporaryDirectory(prefix="tar_") as folder:
        program, plain, source = os.path.join(folder, "archive"), os.path.join(folder, "plain"), os.path.join(ROOT, "tests", "tar", "archive.wave")
        subprocess.run([WAVE, "build", "--sanitize", source, "-o", program], check=True)
        subprocess.run([WAVE, "build", source, "-o", plain], check=True)
        whole = list(sound())
        _, _, wrong = compare(program, folder, whole, True)
        wrong += compare_making(program, folder, whole)
        wanted, tricks = zip(*to_deceive())
        lines, badly = run(program, folder, [(READ, 512, t) for t in tricks])
        wrong += badly + [f"not `{w}`, but {line[:300]}: {t[:600].hex()}" for w, t, line in zip(wanted, tricks, lines) if not (line.startswith("ok") if w == "ok" else w in line and line.startswith("err"))]
        taken_there = [t for w, t in zip(wanted, tricks) if w == "ok"]
        wrong += compare(program, folder, taken_there, True)[2]
        size, given = memory(plain, folder)
        # The file itself is in memory twice.
        if size > 6 * given:
            wrong.append(f"{size:.0f} MB for an archive of {given:.0f}")
        seed = random.randrange(10**9) if seconds else 0
        more, count, taken, stricter, end = broken(random.Random(seed)), 0, 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            part = [next(more) for _ in range(6000)]
            also, only, wrong = compare(program, folder, part, False)
            count, taken, stricter = count + len(part), taken + also, stricter + only
        # Without these the numbers above would say nothing.
        if not wrong and not count / 20 < taken < count * 0.9:
            wrong = ["too many were taken or refused"]
        print(f"{len(whole)} sound ones, {len(tricks)} made by hand, and {count} broken ones from seed {seed}: {taken} are taken, and {stricter} by Python only. {size:.0f} MB at most. {len(wrong)} wrong", *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(float(sys.argv[1]) if sys.argv[1:] else 0))
