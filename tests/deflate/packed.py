"""What Python's zlib packs is unpacked by `deflate`: all at once and in parts, and with single bytes changed, where both
have to take it and give the same, or both have to refuse it.

  python3 tests/deflate/packed.py          this repository and the program `wave` itself, sound and broken, under the sanitizers
  python3 tests/deflate/packed.py SECONDS  more broken ones, for so long

`cargo build` comes first.
"""
import glob, os, random, struct, subprocess, sys, tempfile, time, zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
BARE, ZLIB, GZIP = range(3)
BITS = {BARE: -15, ZLIB: 15, GZIP: 31}
WAYS = [(level, zlib.Z_DEFAULT_STRATEGY) for level in (0, 1, 6, 9)] + [(6, zlib.Z_FIXED), (6, zlib.Z_HUFFMAN_ONLY), (6, zlib.Z_RLE)]
HEAD = b"\x1f\x8b\x08%c\0\0\0\0\0\xff"


def packed(data, wrap, level, how, memory=8):
    p = zlib.compressobj(level, zlib.DEFLATED, BITS[wrap], memory, how)
    return p.compress(data) + p.flush()


def of_python(data, wrap):
    """What zlib makes of it, or None. It does not look behind the end, and knows one member of a gzip only."""
    out = b""
    try:
        while True:
            p = zlib.decompressobj(BITS[wrap])
            out += p.decompress(data)
            data = p.unused_data.lstrip(b"\0") if wrap == GZIP else p.unused_data
            if not p.eof or data and wrap != GZIP:
                return None
            if not data:
                return out
    except zlib.error:
        return None


def bits(text):
    """Bytes of these bits, in the order in which they are read."""
    text = text.replace(" ", "")
    return bytes(int(text[i:i + 8][::-1], 2) for i in range(0, len(text), 8))


def number(x, n):
    return f"{x:0{n}b}"[::-1]


def member(packed, data):
    return HEAD % 0 + packed + struct.pack("<II", zlib.crc32(data), len(data) & 0xFFFFFFFF)


def by_hand():
    """What no packer writes, and a changed byte does not make: each once allowed, and once just beyond that."""
    # An `a`, with so many sizes of codes for lengths and for distances. All but two of them are 0.
    for lengths, distances in ((257, 1), (286, 30), (287, 1), (257, 31)):
        zeros = lambda n: "0" + number(n - 11, 7)
        sizes = zeros(97) + "11" + zeros(138) + zeros(20) + "11" + "10" * (lengths - 257 + distances)
        # The code for sizes: `0` is 18, `10` is 0 and `11` is 1.
        order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1]
        yield BARE, bits("1 01" + number(lengths - 257, 5) + number(distances - 1, 5) + number(len(order) - 4, 4) + "".join(number({18: 1, 0: 2, 1: 2}.get(s, 0), 3) for s in order) + sizes + "0 1"), 1
    # A second member that copies three bytes from its own beginning, and one that copies them from the member before it. In
    # between the window moves.
    for size in (24577, 24576):
        before, own = read(f"{ROOT}/SPEC.md", 110_000), read(f"{ROOT}/src/check.rs", size)
        copied = (before + own)[-24577:][:3]
        block = b"\0" + struct.pack("<HH", size, size ^ 0xFFFF) + own + bits("1 10 0000001 11101" + "0" * 13 + "0000000")
        yield GZIP, packed(before, GZIP, 6, 0) + member(block, own + copied), 4093


def with_head(flags, data):
    """A gzip whose head has what the flags say: a note, a name, a comment, a sum of all that."""
    head = HEAD % flags + (b"\5\0extra" if flags & 4 else b"") + (b"name\0" if flags & 8 else b"") + (b"comment\0" if flags & 16 else b"")
    head += struct.pack("<H", zlib.crc32(head) & 0xFFFF) if flags & 2 else b""
    return head + packed(data, BARE, 6, 0) + struct.pack("<II", zlib.crc32(data), len(data))


def read(path, most=-1):
    with open(path, "rb") as f:
        return f.read(most)


def sound():
    """Real files in each way of packing them, and heads and ends of all kinds."""
    files = [read(p) for p in sorted(glob.glob(f"{ROOT}/tests/json/JSONTestSuite/test_parsing/*.json"))[::7]]
    files += [b"", read(f"{ROOT}/SPEC.md"), read(f"{ROOT}/src/check.rs"), read(WAVE, 1 << 21), bytes(300_000)]
    for i, data in enumerate(files):
        for j, (level, how) in enumerate(WAYS):
            wrap = (i + j) % 3
            yield wrap, packed(data, wrap, level, how), 7 if len(data) < 5000 else 4093
    spec = files[-4][:3000]
    for flags in range(33):
        yield GZIP, with_head(flags, spec), 1
    head = with_head(30, spec)
    for i in range(35):
        yield GZIP, head[:i] + bytes([head[i] ^ 1]) + head[i + 1:], 1
    yield from by_hand()
    one = packed(spec, GZIP, 6, 0)
    for behind in (b"\0", bytes(600), one, bytes(5) + one + bytes(3), one * 3, b"x", b"\x1f"):
        for wrap in (BARE, ZLIB, GZIP):
            yield wrap, (one if wrap == GZIP else packed(spec, wrap, 6, 0)) + behind, 5


def broken(chance):
    """Pieces of real files with one byte changed, or the end cut off."""
    texts = [read(f"{ROOT}/SPEC.md"), read(WAVE, 1 << 20), read(f"{ROOT}/tests/people.json")]
    while True:
        data = chance.choice(texts)
        at = chance.randrange(len(data))
        wrap, (level, how) = chance.randrange(3), chance.choice(WAYS)
        # With little memory zlib makes many short blocks, and so more heads that can break.
        whole = packed(data[at:at + chance.choice([30, 300, 3000])], wrap, level, how, chance.choice([1, 8]))
        for _ in range(40):
            changed = bytearray(whole)
            if chance.random() < 0.05:
                del changed[chance.randrange(len(changed)):]
            else:
                # Half of them near the beginning, where the codes are.
                changed[chance.randrange(min(len(changed), chance.choice([80, 1 << 20])))] ^= chance.randrange(1, 256)
            yield wrap, bytes(changed), chance.choice([1, 3, 50])


def compare(program, folder, cases):
    """How many of these both took, and what was not the same."""
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        for wrap, data, part in cases:
            f.write(struct.pack("<BII", wrap, part, len(data)) + data)
    ran = subprocess.run([*program, path], capture_output=True, text=True)
    lines = ran.stdout.splitlines()
    if ran.returncode or len(lines) != len(cases):
        return 0, [f"it ended with {ran.returncode} after {len(lines)} of {len(cases)}: {ran.stderr[:2000]}"]
    wrong, taken = [], 0
    for (wrap, data, _), line in zip(cases, lines):
        out = of_python(data, wrap)
        taken += out is not None
        if not line.startswith("err byte ") if out is None else line != f"ok {len(out)} {zlib.crc32(out)}":
            wrong.append(f"{('bare', 'zlib', 'gzip')[wrap]}, {'refused' if out is None else f'{len(out)} bytes'} by Python, here {line}: {data[:200].hex()}")
    return taken, wrong


def main(seconds):
    with tempfile.TemporaryDirectory(prefix="deflate_") as folder:
        program = os.path.join(folder, "unpack")
        subprocess.run([WAVE, "build", "--sanitize", os.path.join(ROOT, "tests", "deflate", "unpack.wave"), "-o", program], check=True)
        cases = list(sound())
        taken, wrong = compare([program], folder, cases)
        seed = random.randrange(10**9) if seconds else 0
        more, count, all_taken, end = broken(random.Random(seed)), 0, 0, time.time() + seconds
        while not wrong and (count == 0 or time.time() < end):
            some = [next(more) for _ in range(8000)]
            also, wrong = compare([program], folder, some)
            count, all_taken = count + len(some), all_taken + also
        # Without these the numbers above would say nothing.
        if not wrong and not (taken > 250 and 0 < all_taken < count / 2):
            wrong = ["too many were taken or refused"]
        print(f"{len(cases)} sound ones, of which {taken} are taken, and {count} broken ones from seed {seed}, of which {all_taken}; {len(wrong)} wrong", *wrong[:20], sep="\n")
        return bool(wrong)


if __name__ == "__main__":
    sys.exit(main(float(sys.argv[1]) if sys.argv[1:] else 0))
