"""What the tool `brotli` packs is unpacked by the package `brotli`, and the other way round. Broken and cut data ends in the
same way all at once and in parts, and as the tool ends. Nothing is left over by an unpacker or a packer that is closed in the middle.

  python3 tests/brotli/brotli.py          this repository and the program `wave` itself, sound and broken, under the sanitizers
  python3 tests/brotli/brotli.py SECONDS  more broken ones, for so long

`cargo build` comes first. Without the tool the package is compared with itself alone.
"""
import os, random, re, shutil, struct, subprocess, sys, tempfile, time, zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
TOOL = shutil.which("brotli")
UNPACK, MOST = 255, 1 << 26


def tool(data, *how):
    """What the tool makes of it, or None where it fails."""
    done = subprocess.run([TOOL, "-c", *how], input=data, capture_output=True)
    return done.stdout if done.returncode == 0 else None


def told(data):
    return f"ok {len(data)} {zlib.crc32(data)}"


def read(path, most=-1):
    with open(path, "rb") as f:
        return f.read(most)


def files():
    return [b"", b"a", read(f"{ROOT}/SPEC.md"), read(f"{ROOT}/tests/people.json"), read(WAVE, 1 << 20), bytes(3_000_000), random.Random(1).randbytes(100_000)]


def run(program, folder, cases, *under):
    """What it prints for each of these, or what went wrong."""
    path = os.path.join(folder, "cases")
    with open(path, "wb") as f:
        for quality, data, size, most in cases:
            f.write(struct.pack("<BIII", quality, size, most, len(data)) + data)
    done = subprocess.run([*under, program, path], capture_output=True, text=True, errors="replace")
    # What `leaks` says stands behind that.
    lines = re.findall(r"^(?:ok |err |at once ).*$|^[0-9a-f]+$", done.stdout, re.M)
    wrong = [f"ends with {done.returncode}: {(done.stdout + done.stderr)[-1500:]}"] if done.returncode or done.stderr and not under or len(lines) != len(cases) else []
    return lines, wrong + [l for l in lines if l.startswith("at once")]


def sound(program, folder):
    cases = [(q, data, size, 0) for data in files() for q, size in ((0, 4096), (5, 100_000), (9, 1 << 20), (11, 65536)) if q < 11 or len(data) < 500_000]
    lines, wrong = run(program, folder, cases)
    packed = [bytes.fromhex(l) for l in lines] if not wrong else []
    if TOOL:
        wrong += [f"the tool does not read {len(c[1])} bytes that were packed at {c[0]}" for c, p in zip(cases, packed) if tool(p, "-d") != c[1]]
    again = [(c[1], p) for c, p in zip(cases, packed)]
    again += [(data, tool(data, "-q", str(q), "-w", str(w))) for data in files() for q, w in ((1, 10), (6, 24), (11, 22)) if q < 11 or len(data) < 500_000] if TOOL else []
    # Just enough may come out, and one byte less.
    asked = [(UNPACK, p, 1 if len(p) < 3000 else 4093, most) for data, p in again for most in (len(data), len(data) - 1) if most >= 0]
    wanted = [told(data) if most == len(data) else f"err more than {most} bytes come out" for data, p in again for most in (len(data), len(data) - 1) if most >= 0]
    lines, more = run(program, folder, asked)
    return len(cases) + len(asked), wrong + more + [f"wanted {w}, got {l}" for w, l in zip(wanted, lines) if w != l], [(p, 1 << 20) for _, p in again]


def broken(whole, chance):
    data, _ = chance.choice(whole)
    changed = bytearray(data)
    if chance.random() < 0.1:
        del changed[chance.randrange(len(changed)):]
    else:
        changed[chance.randrange(min(len(changed), chance.choice([40, 1 << 20])))] ^= chance.randrange(1, 256)
    if chance.random() < 0.05:
        changed += b"\0"
    return UNPACK, bytes(changed), chance.choice([7, 50, 4096]), chance.choice([1000, MOST])


def pieces(program, folder, chance):
    """Packed pieces of real files, small enough that there can be many."""
    texts = files()[2:5]
    cases = []
    for _ in range(300):
        data = chance.choice(texts)
        at = chance.randrange(len(data))
        cases.append((chance.choice([0, 2, 5, 11]), data[at:at + chance.choice([30, 300, 3000, 30_000])], 1000, 0))
    lines, wrong = run(program, folder, cases)
    return [(bytes.fromhex(l), 0) for l in lines] if not wrong else [], wrong


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 0
    chance = random.Random(time.time_ns() if seconds else 7)
    with tempfile.TemporaryDirectory(prefix="wave_brotli_") as folder:
        program, plain = os.path.join(folder, "checked"), os.path.join(folder, "plain")
        for path, how in ((program, ["--sanitize"]), (plain, [])):
            subprocess.run([WAVE, "build", os.path.join(ROOT, "tests/brotli/main.wave"), *how, "-o", path], check=True)
        count, wrong, _ = sound(program, folder)
        whole, more = pieces(program, folder, chance)
        wrong += more
        tried, end = 0, time.time() + seconds
        while not wrong and (tried == 0 or time.time() < end):
            cases = [broken(whole, chance) for _ in range(2000)]
            lines, wrong = run(program, folder, cases)
            tried += len(cases)
            if tried == len(cases):
                # On Linux the sanitizers look for this by themselves.
                if sys.platform == "darwin":
                    for some in (cases, [(q, files()[2], 4096, 0) for q in (0, 5, 11)]):
                        wrong += run(plain, folder, some, "leaks", "-quiet", "-atExit", "--")[1]
            for (_, data, _, most), line in list(zip(cases, lines))[:100] if TOOL else []:
                there = tool(data, "-d")
                fits = there is not None and len(there) <= most
                if line != told(there) if fits else not line.startswith("err "):
                    wrong.append(f"the tool gives {there is not None and told(there)}, and the package {line}: {data.hex()[:200]}")
    print("\n".join(wrong[:20]) or f"{count} sound, {tried} broken, 0 wrong" + ("" if TOOL else ", without the tool"))
    return bool(wrong)


sys.exit(main())
