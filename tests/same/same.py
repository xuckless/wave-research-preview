"""What `lines` of the library says to random and to awkward input, against Python's own.

  python3 tests/same/same.py [CASES] [SEED]    so many for each function, 2000 if it is not said

`cargo build` comes first.
"""
import os, random, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))


def lines(v, how):
    most, out = int(how.split()[1]), ""
    for i, whole in enumerate(re.findall(rb"[^\n]*\n|[^\n]+$", v), 1):
        line = re.sub(rb"\r?\n$", b"", whole)
        if len(line) > most:
            return f"{out}too_long({i})"
        out += f"{i}:{line.hex()}:{whole.hex()} "
    return out


CASES = {
    "lines": (lambda: (bytes(random.choices(b"ab\xff\r\r\n\n", k=random.randint(0, 40))), f"{random.randint(1, 9)} {random.randint(3, 9)}"), lines),
}


def main():
    count, seed = [int(a) for a in sys.argv[1:]] + [2000, 1][len(sys.argv) - 1:]
    random.seed(seed)
    cases = [(f, given, str(says(*given))) for f, (make, says) in CASES.items() for given in (make() for _ in range(count))]
    raw = lambda x: x if isinstance(x, bytes) else x.encode()
    with tempfile.TemporaryDirectory(prefix="wave_same_") as tmp:
        program, asked = os.path.join(tmp, "same"), os.path.join(tmp, "asked")
        subprocess.run([WAVE, "build", os.path.join(ROOT, "tests", "same", "same.wave"), "--sanitize", "-o", program], check=True)
        with open(asked, "w") as f:
            f.writelines(" ".join(raw(x).hex() for x in (name, *given, "")[:3]) + (" " if len(given) == 0 else "") + "\n" for name, given, _ in cases)
        run = subprocess.run([program, asked], capture_output=True, text=True)
    answers = run.stdout.split("\n")[:-1]
    wrong = [(f, given, want, got) for (f, given, want), got in zip(cases, (bytes.fromhex(a).decode() for a in answers)) if want != got]
    for f, given, want, got in wrong[:20]:
        print(f"{f}{given}: Python says {want!r}, Wave {got!r}")
    print(f"{len(cases)} cases, {len(wrong)} wrong")
    if run.returncode or run.stderr or wrong or len(answers) != len(cases):
        sys.exit(f"ended with {run.returncode} after {len(answers)}: {run.stderr[-2000:]}")


main()
