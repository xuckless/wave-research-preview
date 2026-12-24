"""Compares how the tool reads and prints floating point with Python, which rounds correctly.

usage: floats.py COMMAND...
"""
import random
import struct
import subprocess
import sys
import tempfile

r = random.Random(1)
texts = ["5e-324", "2.4703282292062327e-324", "2.4703282292062328e-324", "2.2250738585072011e-308", "2.2250738585072014e-308", "9007199254740993", "9007199254740992.99999999999999999999", "1.7976931348623157e308", "0." + "0" * 400 + "1", "1" * 300 + "." + "7" * 3000]
for _ in range(20000):
    x = struct.unpack("d", struct.pack("Q", r.getrandbits(63)))[0]
    if x == x and x != float("inf"):
        texts += [repr(x), f"{x:.{r.randrange(25)}e}"]
    # Half way between two numbers, and just beside it.
    n = r.getrandbits(53) | 1 << 53
    texts += [str(2 * n + 1), f"{2 * n + 1}.{'0' * 20}1", f"{r.getrandbits(80)}e{r.randrange(-60, 60)}"]
texts = [t for t in texts if float(t) < 1.7e308]
with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
    f.write("\n".join(texts))
    f.flush()
    out = subprocess.run([*sys.argv[1:], "-c", ". + 0", f.name], capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
wrong = [(t, o) for t, o in zip(texts, out, strict=True) if float(t) != float(o)]
print(f"{len(texts)} numbers, {len(wrong)} rounded differently from Python")
for t, o in wrong[:5]:
    print(t, o, float(t))
sys.exit(bool(wrong))
