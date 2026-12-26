"""Writes the files that are read and packed, the same each time but for `text` and `program`, which grow with this repository.

    python3 experiments/formats/files.py FOLDER REPOSITORY PROGRAM
"""
import gzip, json, os, random, subprocess, sys
D, REPO, PROGRAM = sys.argv[1:4]; os.makedirs(D, exist_ok=True); r = random.Random(20261226)
WORDS = "alpha beta gamma delta café 日本 north south river stone quiet window letter market".split()
def put(name, v):
    with open(f"{D}/{name}", "wb") as f: f.write(v if isinstance(v, bytes) else json.dumps(v, ensure_ascii=False, separators=(",", ":")).encode())
def text(n): return " ".join(r.choice(WORDS) for _ in range(n))
put("numbers.json", {"type": "shape", "points": [[round(r.uniform(-180, 180), 12), round(r.uniform(-90, 90), 12)] if r.random() < .8 else [r.randrange(10 ** 6), r.randrange(-1000, 1000)] for _ in range(400_000)]})
put("short.json", [{f"k{r.randrange(300)}": text(1) for _ in range(8)} for _ in range(100_000)])
esc = lambda: "".join(r.choice(['"', "\\", "\n", "\t", "/", "é", "日", "😀", "\x01"]) if r.random() < .06 else r.choice("abcdefghijklmnopqrstuvwxyz ") for _ in range(4000))
put("long.json", [esc() for _ in range(4000)])
def deep(n):
    v = 1
    for i in range(n): v = [v, i] if i % 2 else {"in": v}
    return v
put("deep.json", [deep(100) for _ in range(6000)])
def user(i): return {"id": i, "name": text(2), "email": f"user{i}@example.com", "active": r.random() < .5, "score": round(r.random() * 100, 3), "created": f"2026-{r.randrange(1,13):02}-{r.randrange(1,29):02}T12:00:00Z", "tags": [r.choice(WORDS) for _ in range(r.randrange(5))], "place": {"lat": round(r.uniform(-90, 90), 6), "lon": round(r.uniform(-180, 180), 6), "city": None if r.random() < .1 else text(1)}, "about": text(r.randrange(20))}
put("mix.json", {"total": 60000, "next": None, "items": [user(i) for i in range(60_000)]})
put("small.json", {"total": 4, "next": None, "items": [user(i) for i in range(4)]})
source = b"".join(open(p, "rb").read() for p in sorted(subprocess.run(["git", "-C", REPO, "ls-files", "-z", "*.md", "*.rs", "*.wave", "*.py", "*.h"], capture_output=True, text=True).stdout.split("\0")) if p for p in [os.path.join(REPO, p)] if os.path.isfile(p))
put("text", source[:8_000_000]); put("program", open(PROGRAM, "rb").read()[:16_000_000]); put("random", r.randbytes(8_000_000)); put("json", open(f"{D}/mix.json", "rb").read())
for n in "text", "program", "random", "json": put(n + ".gz", subprocess.run(["gzip", "-6nc", f"{D}/{n}"], capture_output=True, check=True).stdout)
for n in sorted(os.listdir(D)): print(n, os.path.getsize(f"{D}/{n}"))
