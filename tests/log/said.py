"""The lines of the module `log`: beside those of Go's log/slog where there is a Go, and whole where many write at once.

  python3 tests/log/said.py [CASES] [SEED]    3000 if it is not said

`cargo build` comes first. Nothing is fetched for Go, and what it builds is kept in target/go.
"""
import json, os, random, re, shutil, subprocess, sys, tempfile
from datetime import datetime

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))
# What lies in a text and in a name. Of 0x7f see DIFFERENT.
LETTERS = [*"abz019 =:,.\"\\{}[]/'<>&-_%", "é", "語", "😀", "\n", "\r", "\t", "\0", "\a", "\b", "\v", "\f", "\x1b[2K", "\x85", "\x9b", "\xa0", "\xad", "\u200b", "\u202e", "\u2028", "\u2066", "\u3000", "\ufeff", "\U000e0041"]
# Where the two are not the same on purpose, and each says what Go's line becomes.
DIFFERENT = {
    "Go says WARN": lambda line: re.sub(r"^((?:\{\"time\":\"[^\"]*\",\"level\":\"|time=\S* level=)WARN)", r"\1ING", line),
    "Go writes .000 for a whole second in a text": lambda line: re.sub(r"^(time=\S*)\.000Z", r"\1Z", line),
    "Go writes .5 for .500 in JSON": lambda line: re.sub(r"^(\{\"time\":\"[^\"]*\.)(\d+)Z", lambda m: m.group(1) + m.group(2).ljust(3, "0") + "Z", line),
}
# These are not asked of Go. A name that comes twice stands twice in its lines, and it writes a 0x7f as it is.


def text(most=8):
    return "".join(random.choices(LETTERS, k=random.randint(0, most)))


def pairs(names):
    out = []
    for _ in range(random.randint(0, 4)):
        kind = random.choice(["text", "text", "number", "fraction", "truth"])
        name = text(4)
        while name in names:
            name += "a"
        names.add(name)
        value = {"text": text(), "number": random.choice([0, -1, 2**63 - 1, -2**63, random.randint(-999, 999)]), "fraction": random.choice([0.5, -0.1, 1e300, 5e-324, random.random()]), "truth": random.random() < 0.5}[kind]
        out.append({"kind": kind, "name": name, "value": value})
    return out


def case():
    names = {"time", "level", "msg"}
    return {"form": random.choice(["text", "json"]), "level": random.choice(["DEBUG", "INFO", "WARN", "ERROR"]), "message": text(), "millis": random.choice([0, 1000 * random.randint(0, 10**10), random.randint(0, 10**13)]), "always": pairs(names), "fields": pairs(names)}


def meant(form, line):
    """A line of JSON as what it says, since a sign may be written in several ways. In a text a number has none of them."""
    if form == "json":
        return json.loads(line, object_pairs_hook=lambda p: p)
    return re.sub(r"(?<==)-?\d[\d.]*(e[+-]?\d+)?(?= |$)", lambda m: repr(float(m.group())) if re.search("[.e]", m.group()) else m.group(), line)


def beside_go(tmp, program, cases):
    go = shutil.which("go")
    if not go:
        return print("there is no Go here, so nothing was compared with it")
    asked = os.path.join(tmp, "asked")
    with open(asked, "w") as f:
        f.writelines(json.dumps(c) + "\n" for c in cases)
    env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
    other = os.path.join(tmp, "go")
    subprocess.run([go, "build", "-p", "1", "-o", other, os.path.join(HERE, "said.go")], check=True, env=env, cwd=tmp)
    ours, theirs = (subprocess.run([p, asked], capture_output=True, check=True, timeout=100).stdout.decode().split("\n")[:-1] for p in (program, other))
    assert len(ours) == len(theirs) == len(cases), f"{len(ours)} lines, {len(theirs)} of Go, for {len(cases)}: {ours[-1:]}"
    wrong, changed = [], dict.fromkeys(DIFFERENT, 0)
    for c, a, b in zip(cases, ours, theirs):
        for name, change in DIFFERENT.items():
            before, b = b, change(b)
            changed[name] += b != before
        if meant(c["form"], a) != meant(c["form"], b):
            wrong.append((c, a, b))
    for c, a, b in wrong[:10]:
        print(f"{c}\n  Wave {a!r}\n  Go   {b!r}")
    version = subprocess.run([go, "version"], capture_output=True, text=True, env=env).stdout.strip()
    print(f"{len(cases)} lines beside {version}, {len(wrong)} wrong. " + ", ".join(f"{name}: {n}" for name, n in changed.items()))
    assert not wrong and all(changed.values())


def together(program):
    """Each line whole, and all of them."""
    run = subprocess.run([program, "together"], stderr=subprocess.PIPE, check=True, timeout=100)
    seen = {"item": set(), "task": set()}
    for line in run.stderr.split(b"\n")[:-1]:
        said = json.loads(line)
        i = said["i"]
        assert list(said) == ["time", "level", "msg", "i", "long"] and said["long"] == ("é\n" * (i % 700) if said["msg"] == "item" else "x" * (i % 1000 % 700)), line[:200]
        datetime.fromisoformat(said["time"])
        assert i not in seen[said["msg"]], i
        seen[said["msg"]].add(i)
    assert seen == {"item": set(range(8000)), "task": set(range(8000))}
    print("16000 lines at once, each whole")


def main():
    count, seed = [int(a) for a in sys.argv[1:]] + [3000, 1][len(sys.argv) - 1:]
    random.seed(seed)
    with tempfile.TemporaryDirectory(prefix="wave_log_") as tmp:
        program = os.path.join(tmp, "said")
        subprocess.run([WAVE, "build", os.path.join(HERE, "said.wave"), "--sanitize", "-o", program], check=True)
        together(program)
        beside_go(tmp, program, [case() for _ in range(count)])


main()
