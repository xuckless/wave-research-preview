#!/usr/bin/env python3
"""Asks both engines of `pattern` what others have answers to:

- the rows that RE2 made of its own answers, from `re2-search.txt`, or from another such file that is named, which may end in .bz2
- random patterns and texts, against Python's `re`, and where there is a Go also against its `regexp`

    python3 tests/pattern/compare.py [COUNT] [SEED] [ROWS]

`cargo build` comes first. Nothing is fetched for Go, and what it builds is kept in target/go. Without a Go the rest is done.

`re2-search.txt` is from src/regexp/testdata of Go 1.27, Copyright 2009 The Go Authors, BSD licence (src/std/LICENSE-GO).
"""
import bz2, collections, itertools, json, os, random, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.append(os.path.join(ROOT, "tools"))
import cache

WAVE = os.environ.get("WAVE", os.path.join(ROOT, "target", "debug", "wave"))


def answers(program, folder, cases):
    path = os.path.join(folder, "cases.json")
    with open(path, "w") as f:
        json.dump(cases, f, ensure_ascii=False)
    return subprocess.run([program, path], check=True, capture_output=True).stdout.decode().split("\n")[:-1]


# ---- The rows of RE2

ESCAPES = {r"\a": "\a", r"\b": "\b", r"\f": "\f", r"\n": "\n", r"\r": "\r", r"\t": "\t", r"\v": "\v"}

def rows(path):
    """Pattern, text, what it is if it has to match all of the text, and the first match with its parts."""
    texts, pattern, reading, at = [], "", "", 0
    for line in (bz2.open if path.endswith(".bz2") else open)(path, "rt", encoding="utf-8", newline="\n"):
        line = line.rstrip("\n")
        if line in ("strings", "regexps"):
            texts, reading = ([] if line == "strings" else texts), line
        elif line.startswith('"'):
            said = b"".join(bytes([int(x[2:], 16)]) if len(x) == 4 else ESCAPES.get(x, x[1:]).encode() if x[0] == "\\" else x.encode() for x in re.findall(r"\\x[0-9a-f]{2}|\\.|[^\\]", line[1:-1]))
            try:
                said = said.decode()
            except UnicodeDecodeError:
                # No text here is broken.
                said = None
            if reading == "strings":
                texts.append(said)
            else:
                pattern, at = said, 0
        elif reading == "regexps" and re.match(r"[-0-9]", line):
            whole, first = line.split(";")[:2]
            # RE2 also asks in the middle of a character whether a word ends there.
            if None not in (pattern, texts[at]) and (texts[at].isascii() or r"\B" not in pattern):
                yield pattern, texts[at], whole, first
            at += 1


def as_row(answer):
    """The first match as the rows write it."""
    matches = answer.split(" ")[1:]
    return matches[0].replace(",", " ") if matches else "-"


def check_rows(program, folder, path):
    wrong, stricter, many = [], collections.Counter(), 0
    for some in itertools.batched(rows(path), 20_000):
        many += len(some)
        # `(?:…)` leaves the numbers of the parts as they are.
        ours = answers(program, folder, [[p, t] for p, t, _, _ in some] + [[rf"\A(?:{p})\z", t] for p, t, _, _ in some])
        for (p, t, whole, first), a, b in zip(some, ours, ours[len(some):]):
            if a.startswith("refused"):
                stricter[a.split("(")[0] + " " + p if "not_offered" in a else a + " " + p] += 1
            elif as_row(a) != first or as_row(b) != whole:
                wrong.append(f"{p!r} in {t!r}: {a!r} and {b!r}, and RE2 says {first!r} and {whole!r}")
    return wrong, stricter, many


# ---- Random ones

LETTERS = ["a", "b", "A", "é", "☺", "1", "_", "-", " ", r"\.", r"\n", r"\x{e9}", ".", r"\d", r"\w", r"\s", r"\W", "[ab]", "[^a]", "[a-c1]", "[é-☺]", r"[^\d_]", "[[:alpha:]-]", "[]a]", r"[^\s\w]"]
SPOTS = ["^", "$", r"\b", r"\B", r"\A", r"\z"]
TIMES = ["*", "+", "?", "{2}", "{1,2}", "{0,3}", "{2,}", "{0}"]


def random_pattern(depth, plain):
    """If `plain`, nothing that may be empty is repeated: there Python goes its own way."""
    kind = random.random()
    if depth == 0 or kind < 0.35:
        return random.choice(SPOTS if random.random() < 0.12 else LETTERS)
    if kind < 0.6:
        return "".join(random_pattern(depth - 1, plain) for _ in range(random.randint(1, 3)))
    if kind < 0.72:
        return "(?:" + "|".join(random_pattern(depth - 1, plain) for _ in range(random.randint(2, 3))) + ")"
    if kind < 0.86:
        return random.choice(["(", "(?:", "(?i:"]) + random_pattern(depth - 1, plain) + ")"
    inner = random_pattern(depth - 1, plain)
    if plain:
        try:
            if re.compile(python_of(inner), re.ASCII).fullmatch("") or any(s in inner for s in ("^", "$", r"\b", r"\B", r"\A", r"\z")):
                return inner
        except re.error:
            return inner
    return random.choice(["(", "(?:"]) + inner + ")" + random.choice(TIMES) + random.choice(["", "", "?"])


def random_text():
    return "".join(random.choice("aaabbbA1_-. \né☺c") for _ in range(random.choice([0, 1, 3, 6, 12])))


def python_of(p):
    p = p.replace(r"\x{e9}", "é").replace("[[:alpha:]-]", "[a-zA-Z-]").replace("[]a]", r"[\]a]").replace(r"\z", r"\Z")
    # Python's `$` also stands in front of a last line end.
    return re.sub(r"(?<!\\)\$", r"\\Z", p) if "(?m" not in p else p


def python_says(p, t):
    """All matches as Go counts them: one that is empty does not come right behind another."""
    try:
        made = re.compile(python_of(p), re.ASCII)
    except re.error:
        return None
    at, last, out = 0, -1, []
    place = [len(t[:i].encode()) for i in range(len(t) + 1)]
    while at <= len(t) and (m := made.search(t, at)):
        if m.start() != m.end() or m.start() != last:
            out.append(",".join("-" if a < 0 else f"{place[a]}-{place[b]}" for a, b in m.regs))
        last = m.end()
        at = max(at + 1, m.end())
    return " ".join([str(made.search(t) is not None)[0].lower() + str(made.search(t) is not None)[1:]] + out)


def check_random(program, go, folder, count):
    wrong, cases, plain = [], [], []
    for _ in range(count):
        plain.append(random.random() < 0.5)
        p = random.choice(["", "", "(?i)", "(?m)", "(?s)", "(?im)"]) + random_pattern(4, plain[-1])
        cases.append([p, random_text() if random.random() < 0.8 else random_text() * 5])
    ours, theirs = answers(program, folder, cases), answers(go, folder, cases) if go else None
    for i, ((p, t), said) in enumerate(zip(cases, ours)):
        if go and said.split(" ")[0] != theirs[i].split(" ")[0] or go and not said.startswith("refused") and said != theirs[i]:
            wrong.append(f"{p!r} in {t!r}: {said!r}, and Go says {theirs[i]!r}")
        if plain[i] and "(?m)" not in p and "(?im)" not in p and not said.startswith("refused"):
            python = python_says(p, t)
            if python is not None and python != said:
                wrong.append(f"{p!r} in {t!r}: {said!r}, and Python says {python!r}")
    return wrong, sum(said.startswith("refused") for said in ours)


def main():
    count, seed = [int(x) for x in sys.argv[1:3] + ["4000", "1"][len(sys.argv[1:3]):]]
    random.seed(seed)
    path = sys.argv[3] if len(sys.argv) > 3 else os.path.join(HERE, "re2-search.txt")
    with tempfile.TemporaryDirectory() as folder:
        program, go = os.path.join(folder, "wave"), shutil.which("go") and os.path.join(folder, "go")
        subprocess.run([WAVE, "build", os.path.join(HERE, "ask.wave"), "-o", program] + ([] if len(sys.argv) > 3 else ["--sanitize"]), check=True)
        if go:
            env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
            subprocess.run([shutil.which("go"), "build", "-p", "1", "-o", go, os.path.join(HERE, "ask.go")], check=True, env=env, cwd=folder)
        wrong, stricter, many = check_rows(program, folder, path)
        others, refused = check_random(program, go, folder, count)
    wrong += others
    print("\n".join(wrong[:20]))
    print(f"{many} rows of RE2 and {count} random ones, {len(wrong)} wrong" + ("" if go else "; there is no Go here, so nothing was compared with it"))
    print(f"refused: {refused} random ones, and of the rows {sum(stricter.values())}: {', '.join(sorted(stricter)[:12])}")
    sys.exit(bool(wrong))


main()
