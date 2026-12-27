#!/usr/bin/env python3
"""Damages real programs and gives them to every command that reads one. None may crash, hang or say what is not so.

    python3 tools/mangle.py [SECONDS] [SEED]     # 60 seconds from a random seed; a finding is kept and named
    python3 tools/mangle.py one SEED             # the damaged program of that seed
    python3 tools/mangle.py mistakes             # lets each command answer wrongly; each must be found

`parse.py` and `wave` must accept the same texts. `fmt` keeps the tree and the comments, and changes nothing the second time.
A fix can be made by `edit`, `--fix` leaves nothing that it could still do, and neither turns a program that parses into one
that does not. What is accepted must become C that Clang accepts.

Every second program is one of ours that runs, changed as a person might: a statement is left out, there twice or elsewhere,
two names of one type change places, a number becomes an edge, a sign another one, or a body ends early. If the checker
accepts it, its tests and examples are run, interpreted and compiled, and must say the same. No change can reach files, the
network, other programs or C, since `main` does not say that it does.
"""
import functools, itertools, json, os, random, re, shutil, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import cache, parse, verdict
from verdict import told

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target/debug/wave"
JOBS = int(os.environ.get("JOBS", 2))
FOLDERS = ["src/std", "tests/run", "tests/tasks", "tests/reject", "tests/reject", "tests/remark", "tests/format", "tests/explain", "examples"]
SOURCES = [p.read_text() for f in FOLDERS for p in sorted((ROOT / f).glob("*.wave"))] + re.findall(r"```lang\n(.*?)```", (ROOT / "SPEC.md").read_text(), re.S)
# What stands in few programs or in none.
ODD = ["\0", "\t", "\r", "\r\n", "\u200b", "\u200d", "\u202e", "\u00ad", "// \U000e0041", "\"\U000e0101\"", "\"\ufe0f\"", "\u2066", "\u200f", "// \u202e", "\"\u2069\"", "\ufeff", "é", "ñame", "x²", "а", "\U0001f600", "\x7f", "'", '"', "\\", "#", "`", ";", "$", "@", "//", "r#\"", "\"#", "'\\u{d800}'", '"\\u{110000}"', "0x", "0b2", "1e999", "1__0", "1e", ".5", "5.", "9223372036854775808", "340282366920938463463374607431768211456", "''", "'ab'"]
WORDS = sorted(parse.KEYWORDS | parse.FREE) + ["..", "->", "=>", "+%", "(", ")", "[", "]", "{", "}", ",", ":", "?", "|", "=", "\n", "-", "~", "self", "result", "some", "none", "unit", "i64", "str", "main"]
# How long a command may take. One that Clang works for takes longer.
LIMIT, LONG = 60, 180


def pieces(text):
    """The text as (kind, text) without losing anything. A value inside of a text comes as pieces of its own."""
    out, i, plain = [], 0, 0
    while i < len(text):
        m = parse.TOK.match(text, i)
        kind, end = m.lastgroup, m.end()
        if kind == "str":
            end = parse.text_end(text, i, 0)[0]
            at = i
            while at < end:
                if text[at] == "\\": at += 3 if text.startswith("\\u{", at) else 2
                elif text[at] == "{":
                    close = parse.value_end(text, at, 0, 0)
                    out += [("text", text[i:at + 1]), *pieces(text[at + 1:close - 1])]
                    i = at = close - 1
                    at += 1
                else: at += 1
        elif kind == "raw": end = parse.raw_end(text, i, 0)
        out.append((kind, text[i:end]))
        i = end
    return out


class Wave:
    """The commands. `mistakes` gives one that answers wrongly."""

    def __call__(self, *args, limit=LIMIT, given=None):
        try: p = subprocess.run([WAVE, *args], capture_output=True, text=True, errors="replace", timeout=limit, input=given)
        except subprocess.TimeoutExpired: return None, "", "it does not end"
        return p.returncode, p.stdout, p.stderr


class Finding(Exception): pass


def demand(holds, what):
    if not holds: raise Finding(what)


def deep(r):
    """Something nested, repeated or drawn out, and where it stands: in a function, or outside."""
    # Both parsers have to stop at the same level.
    n = r.choice([30, 300, parse.DEEP + r.randrange(-12, 3), 3000])
    name = "n" * n
    inside = [
        f"let x = {'(' * n}1{')' * n}", f"let x = {'-' * n}1", f"let x = {'not ' * n}true", f"let x = {'[' * n}1{']' * n}", f"let x = {'{ ' * n}1{' }' * n}", f"let x = 1{' + 1' * n}", f"let x = {'1 + (' * n}1{')' * n}",
        f"{'if true { ' * n}{'}' * n}", f"if true {{ }}{' else if true { }' * n}", f"let x = {'copy ' * n}y", f"let {name} = 1", f"let x = {'9' * n}", f"let x = 0.{'3' * n}", f"let x = 1e{'9' * n}", f'let x = "{"é" * n}"',
        f'let x = "{"{1}" * n}"', f"let x = r{'#' * n}\"a\"{'#' * n}", f"let x: {'vec[' * n}i64{']' * n} = 1", f"let x = f{'(1)' * n}", f"let x = v{'[0]' * n}", f"let x = y{'.a' * n}", f"let x = {'f(' * n}1{')' * n}", f"let x = {'fn() { ' * n}1{' }' * n}",
        f"{'defer ' * n}f()", "\n".join(f"let x{i} = {i}" for i in range(n)), f"match 1 {{ {'1 | ' * n}2 => {{ }}, _ => {{ }} }}", f"let x = {'some(' * n}1{')' * n}", f"let x = {'box ' * n}1", f"let x = 1 .. {'2 ..' * 3}", f"let x = {'with a = 1 { ' * n}1{' }' * n}",
        f"let x = true{' and true' * n}", f"let x = {'try ' * n}f()", f"let x = f(){' catch _ { 1 }' * min(n, 300)}", f"let x = {'match 1 { _ => ' * n}1{', }' * n}", f"while {'{ ' * n}false{' }' * n} {{ }}", f"let x = {'fn(a: i64) { a + ' * n}1{' }' * n}",
    ]
    outside = [
        f"type deep = struct {{ a: {'option[' * n}i64{']' * n} }}", f"type wide = enum {{ {', '.join(f'v{i}' for i in range(n))} }} derives eq, show", f"fn many({', '.join(f'a{i}: i64' for i in range(n))}) needs {{}} {{ }}", f"const c: i64 = {'1 + ' * n}1", f"// {'x' * n}",
        f"type {name} = struct {{ {name}x: i64 }}", "\n".join(f"fn g{i}() needs {{}} {{ g{i + 1}() }}" for i in range(n // 10)) + f"\nfn g{n // 10}() needs {{}} {{ }}", f"fn f[{', '.join(f't{i}' for i in range(n))}]() needs {{}} {{ }}", f"type t = {'fn(' * n}i64{') needs {}' * n}",
        "\n".join(f"type s{i} = struct {{ a: s{i + 1}, b: s{i + 1} }}" for i in range(min(n, 60))) + f"\ntype s{min(n, 60)} = struct {{ a: i64 }} derives eq, show", f"const c: str = \"{'a' * n}\"", f"import {'a.' * n}b", "\n" * n,
    ]
    at = r.randrange(len(inside) + len(outside))
    return (f"\nfn hidden(y: i64, v: vec[i64]) needs {{ alloc }} {{\n    {inside[at]}\n}}\n" if at < len(inside) else f"\n{outside[at - len(inside)]}\n")


def damaged(seed):
    r = random.Random(seed)
    source = r.choice(SOURCES)
    if r.random() < 0.05: return source + deep(r)
    try: parts = [t for _, t in pieces(source)]
    except (parse.SyntaxErr, AttributeError): parts = list(source)
    for _ in range(r.choice([0, 1, 1, 1, 2, 3])):
        solid = [i for i, t in enumerate(parts) if t.strip()] or [0]
        i, how = r.choice(solid), r.randrange(12)
        if how == 0: parts[i] = ""
        elif how == 1: parts[i] += " " + parts[i]
        elif how == 2:
            j = r.choice(solid)
            parts[i], parts[j] = parts[j], parts[i]
        elif how in (3, 4): parts[i] = r.choice(WORDS)
        elif how == 5: parts.insert(i, " " + r.choice(WORDS) + " ")
        elif how == 6: parts.insert(i, r.choice(ODD))
        elif how in (7, 8):
            # Another name of the same program, which mostly parses and seldom fits.
            names = [t for t in parts if re.fullmatch(r"[a-z_]\w*", t) and t not in parse.KEYWORDS]
            here = [k for k in solid if parts[k] in names]
            if here: parts[r.choice(here)] = r.choice(names)
        elif how == 9:
            # A line of another program.
            parts.insert(i, "\n" + r.choice(r.choice(SOURCES).splitlines() or [""]) + "\n")
        elif how == 10:
            lines = "".join(parts).splitlines(keepends=True)
            k = r.randrange(len(lines) or 1)
            lines[k:k + 1] = r.choice([[], lines[k:k + 1] * 2])
            parts = lines
        else: parts = parts[:i] if r.random() < 0.3 else parts[:i] + parts[min(len(parts), i + r.randrange(2, 12)):]
        parts = parts or [""]
    return "".join(parts)


# ---- changes that a person might have made, in a program that still runs

# What a changed program may do, whatever becomes of it. The checker holds it to that, so no change can reach files, the
# network, other programs or C.
MAY = "needs { suspend, par, alloc, io.term, io.clock }"
EDGES = ["0", "1", "-1", "2", "7", "8", "63", "64", "127", "128", "255", "256", "65536", "2147483647", "4294967296", "9223372036854775807", "-9223372036854775808", "18446744073709551615"]
FLOATS = ["0.0", "-0.0", "0.1", "1.5", "1e308", "5e-324", "9007199254740993.0"]
OTHER = {"<": "<= > ==", "<=": "< >= ==", ">": ">= <", ">=": "> <=", "==": "!= <", "!=": "==", "+": "- +% *", "-": "+ -%", "*": "+ *%", "/": "* %", "%": "/ &", "+%": "+ -%", "-%": "- +%", "*%": "* +%",
         "and": "or", "or": "and", "true": "false", "false": "true", "&": "| ^", "|": "&", "^": "&", "<<": ">>", ">>": "<<", "+=": "-= +%=", "-=": "+= -%=", "break": "continue", "continue": "break", "mut": "move", "copy": "move", "move": "copy"}


def runnable(source):
    """The program with a `main` that runs one of its tests and examples, which its argument names, and how many there are."""
    kept, calls, inside = [], [], False
    for line in re.sub(r"^((?:pub )?fn )main\(", r"\1own_main(", source, flags=re.M).splitlines():
        # What a line says that goes on in the next one is left out.
        if found := re.fullmatch(r"    example (.*[^=(,])", line): calls.append(f"fn call_{len(calls)}() {MAY} {{ term.print(\"{{{found[1]}}}\") }}")
        elif re.match(r'test "', line) and line.endswith("{"): kept, calls = [*kept, f"fn call_{len(calls)}() {MAY} {{"], [*calls, ""]
        elif re.match(r'test "', line) or line.startswith("    example "): pass
        else: kept.append(line)
    text = "\n".join([*kept, "", *filter(None, calls)]) + "\n"
    if not re.search(r"^import term$", text, re.M): text = "import term\n" + text
    return text, len(calls)


def with_main(text, calls):
    return text + f"\nfn main(args: vec[string]) {MAY} {{\n" + "".join(f"    if args[1] == \"{n}\" {{ await call_{n}() }}\n" for n in calls) + "}\n"


@functools.cache
def played():
    """Those of our programs that run so, each with what may be called. A test that needs more than `MAY` is left out."""
    found, folder = [], Path(tempfile.mkdtemp(prefix="wave-played-"))
    def one(at):
        (n, (text, many)), path = at, folder / f"p{at[0]}.wave"
        calls = range(many)
        for _ in range(4):
            path.write_text(with_main(text, calls))
            code, out, _ = Wave()("check", path)
            if not code: return Wave()("fmt", path) and (path.read_text(), list(calls))
            # Nothing calls it any more, so it goes, up to the brace at the start of a line.
            bad = {int(b) for b in re.findall(r": E\d+ .*\(in `call_(\d+)`\)$", out, re.M)}
            calls = [c for c in calls if c not in bad]
            for b in bad: text = re.sub(rf"^fn call_{b}\(\).*?(?:^\}}$|\}}$(?=\nfn |\n*\Z))", "", text, count=1, flags=re.M | re.S)
            if not bad or not calls: return None
    all_ = [p for p in map(runnable, dict.fromkeys(SOURCES)) if p[1]]
    with ThreadPoolExecutor(JOBS) as pool: found = [f for f in pool.map(one, enumerate(all_)) if f and f[1]]
    shutil.rmtree(folder)
    return found


def block(lines, i):
    """Where the statement ends that begins in this line."""
    deep = lambda l: len(l) - len(l.lstrip())
    end = i + 1
    while end < len(lines) and (not lines[end].strip() or deep(lines[end]) > deep(lines[i]) or deep(lines[end]) == deep(lines[i]) and lines[end].lstrip()[:1] in ("}", ")", "]")): end += 1
    return end


def moved(r, lines):
    """A statement that is left out, there twice, somewhere else in its body, or the last of it."""
    at = [i for i, l in enumerate(lines) if re.match(r"(?: {4})+[^\s})\]]", l) and not re.match(r"\s*(?:requires|ensures|audit|invariant|traps|changes|//)", l)]
    if not at: return lines
    i = r.choice(at)
    end, deep = block(lines, i), len(lines[i]) - len(lines[i].lstrip())
    how, one = r.randrange(5), lines[i:end]
    if how == 0: return lines[:i] + lines[end:]
    if how == 1: return lines[:end] + one + lines[end:]
    # Those of the same body, or of the whole definition.
    top = max((k for k in range(i) if lines[k][:1].strip()), default=0)
    others = [k for k in at if top < k < block(lines, top) and not i <= k < end and (how == 4 or len(lines[k]) - len(lines[k].lstrip()) == deep)]
    if how == 2:
        last = max((k for k in others if k > i), default=i)
        return lines[:i] + lines[block(lines, last):]
    if not others: return lines
    k = r.choice(others)
    rest = lines[:i] + lines[end:]
    return rest[:(k if k < i else k - len(one))] + one + rest[(k if k < i else k - len(one)):]


def renamed(r, text):
    """Changes to the names, numbers and signs of one definition."""
    parts = pieces(text)
    tops = [0] + [i for i in range(1, len(parts)) if parts[i - 1][1] == "\n" and parts[i][1].strip() and parts[i][1] not in "})]"] + [len(parts)]
    k = r.randrange(len(tops) - 1)
    here = range(tops[k], tops[k + 1])
    words = [t for _, t in parts]
    names = [i for i in here if parts[i][0] == "name" and words[i] not in parse.KEYWORDS and words[i] != "main"]
    how = r.randrange(4)
    if how == 0 and (at := [i for i in here if parts[i][0] == "num"]):
        i = r.choice(at)
        words[i] = r.choice(FLOATS if re.search(r"[.e]", words[i]) and words[i][:2] != "0x" else EDGES)
    elif how == 1 and (at := [i for i in here if words[i] in OTHER]):
        i = r.choice(at)
        words[i] = r.choice(OTHER[words[i]].split())
    elif names:
        # Two whose type is written the same, where that is known.
        types = dict(re.findall(r"(\w+): (?:mut |move )?([^,(){}=\n]+)", "".join(words[i] for i in here)))
        i = r.choice(names)
        alike = [j for j in names if words[j] != words[i] and types.get(words[j]) == types.get(words[i])]
        if alike:
            j = r.choice(alike)
            words[i], words[j] = words[j], words[i] if how == 2 else words[j]
    return "".join(words)


def changed(r):
    """One of our programs that runs, a little otherwise, and what may be called in it. Of a few such the first that is accepted."""
    source, calls = r.choice(played())
    path = Path(tempfile.mkdtemp(prefix="wave-changed-")) / "p.wave"
    for _ in range(4):
        text = source
        for _ in range(r.choice([1, 1, 2, 3])):
            text = "\n".join(moved(r, text.split("\n"))) if r.random() < 0.4 else renamed(r, text)
        path.write_text(text)
        if text != source and not Wave()("check", path)[0]: break
    shutil.rmtree(path.parent)
    return text, calls


# What each side finds out in its own way, or not at the same time.
OWN = re.compile(r"out of memory|the stack is full|the interpreter has threads for")


def alike(wave, path, calls, r):
    """Runs an accepted program, interpreted and compiled."""
    binary, seed = path.with_suffix(".bin"), str(r.randrange(100))
    # Only the interpreter knows which calls led to a trap.
    said = lambda run: (*run[:2], "\n".join(l for l in run[2].split("\n") if not l.startswith("    in `")))
    ran = {n: said(wave("run", "--seed", seed, path, str(n), limit=5)) for n in r.sample(calls, min(3, len(calls)))}
    # One without an end has no other either, and would only cost time.
    ran = {n: run for n, run in ran.items() if run[0] is not None and not OWN.search(run[2])}
    if not ran: return
    code, out, err = told([WAVE, "build", path, "-o", binary, "--sanitize", *r.choice([[], ["--threads"], ["--pieces"]])], limit=LONG)
    if code == 1 and "not yet in the C backend" in err: return
    demand(code == 0, f"build ends with {code}: {out[:300]} {err[:500]}")
    for n, run in ran.items():
        other = told([binary, str(n)], limit=LIMIT, WAVE_SEED=seed)
        demand(run == other or OWN.search(other[2]), f"{n} with seed {seed}:\n  run   {str(run)[-600:]}\n  build {str(other)[-600:]}")
        seen_by["runs compared"] += 1
    binary.unlink()


def program(seed):
    """What this seed gives, and what may be called in it if it is one that runs."""
    r = random.Random(-seed)
    return (r, *changed(r)) if seed % 2 else (r, damaged(seed), [])


def sane(ran, what, codes=(0, 1)):
    code, out, err = ran
    demand(code in codes and "panicked" not in err and "internal error" not in err and "mistake in `wave`" not in err, f"{what}: ended with {code}: {out[:200]} {err[-500:]}")
    return ran


def tree(source):
    """The syntax tree, or nothing if there is none. A comma behind the last thing of a list says nothing."""
    try: return parse.Parser(source).file()
    except parse.SyntaxErr: return None


def comments(source):
    return [t.rstrip() for k, t in pieces(source) if k == "ws" and t.startswith("//")]


# Names that a parser asks for by what they are, or has a hint about.
MEANT = {"_", "is", "as", "from", "id", "raise", "throw"}


def freed(wave, path, source, r):
    """A name of the program becomes a free word, and both parsers read what they read with a name of the same length, which
    means nothing, in its place."""
    try: parts = pieces(source)
    except (parse.SyntaxErr, AttributeError): return
    names = sorted({t for k, t in parts if k == "name"})
    if not (old := [n for n in names if n not in MEANT | parse.FREE]): return
    old, word = r.choice(old), r.choice(sorted(parse.FREE - set(names)) or [""])
    plain = "z" * len(word)
    if not word or plain in source: return
    said = []
    for new in (plain, word):
        text = "".join(new if k == "name" and t == old else t for k, t in parts)
        copy = beside(path, "freed")
        copy.write_text(text, newline="")
        _, out, _ = sane(wave("dump", copy), "dump")
        said.append((tree(text), out))
    (ours, dump), (theirs, other) = said
    if ours is None: return
    put = lambda t: type(t)(map(put, t)) if isinstance(t, (list, tuple)) else t.replace(plain, word) if isinstance(t, str) else t
    demand(put(ours) == theirs, f"parse.py reads another tree where `{old}` is called `{word}`")
    demand(dump.replace(plain, word) == other, f"wave reads something else where `{old}` is called `{word}`")
    seen_by["names freed"] += 1


def records(wave, path):
    code, out, _ = sane(wave("check", "--json", path), "check --json")
    try: found = [json.loads(l) for l in out.splitlines()]
    except ValueError: raise Finding(f"check --json: this is no JSON: {out[:300]}")
    demand((code == 0) == all(d["code"] in REMARKS or not d["code"].startswith("E") for d in found), f"check --json ends with {code} and says {[d['code'] for d in found]}")
    return found


REMARKS = {"unsaid", "unused"}


def beside(path, folder):
    """A place for a copy, with the same name, since that is in the names of its definitions."""
    (path.parent / folder).mkdir(exist_ok=True)
    return path.parent / folder / path.name


def formatted(wave, path, source, seen):
    """What `fmt` does to it."""
    mine = tree(source)
    copy = beside(path, "fmt")
    copy.write_text(source, newline="")
    code, out, _ = sane(wave("fmt", copy), "fmt")
    # Some of what `parse.py` refuses is found by a later step of `wave`.
    demand(all(d["code"] != "E0002" for d in seen) == (mine is not None), f"parse.py says {'nothing' if mine else 'that it does not parse'}, and check says {[d['message'] for d in seen][:3]}")
    once = copy.read_text(newline="") if code == 0 else source
    if code == 0:
        if mine:
            demand(tree(once) == mine, "fmt changes the tree")
            demand(comments(once) == comments(source), "fmt changes a comment")
        sane(wave("fmt", copy), "fmt again", (0,))
        demand(copy.read_text(newline="") == once, "fmt changes its own layout")
        again = Counter(d["code"] for d in records(wave, copy))
        demand(again == Counter(d["code"] for d in seen), f"after fmt other mistakes are found: {again}")
        seen_by["laid out"] += 1
    copy.unlink()
    return code == 0


seen_by = Counter()


def ask(wave, path, request):
    code, out, _ = sane(wave("edit", path, given=json.dumps(request)), "edit")
    try: reply = json.loads(out)
    except ValueError: raise Finding(f"edit: this is no JSON: {out[:300]}")
    demand(reply["done"] == (code == 0), f"edit: done is {reply['done']} and it ends with {code}")
    return reply


def repaired(wave, path, source, seen, parses, r):
    """What `--fix` and the fixes that are offered do to it."""
    copy = beside(path, "fix")
    safe = lambda found: [d for d in found if any(f["class"] == "mechanical" for f in d["fixes"])]
    if safe(seen):
        copy.write_text(source, newline="")
        sane(wave("check", "--fix", copy), "check --fix")
        after = records(wave, copy)
        demand(not safe(after), f"--fix leaves what it could still fix: {safe(after)[:1]}")
        demand(not parses or not any(d["code"] == "E0002" for d in after), f"--fix breaks the syntax: {after[:1]}")
        seen_by["fixed"] += 1
    offered = [(d, f) for d in seen for f in d["fixes"] if f["ops"] and d["def"]]
    for d, f in r.sample(offered, min(2, len(offered))):
        copy.write_text(source, newline="")
        base = ask(wave, copy, {})["base"]
        ops = [op if "def" in op or "name" in op else {**op, "def": d["def"], "expect": d["def_hash"]} for op in f["ops"]]
        reply = ask(wave, copy, {"base": base, "ops": ops})
        # A name that two definitions have names neither.
        demand(reply["done"] or not parses or "there is not exactly one" in (reply["why"] or ""), f"the fix of {d['code']} `{f['note']}` cannot be made: {reply['why']}")
        if reply["done"]:
            same = lambda all_: sum((o["code"], o["message"]) == (d["code"], d["message"]) for o in all_)
            demand(same(records(wave, copy)) < same(seen), f"the fix of {d['code']} `{f['note']}` changes nothing: {d['message']}")
            seen_by["offered fixes"] += 1
    if copy.exists(): copy.unlink()


def names_in(source):
    return re.findall(r"^(?:pub )?(?:access |iter |extern )?(?:fn|type|const|interface) (\w+)", source, re.M)


def one(seed, folder, wave=Wave()):
    """What is wrong with what is said about the program of this seed."""
    r, source, calls = program(seed)
    path = folder / f"m{seed}.wave"
    path.write_text(source, newline="", errors="surrogatepass")
    try:
        code, out, _ = sane(wave("check", path), "check")
        seen = records(wave, path)
        demand((code == 0) == all(not d["code"].startswith("E") for d in seen), "check and check --json do not agree")
        parses = formatted(wave, path, source, seen)
        freed(wave, path, source, r)
        repaired(wave, path, source, seen, parses, r)
        if names := names_in(source):
            code, out, _ = sane(wave("context", path, f"m{seed}.{r.choice(names)}", "--budget", str(r.choice([0, 100, 4000]))), "context")
            demand(json.loads(out)["schema"] == 1, "context: no schema")
        if code == 0 and r.random() < 0.05 and names:
            sane(wave("facts", path, f"m{seed}.{r.choice(names)}", limit=LONG), "facts")
        if not any(d["code"].startswith("E") for d in seen):
            seen_by["accepted"] += 1
            c = path.with_suffix(".c")
            if "fn main" in source and wave("build", path, "-o", c, limit=LONG) and r.random() < 0.3:
                sane(wave("build", path, "-o", path.with_suffix(".out"), limit=LONG), "build", (0, 1, 2))
                seen_by["compiled"] += 1
            for made in (c, path.with_suffix(".out")): made.unlink(missing_ok=True)
            if calls: alike(wave, path, calls, r)
        for d in seen: seen_by[d["code"]] += 1
    except Finding as f:
        return f"{path}: {f}"
    except Exception as e:
        return f"{path}: mangle.py itself: {type(e).__name__} {e}"
    path.unlink()
    return ""


def search(seconds, first, folder, wave=Wave(), enough=8):
    played()  # once, before several ask for it
    end, seed, wrong, tried = time.time() + seconds, first, [], 0
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < enough:
            wrong += filter(None, pool.map(lambda s: one(s, folder, wave), range(seed, seed + 8 * JOBS)))
            seed, tried = seed + 8 * JOBS, tried + 8 * JOBS
    return tried, wrong


class Forgetful(Wave):
    """`fmt` that loses a comment, breaks its own layout or drops a word; `--fix` that does nothing; and so on."""

    def __init__(self, command, spoil): self.command, self.spoil = command, spoil

    def __call__(self, *args, **more):
        ran = super().__call__(*args, **more)
        return self.spoil(ran, Path(args[-1])) if all(c in args for c in self.command) else ran


def rewritten(change):
    def spoil(ran, path):
        if ran[0] == 0: path.write_text(change(path.read_text(newline="")), newline="")
        return ran
    return spoil


ROUNDS = itertools.count()
MISTAKES = [
    ("fmt loses a comment", ["fmt"], rewritten(lambda t: re.sub(r"^// .*\n", "", t, count=1, flags=re.M))), ("fmt adds a line each time", ["fmt"], rewritten(lambda t: t + "\n" * next(ROUNDS))),
    ("fmt changes an operator", ["fmt"], rewritten(lambda t: t.replace(" < ", " <= ", 1))), ("fmt accepts everything", ["fmt"], lambda ran, _: (0, "", "")),
    ("check panics about `defer`", ["check"], lambda ran, path: (2, "", "panicked") if path.exists() and "defer" in path.read_text(errors="replace") else ran),
    ("check does not end", ["check"], lambda ran, path: (None, "", "") if "while" in path.read_text(errors="replace") else ran), ("--fix does nothing", ["--fix"], lambda ran, path: path.write_text((path.parent.parent / path.name).read_text(errors="replace"), newline="") and ran),
    ("edit says no", ["edit"], lambda ran, _: (1, json.dumps({**json.loads(ran[1]), "done": False}), "")), ("build says that Clang refused", ["build"], lambda ran, _: (1, "", "a mistake in `wave`")),
    ("a program prints something else", ["run"], lambda ran, _: (ran[0], ran[1].replace("true", "false", 1), ran[2])),
    ("a program traps for another reason", ["run"], lambda ran, _: (*ran[:2], ran[2].replace("assertion", "claim", 1))),
    ("--json forgets a finding", ["--json"], lambda ran, _: (ran[0], "\n".join(ran[1].splitlines()[1:]), "")),
]


def mistakes(folder):
    missed = []
    for what, command, spoil in MISTAKES:
        tried, wrong = search(60, 1, folder, Forgetful(command, spoil), enough=1)
        print(f"{'found' if wrong else 'NOT FOUND'}: {what}, after {tried} programs" + (f"\n    {wrong[0].split(': ', 1)[1][:150]!r}" if wrong else ""), flush=True)
        if not wrong: missed.append(what)
    return bool(missed)


def main():
    if sys.argv[1:2] == ["one"]: return sys.stdout.write(program(int(sys.argv[2]))[1]) and None
    folder = Path(tempfile.mkdtemp(prefix="wave-mangle-"))
    if sys.argv[1:2] == ["mistakes"]: return mistakes(folder)
    seconds, first = float((sys.argv[1:2] or [60])[0]), int((sys.argv[2:3] or [random.randrange(10**6)])[0])
    tried, wrong = search(seconds, first, folder)
    codes = [c for c in seen_by if re.fullmatch(r"E\d+", c)]
    line = (f"from seed {first}: {tried} damaged programs, {', '.join(f'{seen_by[k]} {k}' for k in ('laid out', 'names freed', 'fixed', 'offered fixes', 'accepted', 'compiled', 'runs compared'))}, {len(codes)} error codes seen, {len(wrong)} findings")
    if not wrong: shutil.rmtree(folder)
    return verdict.over(tried, wrong, line)


if __name__ == "__main__":
    sys.exit(parse.with_room(main))
