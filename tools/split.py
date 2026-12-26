#!/usr/bin/env python3
"""Cuts a program into several files, which must do exactly what the one file does.

    python3 tools/split.py [SECONDS] [SEED]     # 60 seconds from a random seed; a finding is kept and named
    python3 tools/split.py mistakes             # spoils what it writes, and switches off checks; each must be found

Two of three programs are real ones: the library, what the tests run and the examples. The others are made up by `shapes.py`
and `fuzz.py`. Each type, function, constant and interface goes to one of a few files,
or stays in the root, so that no two import each other. An `impl` goes with its type. What nobody else uses may stay private.
Then a few lines are spoiled, one at a time, each in a way that only shows across files: a `pub` is left out, an import, or
the module in front of a name, or two files import each other. Each must be refused with the code that `SPOILS` names.
"""
import random, re, shutil, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import fuzz, holes, parse, shapes, verdict
from shapes import JOBS, WAVE, told

# The files besides the root, lowest first: each may import those before it.
MODULES = ["qa", "geo.qb", "geo.far.qc"]
BASE = [m.split(".")[-1] for m in MODULES]
WORD = re.compile(r"[A-Za-z_]\w*")
# What this tool cannot cut, since it knows names and not what they mean: a field or a variable with the name of a function,
# two things of one name, C, or a clause about what is public then. Those with large
# frames need more stack under a sanitizer.
WHOLE = set("""accessors account blink blocks calls_c child_large_frames clauses closures contracts c_pointers c_traps date dyn dyn_methods
    errdefer_again filled_elsewhere flow generics given_on_one_path given_renamed http interfaces jq json large_frames
    library library_impls lifted match_fresh may_pause null_boxes once one_name_by_type own_names par_large_frames pieces
    place_in_loop pushed_in_loops qsort raw_text routes search shapes show_own sorted_map tally text_in_place traps types usage
    variant_of words_of_the_library""".split())
ROOT = Path(__file__).resolve().parent.parent
# Two thirds of the programs are these: the library, what the tests run, and the examples.
REAL = [p for f in ["src/std", "tests/run", "examples"] for p in sorted((ROOT / f).glob("*.wave")) if p.stem not in WHOLE]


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


class Item:
    """A declaration, its names, and what it uses."""

    def __init__(self, text):
        self.text, self.pub = text, False
        self.word, self.name = re.match(r"(?:access |iter )?(\w+)\s+(?:\"|(?:\[.*?\] )?(\w+))", text).groups()
        # A test has a name that nobody else can use.
        self.name = self.name or text
        self.owner = re.search(r" for (\w+)", text)[1] if self.word == "impl" else None
        body = re.search(r"enum \{(.*)\}", text) if self.word == "type" else None
        self.variants = WORD.findall(re.sub(r"\((?:[^()]|\([^()]*\))*\)", "", body[1])) if body else []
        self.fields = set(re.findall(r"\b([a-z_]\w*):(?=\s)", text.partition(" struct {")[2])) if self.word == "type" else set()
        self.uses = {t for k, t in pieces(text) if k == "name"}


def items(source):
    parts, deep = [""], 0
    for line in source.splitlines(keepends=True):
        if deep == 0 and holes.ITEM.match(line): parts.append("")
        parts[-1] += line
        deep += line.count("{") - line.count("}")
    return [p for p in parts if p.strip()]


class Split:
    """Where each item of a program goes."""

    def __init__(self, source, seed):
        r = self.r = random.Random(seed)
        texts = items(source)
        self.imports = [t.strip() for t in texts if t.startswith("import")]
        self.items = [Item(t) for t in texts if not t.startswith("import")]
        named = {i.name: i for i in self.items if i.word != "impl" and i.name}
        self.home = {v: i for i in self.items for v in i.variants} | named
        assert len(self.home) == sum(1 + len(i.variants) for i in named.values()), "two things have one name"
        # An `impl` lives where its type does, or else its interface. Both need whatever it uses.
        self.groups = {id(i): named.get(i.owner) or named[i.name] if i.word == "impl" else i for i in self.items}
        needs = {id(i): set() for i in named.values()}
        for i in self.items:
            group = self.groups[id(i)]
            needs[id(group)] |= {id(self.home[u]) for u in i.uses if u in self.home} - {id(group)}
        self.level = {}
        order = {id(i): r.randrange(len(MODULES) + 1) for i in named.values()}
        # What a file needs lies in it or in a lower one. Going up until nothing changes also keeps circles together.
        for i in named.values():
            if i.name == "main": order[id(i)] = len(MODULES)
        while True:
            higher = {i: max([order[i]] + [order[n] for n in needs[i]]) for i in order}
            if higher == order: break
            order = higher
        self.level = {id(i): order[id(self.groups[id(i)])] for i in self.items}
        self.across = {u for i in self.items for u in i.uses if u in self.home and self.level[id(self.home[u])] != self.level[id(i)]}
        # Another file may read a field of what a function gives it, without ever naming the type.
        read = lambda i: any(i.fields & o.uses and self.level[id(o)] != self.level[id(i)] for o in self.items)
        # A call of what an interface has does not name it, so nothing here shows that another file needs it.
        for i in self.items: i.pub = i.word == "interface" or any(n in self.across for n in [i.name, *i.variants]) or r.random() < 0.5 or read(i)

    def module(self, item):
        level = self.level[id(item)]
        return BASE[level] if level < len(MODULES) else None

    def written(self, item):
        """The item with the names of other files in full."""
        here, out, before = self.level[id(item)], [], ""
        parts = pieces(item.text)
        for n, (kind, text) in enumerate(parts):
            after = next((t for k, t in parts[n + 1:] if k != "ws"), "")
            to = self.home.get(text) if kind == "name" else None
            if to and before != "." and after != ":" and self.level[id(to)] != here:
                text = f"{self.module(to)}.{to.name + '.' if text in to.variants else ''}{text}"
            if kind != "ws": before = text
            out.append(text)
        text = "".join(out)
        # A field that another file builds or reads is public, and here that is each of them.
        if item.word == "type" and item.pub and " struct {" in text:
            head, fields = text.split(" struct {", 1)
            text = head + " struct {" + re.sub(r"([{,]?\s*)\b(?:pub )?([a-z_]\w*):(?=\s)", r"\1pub \2:", fields)
        return "pub " * (item.pub and item.word != "impl") + text

    def files(self):
        """Each file by its path."""
        out = {}
        for level, name in enumerate([*MODULES, "root"]):
            mine = [self.written(i) for i in self.items if self.level[id(i)] == level]
            lines = self.imports + [f"import {m}" for m in MODULES[:level]]
            out[name.replace(".", "/") + ".wave"] = "\n".join(lines) + "\n" + "".join(mine)
        return out


def without_import(split, files):
    """A name is written with a module that the file does not import."""
    path, text, m = split.r.choice([(p, t, m) for p, t in files.items() for m in MODULES if re.search(rf"\b{m.split('.')[-1]}\.\w", re.sub(r"import .*", "", t)) and f"import {m}\n" in t])
    return {**files, path: text.replace(f"import {m}\n", "")}


def without_pub(split, files):
    """Another file uses what is private."""
    item = split.r.choice([i for i in split.items if any(n in split.across for n in [i.name, *i.variants]) and i.word != "impl"])
    path = [*MODULES, "root"][split.level[id(item)]].replace(".", "/") + ".wave"
    text = split.written(item)
    return {**files, path: files[path].replace(text, text[4:])}


def bare(split, files):
    """The module in front of a type is left out. For a function or a variant that may be right."""
    types = "|".join(i.name for i in split.items if i.word == "type" and i.name in split.across)
    path, text, at = split.r.choice([(p, t, m) for p, t in files.items() for m in re.finditer(rf"\b(?:qa|qb|qc)\.(?=(?:{types})\b(?!\.))", t)] if types else [])
    return {**files, path: text[:at.start()] + text[at.end():]}


def circle(split, files):
    return {**files, "qa.wave": "import geo.qb\n" + files["qa.wave"]}


def twice(split, files):
    path, text, m = split.r.choice([(p, t, m) for p, t in files.items() for m in MODULES if f"import {m}\n" in t])
    return {**files, path: f"import {m}\n" + text}


def like_the_library(split, files):
    path, text = split.r.choice(list(files.items()))
    return {**files, "geo/channel.wave": "pub fn one() -> i64 needs {} { 1 }\n", path: "import geo.channel\n" + text}


# What is spoiled, and the codes that may answer it.
SPOILS = [(without_import, {"E0101", "E0105"}), (without_pub, {"E0127"}), (bare, {"E0101", "E0110"}), (circle, {"E0901"}), (twice, {"E0902"}), (like_the_library, {"E0902"})]


def write(folder, files):
    for path, text in files.items():
        (folder / path).parent.mkdir(parents=True, exist_ok=True)
        (folder / path).write_text(text)
    return folder / "root.wave"


def plain(run):
    """What a run says, without the names of files. Where it traps is another line now. Work that ends compiled for the memory
    of its isolate may go on interpreted, see "Memory" in SPEC.md, so that is not told."""
    code, out, err = run
    trap = next((t for t in re.findall(r": trap: (.*)", err) if t != "out of memory: the isolate has no more than it was given"), "")
    # What is printed right in front of a name may end in a letter.
    return code, re.sub(r"q[abc]\.", "", out), re.sub(r"q[abc]\.", "", trap)


def unbound(text):
    """A program with neither comments nor `pub`, which is given out anew."""
    text = "".join(t for k, t in pieces(text) if not t.startswith("//"))
    return re.sub(r"\n\s*\n+", "\n", re.sub(r"(?m)^pub ", "", text))


def source_of(seed, folder):
    """An accepted program and the arguments to run it with, or nothing."""
    if seed % 3:
        path = folder / f"{seed}-real.wave"
        # Drawn, since counting on by the seed would leave out every third program where their number is a multiple of 3.
        path.write_text(unbound(random.Random(seed).choice(REAL).read_text()))
        return path, []
    if seed % 2:
        # A name that is something else further out would get a module in front there too.
        text = re.sub(r"\bwhole\b(?!\()", "entire", re.sub(r"\bcount\b(?=\()", "counted", fuzz.Gen(seed).program()))
        path = folder / f"{seed}-whole.wave"
        path.write_text(text)
        return (path, ["1"]) if told([WAVE, "check", path])[0] == 0 else None
    path, _, chosen, _, wrong = shapes.accepted(seed, folder)
    if wrong or not chosen: return None
    text = re.sub(r"\bbad(?=\()", "at_risk", path.read_text())
    path.write_text(text)
    return path, []


def one(seed, folder, spoil=None, env={}, wave=WAVE):
    """What was refused as it should be, and what went wrong."""
    given = source_of(seed, folder)
    if not given: return Counter(), ""
    whole, args = given
    split = Split(whole.read_text(), seed)
    files = split.files()
    if spoil: files = spoil(files)
    root = write(folder / str(seed), files)
    code, out, err = told([wave, "check", root], **env)
    # Remarks are no refusal: what is public now has more to say.
    if re.search(r": E\d+ ", out + err): return Counter(), f"{root}: refused, and {whole} is not: {out[:500]} {err[-300:]}"
    # The seed also picks which of the waiting tasks goes on.
    # A module of the library has tests and nothing to run, and `check` ran them.
    tests = [] if re.search(r"^fn main\(", whole.read_text(), re.M) else ["--tests"]
    must = (0, "", "") if tests else told([WAVE, "run", "--seed", str(seed), whole, *args])
    does = must if tests else told([wave, "run", "--seed", str(seed), root, *args], **env)
    if plain(must) != plain(does): return Counter(), f"{root}: differs from {whole}: {difference(must, does)}"
    if seed % 2:
        binary = folder / f"{seed}-bin"
        code, out, err = told([wave, "build", root, "-o", binary, "--sanitize", *tests], limit=300, **env)
        if code: return Counter(), f"{root}: does not build: {out[:300]} {err[:500]}"
        does = told([binary, *args], WAVE_SEED=str(seed))
        binary.unlink()
        if plain(must) != plain(does): return Counter(), f"{root}: compiled it differs from {whole}: {difference(must, does)}"
    kinds = Counter(built=seed % 2, ran=1)
    # In a real program a name may be that of a variable too, so nobody knows which one a file cannot do without.
    for spoiled, codes in SPOILS[3 * (seed % 3 > 0):]:
        try: other = spoiled(split, files)
        except IndexError: continue
        root = write(folder / f"{seed}-{spoiled.__name__}", other)
        code, out, err = told([wave, "check", root], **env)
        found = set(re.findall(r": (E\d+) ", out))
        if not codes & found: return Counter(), f"{root}: is refused with {found or 'nothing'}, and not with one of {codes}: {out[:300]} {err[-300:]}"
        kinds[spoiled.__name__] += 1
        shutil.rmtree(root.parent)
    shutil.rmtree(folder / str(seed))
    whole.unlink()
    return kinds, ""


def difference(a, b):
    a, b = str(plain(a)), str(plain(b))
    at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), 0)
    return f"{a[max(0, at - 60):at + 100]!r} and {b[max(0, at - 60):at + 100]!r}"


def search(seconds, first, folder, enough=5, **how):
    end, seed, kinds, wrong = time.time() + seconds, first, Counter(), []
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < enough:
            for found, text in pool.map(lambda s: one(s, folder, **how), range(seed, seed + 2 * JOBS)):
                kinds += found
                wrong += [text] if text else []
            seed += 2 * JOBS
    return kinds, wrong


def mistakes(folder):
    """Spoils a file in a way that changes what it does, and switches off what refuses a crossed name. No program here has packages."""
    import mutate
    def other_number(files): return {p: re.sub(r"\breplaced \{", "exchanged {", t) for p, t in files.items()}
    rows = [("a text is another one", {"spoil": other_number})]
    wave = mutate.build()
    rows += [(f"src/{here} is off: {line[:80]}", {"wave": wave, "env": {"MUTE": there}}) for here, (there, _), line in mutate.places() if re.search(r'"E(0127|0901|0902)"', line) and not re.search("dependency|package", line)]
    missed = []
    for what, how in rows:
        _, wrong = search(60, 1, folder, enough=1, **how)
        print(f"{'found' if wrong else 'NOT FOUND'}: {what}" + (f"\n    {wrong[0][:200]}" if wrong else ""), flush=True)
        if not wrong: missed.append(what)
    return bool(missed)


def main():
    folder = Path(tempfile.mkdtemp(prefix="wave-split-"))
    if sys.argv[1:2] == ["mistakes"]: return mistakes(folder)
    seconds, first = float((sys.argv[1:2] or [60])[0]), int((sys.argv[2:3] or [random.randrange(10**6)])[0])
    kinds, wrong = search(seconds, first, folder)
    print("refused as they must be:", ", ".join(f"{s.__name__} {kinds[s.__name__]}" for s, _ in SPOILS))
    if not wrong: shutil.rmtree(folder)
    return verdict.over(kinds["ran"], wrong, f"from seed {first}: {kinds['ran']} programs cut into {len(MODULES) + 1} files and run, {kinds['built']} of them compiled too, {len(wrong)} findings")


if __name__ == "__main__":
    sys.exit(main())
