"""The files that are counted, as tokens that know where they stand."""
import pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import parse

# An older version of `reference.wave`, so all that is in both would count twice.
LEFT_OUT = {"experiments/agent/change/base.wave"}
GROUPS = {"library": "src/std/", "examples": "examples/", "packages": "packages/", "experiments": "experiments/"}


class Token:
    __slots__ = ("kind", "text", "at", "end")
    def __init__(self, kind, text, at): self.kind, self.text, self.at, self.end = kind, text, at, at + len(text)
    def __repr__(self): return self.text


def tokens(src, base=0):
    """All but spaces, ends of lines and comments. A text with values in it is the text, and then the tokens of each value."""
    out, i = [], 0
    while i < len(src):
        m = parse.TOK.match(src, i)
        kind, end, values = m.lastgroup, m.end(), []
        if kind == "str": end, values = parse.text_end(src, i, 0)
        if kind == "raw": end = parse.raw_end(src, i, 0)
        if kind == "name" and m.group() in parse.KEYWORDS: kind = "kw"
        if kind not in ("ws", "nl"): out.append(Token(kind, src[i:end], base + i))
        at = i
        for v in values:
            at = src.index("{" + v + "}", at) + 1
            out += tokens(v, base + at)
        i = end
    return out


class File:
    def __init__(self, path):
        self.path, self.src = path, (ROOT / path).read_text()
        self.group = next(g for g, start in GROUPS.items() if path.startswith(start))
        self.t = tokens(self.src)
        self.pair = File.pairs(self.t)
    lex = staticmethod(tokens)
    @staticmethod
    def pairs(t):
        """For each bracket the one that belongs to it."""
        out, open_ones = {}, []
        for i, one in enumerate(t):
            if one.kind != "op": continue
            if one.text in "([{": open_ones.append(i)
            elif one.text in ")]}": j = open_ones.pop(); out[i], out[j] = j, i
        return out
    def line(self, i): return self.src.count("\n", 0, self.t[i].at) + 1
    def text(self, i, j):
        """The source from token i up to token j, without j."""
        return self.src[self.t[i].at:self.end(i, j)] if j > i else ""
    def end(self, i, j):
        """The values in a text are tokens behind it, so the last token is not always the one that reaches furthest."""
        return max(t.end for t in self.t[i:j])


def files():
    names = subprocess.run(["git", "ls-files", *(f"{start}*.wave" for start in GROUPS.values())], cwd=ROOT, capture_output=True, text=True, check=True)
    return [File(p) for p in names.stdout.split() if p not in LEFT_OUT]
