#!/usr/bin/env python3
"""Recursive-descent parser for the grammar in SPEC.md. Two tokens of lookahead, no backtracking.

  parse.py SPEC.md        parse every ```lang block in a markdown file
  parse.py file.wave ...   parse source files
Interpolated "{expr}" parts of strings are parsed too.
"""
import re, sys, threading

import verdict

KEYWORDS = set("""import pub type const interface impl for struct enum copy linear derives
invariant fn access iter interrupt extern needs fails requires ensures changes audit example traps let var defer errdefer
return break continue yield assert fail par in while with else mut move if match nursery try await box
catch and or not true false fnptr""".split())
FREE = {"within", "all", "any", "test"}         # words only where they mean something, and names everywhere else
TOK = re.compile(r"""(?P<ws>[ \t\r]+|//[^\n]*)|(?P<nl>\n)|(?P<num>0x[0-9a-fA-F_]+|0b[01_]+|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)|(?P<raw>r\#*")|(?P<name>[A-Za-z_][A-Za-z0-9_]*)
|(?P<str>")|(?P<chr>'(?:\\u\{[^}\n]*\}|\\.|[^'\\\n])')
|(?P<op><<=|>>=|\|=|&=|\^=|\+%=|-%=|\*%=|\+=|-=|\*=|/=|%=|->|=>|==|!=|<=|>=|<<|>>|\+%|-%|\*%|\.\.|[-+*/%&|^~<>=(){}\[\],.:?])""", re.X)
ASSIGN = {"=", "+=", "-=", "*=", "/=", "%=", "+%=", "-%=", "*%=", "|=", "&=", "^=", "<<=", ">>="}
CONT_AFTER = ASSIGN | {",", "(", "[", "{", "->", "=>", "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "+%", "-%",
                       "*%", "==", "!=", "<", "<=", ">", ">=", "..", ".", ":", "and", "or", "not"}
CLAUSE = {"requires", "ensures", "audit", "example", "traps", "changes"}
CONT_BEFORE = CLAUSE | {"fails", "needs", "invariant", "derives", ".", "and", "or", "catch", "else"}


DEEP = 1000                                     # levels of what is a part of something else
# The first and the last of each range of characters that nobody sees.
RANGES = [(0xAD, 0xAD), (0x61C, 0x61C), (0x180E, 0x180E), (0x200B, 0x200B), (0x200E, 0x200F), (0x202A, 0x202E), (0x2060, 0x2064), (0x2066, 0x2069),
          (0x206A, 0x206F), (0xFEFF, 0xFEFF), (0xFFF9, 0xFFFB), (0xE0000, 0xE007F), (0xE0100, 0xE01EF)]
UNSEEN = re.compile("[" + "".join(f"{chr(a)}-{chr(b)}" for a, b in RANGES) + "]")


class SyntaxErr(Exception): pass


def letter_end(src, i, line):
    """Where the `\\u{…}` that begins at i ends."""
    m = re.compile(r"\\u\{([0-9a-fA-F]+)\}").match(src, i)
    if not m or int(m[1], 16) > 0x10FFFF or 0xD800 <= int(m[1], 16) < 0xE000: raise SyntaxErr(f"line {line}: not a Unicode character")
    return m.end()
def text_end(src, i, line, deep=0):
    """Where the string that begins at i ends, and the values between its braces."""
    i, values = i + 1, []
    while i < len(src) and src[i] != "\n":
        if src[i] == '"': return i + 1, values
        if src.startswith("\\u{", i): i = letter_end(src, i, line)
        elif src[i] == "\\":
            if src[i + 1:i + 2] not in "ntr\\\"'{": raise SyntaxErr(f"line {line}: unknown escape in a string")
            i += 2
        elif src[i] == "{":
            end = value_end(src, i, line, deep + 1)
            values.append(src[i + 1:end - 1]); i = end
        else: i += 1
    raise SyntaxErr(f"line {line}: this quote is never closed")
def raw_end(src, i, line):
    """Where the raw text that begins at i ends: at the first quote with as many # as stood in front."""
    start = src.index('"', i)
    if start == i + 1: raise SyntaxErr(f"line {line}: a raw text has a # on both sides")
    end = src.find('"' + src[i + 1:start], start + 1)
    if end < 0: raise SyntaxErr(f"line {line}: this raw text is never closed")
    return end + start - i
def value_end(src, i, line, deep):
    if deep > DEEP: raise SyntaxErr(f"line {line}: more than {DEEP} levels deep")
    depth = 0
    while i < len(src) and src[i] != "\n":
        c = src[i]
        if c == '"': i, _ = text_end(src, i, line, deep)
        elif c == "'":
            m = TOK.match(src, i)
            if not m: raise SyntaxErr(f"line {line}: this quote is never closed")
            i = m.end()
        else:
            m = TOK.match(src, i)
            if m and m.lastgroup == "raw": i = raw_end(src, i, line)
            elif m and m.lastgroup == "name": i = m.end()
            else: depth += (c == "{") - (c == "}"); i += 1
        if depth == 0: return i
    raise SyntaxErr(f"line {line}: `{{` in a string is never closed")


def number(s):
    """Whether it has digits, and fits in the 128 bits that clauses are worked out in."""
    base = {"0x": 16, "0b": 2}.get(s[:2], 10)
    digits = s.replace("_", "")[2 * (base != 10):]
    if base == 10 and re.search("[.eE]", s): return True
    return len(digits) < 130 and digits != "" and int(digits, base) < 2 ** 127


def lex(src, base=1):
    toks, line, i, depth = [], base, 0, []
    unseen = UNSEEN.search(src)
    if unseen: raise SyntaxErr(f"line {base + src.count(chr(10), 0, unseen.start())}: U+{ord(unseen.group()):04X} is not seen")
    while i < len(src):
        m = TOK.match(src, i)
        if not m: raise SyntaxErr(f"line {line}: unexpected character {src[i]!r}")
        i, kind, s = m.end(), m.lastgroup, m.group()
        if kind == "str": i, values = text_end(src, m.start(), line); s = src[m.start():i]
        if kind == "raw": i = raw_end(src, m.start(), line); s = src[m.start():i]
        if kind == "ws": continue
        if kind == "chr" and re.search(r"\\(?![ntr\\\"'{]|u\{)", re.sub(r"\\\\", "", s)): raise SyntaxErr(f"line {line}: unknown escape in {s}")
        if kind == "chr" and s.startswith("'\\u{"): letter_end(s, 1, line)
        if kind == "num" and "_" in s and (re.search("^(?!0x).*[.eE]", s) or "" in re.sub("^0[xb]", "", s).split("_")):
            raise SyntaxErr(f"line {line}: a `_` stands only between two digits of a whole number")
        if kind == "num" and not number(s): raise SyntaxErr(f"line {line}: no number is written like this, or is so large: {s[:40]}")
        if kind == "nl":
            line += 1
            if not (depth and depth[-1] in "([") and toks and toks[-1][0] != "nl": toks.append(("nl", "\n", line - 1))
            continue
        if kind == "op":
            if s in "([{": depth.append(s)
            elif s in ")]}" and depth: depth.pop()
        if kind == "name" and s in KEYWORDS: kind = "kw"
        toks.append((kind, s, line))
        line += s.count("\n")
    out = []                                    # drop newlines that do not end a statement
    for n, t in enumerate(toks):
        if t[0] == "nl":
            nxt = toks[n + 1][1] if n + 1 < len(toks) else ""
            if (out and out[-1][1] in CONT_AFTER and out[-1][0] in ("op", "kw")) or nxt in CONT_BEFORE: continue
        out.append(t)
    return out + [("eof", "", line)]


class Parser:
    def __init__(self, src, line=1, deep=0): self.t, self.i, self.deep, self.tall = lex(src, line), 0, deep, 0
    @property
    def cur(self): return self.t[min(self.i, len(self.t) - 1)]  # the end stays, also for who took it
    def at(self, *ss): return self.cur[1] in ss and (self.cur[0] in ("op", "kw") or self.cur[1] in FREE and self.cur[0] == "name")
    def err(self, want): raise SyntaxErr(f"line {self.cur[2]}: expected {want}, found {self.cur[1]!r}")
    def adv(self): self.i += 1; return self.t[self.i - 1]
    def opt(self, *ss): return self.adv()[1] if self.at(*ss) else None
    def eat(self, s): return self.adv()[1] if self.at(s) else self.err(repr(s))
    def level(self, more, one):
        """Reads something that is `more` levels further in. `tall` counts the levels of what was read last."""
        before, self.tall = self.tall, 0
        self.deep += more; self.fits(); read = one(); self.deep -= more
        self.tall = max(before, self.tall + more); return read
    def grown(self): self.tall += 1; self.fits()
    def fits(self):
        if self.deep + self.tall > DEEP: raise SyntaxErr(f"line {self.cur[2]}: more than {DEEP} levels deep")
    def name(self): return self.adv()[1] if self.cur[0] == "name" else self.err("a name")
    def nls(self):
        while self.cur[0] == "nl": self.adv()
    def end(self):
        if self.at("}") or self.cur[0] == "eof": return
        if self.cur[0] != "nl": self.err("end of statement")
        self.nls()
    def sep(self, close, f):
        out = []; self.nls()
        while not self.at(close):
            out.append(f()); self.nls()
            if not self.opt(","): break
            self.nls()
        self.eat(close); return out

    # items
    def file(self):
        out = []; self.nls()
        while self.cur[0] != "eof":
            if self.opt("import"): out.append(("import", self.path()))
            else: self.opt("pub"); out.append(self.item())
            self.end()
        return out
    def item(self):
        if self.opt("type"): return self.typedef()
        if self.opt("const"):
            n = self.name(); self.eat(":"); t = self.type(); self.eat("="); return ("const", n, t, self.expr())
        if self.opt("interface"):
            n = self.name(); self.eat("{"); self.nls(); hs = []
            while not self.opt("}"): hs.append(self.head()); self.end()
            return ("interface", n, hs)
        if self.opt("impl"):
            g = self.generics(); p = self.path(); self.eat("for"); t = self.type(); self.eat("{"); self.nls(); fs = []
            while not self.opt("}"): fs.append(self.fndef() if self.at("fn") else self.err("fn")); self.end()
            return ("impl", g, p, t, fs)
        if self.opt("test"):
            if self.cur[0] not in ("str", "raw"): self.err("a test name")
            return ("test", self.adv()[1], self.block())
        return self.fndef()
    def typedef(self):
        n = self.name(); g = self.generics(); self.eat("="); q = self.opt("copy", "linear", "extern"); q == "linear" and self.opt("extern")
        if self.opt("struct"):
            self.eat("{")
            def field(): self.opt("pub"); f = self.name(); self.eat(":"); return f, self.type()
            b = ("struct", self.sep("}", field))
        elif self.opt("enum"):
            self.eat("{"); b = ("enum", self.sep("}", lambda: (self.name(), self.sep(")", self.type) if self.opt("(") else [])))
        elif self.name() == "id": b = ("id",)
        else: self.err("struct, enum or id")
        d = []
        if self.opt("derives"):
            d.append(self.name())
            while self.opt(","): d.append(self.name())
        inv = []
        while self.opt("invariant"): inv.append(self.clause_expr())
        return ("type", n, g, q, b, d, inv)
    def generics(self):
        if not self.opt("["): return []
        return self.sep("]", lambda: (self.name(), self.bounds() if self.opt(":") else None))
    def bounds(self):
        b = [self.bound()]
        while self.opt("+"): b.append(self.bound())
        return b
    def bound(self): return [self.adv()[1]] if self.at("any") else self.path()
    def path(self):
        p = [self.name()]
        while self.opt("."): p.append(self.name())
        return p
    def fndef(self):
        k = self.opt("access", "iter", "interrupt", "extern")
        c_decl = k == "extern" and self.cur[0] in ("str", "raw")
        if c_decl: self.adv()
        h, cs = self.head(), []
        while self.at(*CLAUSE):
            a = self.opt("audit"); c = self.adv()[1]
            if a and c not in ("requires", "ensures"): self.err("requires or ensures after audit")
            if c == "changes":
                ps = [self.path()]
                while self.opt(","): ps.append(self.path())
                cs.append((a, c, ps)); continue
            cs.append((a, c, self.clause_expr()))
        if c_decl: return ("extern", h, cs)
        if self.at("else") and k != "extern": self.err("else only after extern fn")
        other = self.expr() if self.opt("else") else None
        self.nls(); return ("fn", k, h, cs, other, self.block())
    def head(self):
        self.eat("fn"); n = self.name(); g = self.generics(); self.eat("(")
        ps = self.sep(")", self.param); r = None
        if self.opt("->"):
            m = self.opt("mut"); t = self.type(); q = self.opt("?"); fr = []
            if self.cur[0] == "name" and self.cur[1] == "from":
                self.adv(); lent = lambda: self.opt("const") or self.path()
                fr.append(lent())
                while self.opt(","): fr.append(lent())
                if self.at("[") or self.at("("): self.err("no index and no call")
            r = (m, t, q, fr)
        return (n, g, ps, r, self.fails(), self.needs())
    def param(self): n = self.name(); self.eat(":"); return n, self.opt("mut", "move"), self.type()
    def fails(self):
        if not self.opt("fails"): return []
        f = [self.path()]
        while self.opt("|"): f.append(self.path())
        return f
    def needs(self):
        if not self.opt("needs"): return []
        self.eat("{"); return self.sep("}", lambda: [self.adv()[1]] if self.at("par") else (self.opt("await"), self.path()))
    def type(self): return self.level(1, self.type_here)
    def type_here(self):
        m = self.opt("mut", "move")
        if self.at("fn", "fnptr"):
            k = self.adv()[1]; self.eat("("); a = self.sep(")", lambda: (self.opt("mut", "move"), self.type()))
            r = self.type() if self.opt("->") else None
            return (k, m, a, r, self.fails(), self.needs() if self.at("needs") else None)
        if m: self.err("fn")
        p = [self.adv()[1]] if self.at("box") else self.path()
        return ("type", p, self.sep("]", self.type_arg) if self.opt("[") else [])

    def type_arg(self): return self.type() if self.cur[0] != "num" else self.err("a whole number") if re.fullmatch(r"\d.*[.eE].*", self.cur[1]) else self.adv()[1]

    # statements
    def block(self):
        self.eat("{"); self.nls(); out = []
        while not self.at("}"): out.append(self.stmt()); self.end()
        self.eat("}"); return ("block", out)
    def bind(self): return self.opt("mut"), self.name()
    def binds(self):
        b = [self.bind()]
        while self.opt(","): b.append(self.bind())
        return b
    def stmt(self): return self.level(1, self.stmt_here)
    def stmt_here(self):
        k = self.opt("let", "var")
        if k:
            n = self.path()
            if len(n) > 1 or self.at("("):
                self.eat("("); pat = self.sep(")", self.name)
            else: pat = self.type() if self.opt(":") else None
            self.eat("="); return (k, n, pat, self.expr())
        k = self.opt("defer", "errdefer")
        if k: return (k, self.stmt())
        if self.opt("return"): return ("return", None if self.at("}", ",") or self.cur[0] == "nl" else self.expr())
        k = self.opt("break", "continue")
        if k: return (k,)
        if self.opt("yield"): return ("yield", self.opt("mut"), self.expr())
        if self.opt("assert"): return ("assert", self.expr())
        if self.opt("fail"): return ("fail", self.expr())
        if self.opt("mut"): return ("mut", self.expr())
        wait = self.at("await") and self.t[self.i + 1][1] == "par" and self.adv()[1]
        par = self.opt("par")
        if par or self.at("for"):
            self.eat("for")
            each = not par and self.opt("await")
            b = [self.name()] if each else self.binds()
            self.eat("in"); return ("for", wait, par, each, b, self.expr(), self.block())
        if self.opt("while"): return ("while", self.expr(), self.block())
        e = self.expr()
        if self.at(*ASSIGN): return ("assign", self.adv()[1], e, self.expr())
        return ("expr", e)

    # expressions
    def expr(self):
        e = self.bin(0)
        if self.opt("catch"): e = ("catch", e, self.name(), self.block())
        elif self.at("else") and self.t[self.i + 1][1] == "{": self.adv(); e = ("else", e, self.block())
        return e
    def clause_expr(self):
        e = self.bin(0)
        if self.at("catch"): self.err("brackets around a `catch` in a clause")
        return e
    LEVELS = [("or",), ("and",), "not", ("==", "!=", "<", "<=", ">", ">="), ("..",), ("+", "-", "+%", "-%", "|", "^"),
              ("*", "/", "%", "*%", "&", "<<", ">>")]
    def bin(self, l):
        if l == len(self.LEVELS): return self.unary()
        ops = self.LEVELS[l]
        if ops == "not": return ("not", self.level(1, lambda: self.bin(l))) if self.opt("not") else self.bin(l + 1)
        return self.level(0, lambda: self.operators(l, ops))
    def operators(self, l, ops):
        e = self.bin(l + 1)
        while self.at(*ops) and not (self.at("..") and self.t[self.i + 1][1] == "]"):
            o = self.adv()[1]; e = (o, e, self.bin(l + 1)); self.grown()
            if l == 3 and any(o in w and self.at(*w) for w in (("<", "<="), (">", ">="))):
                o = self.adv()[1]; e = ("between", e, o, self.bin(l + 1)); self.grown()
            if l in (3, 4):
                if self.at(*ops): self.err("parentheses: comparisons and ranges do not chain")
                break
        return e
    def unary(self):
        k = self.opt("-", "~", "try", "await", "box", "copy", "move", "catch")
        return (k, self.level(1, self.unary)) if k else self.level(0, self.postfix)
    def postfix(self):
        e = self.level(1, self.primary)
        while True:
            if self.opt("."): e = (".", e, self.name())
            elif self.opt("["): e = ("index", e, self.sep("]", self.item_arg))
            elif self.opt("("): e = ("call", e, self.sep(")", self.arg))
            else: return e
            self.grown()
    def item_arg(self): 
        # a function type has a "(" of types after `fn`, a closure in brackets is never legal
        if self.at("fnptr", "fn", "mut", "move") or self.at("box") and self.t[self.i + 1][1] == "[": return self.type()
        if self.opt(".."): return ("..", ("num", "0"), self.bin(5))
        e = self.expr()
        return ("from", e) if self.opt("..") else e
    def arg(self):
        n = None
        if self.cur[0] == "name" and self.t[self.i + 1][1] == ":": n = self.name(); self.eat(":")
        return n, self.opt("mut"), self.expr()
    def primary(self):
        k, s, line = self.cur
        if k == "str":
            self.adv()
            for part in text_end(s, 0, line)[1]:
                if part.lstrip()[:1] in ('"', "\\"): raise SyntaxErr(f"line {line}: a `{{` in a string starts a value")
                p = Parser(part, line, self.deep); p.expr(); p.cur[0] == "eof" or p.err("end of interpolation"); self.tall = max(self.tall, p.tall)
            return ("str", s)
        # `all` and `any` begin a quantifier only in front of a name, and `is` there is the word of `if`
        quantifies = s in ("all", "any") and self.t[self.i + 1][0] == "name" and self.t[self.i + 1][1] != "is"
        if k in ("num", "chr", "raw", "name") and not quantifies: self.adv(); return (k, s)
        if self.at("true", "false", "?"): self.adv(); return ("lit", s)
        if self.opt("("): e = self.expr(); self.eat(")"); return e
        if self.at("{"): return self.block()
        if self.opt("["): return ("array", self.sep("]", self.expr))
        if self.opt("if"):
            m = self.opt("mut")
            c = self.expr(); p = None
            if self.cur[:2] == ("name", "is"): self.adv(); p = self.pattern()
            elif m: self.err("`is`")
            t = self.block(); f = None
            if self.opt("else"): f = self.level(1, self.primary) if self.at("if") else self.block()
            return ("if", c, t, f) if p is None else ("match", m, c, [([p], t), (["_"], f)])
        if self.opt("with"):
            # the second token decides binding versus bare expression
            nxt = self.t[min(self.i + 1, len(self.t) - 1)][1]
            b = []
            if self.at("mut") or nxt in ("=", ","): b = self.binds(); self.eat("=")
            e = self.expr(); body = self.block()
            return ("with", b, e, body, self.block() if self.opt("else") else None)
        if self.opt("match"):
            m = self.opt("mut", "move"); e = self.expr(); self.eat("{")
            def arm():
                p = [self.pattern()]
                while self.opt("|"): p.append(self.pattern())
                self.eat("=>")
                return p, self.stmt() if self.at("fail", "return", "break", "continue") else self.expr()
            return ("match", m, e, self.sep("}", arm))
        if self.opt("fn"):
            c = self.sep("]", lambda: (self.opt("mut", "move"), self.name())) if self.opt("[") else []
            p = self.sep(")", self.param) if self.opt("(") else []
            return ("closure", c, p, self.block())
        if self.opt("nursery"):
            size = None
            if self.opt("["): size = self.adv()[1] if self.cur[0] == "num" else self.err("a number"); self.eat("]")
            n = self.name(); w = self.expr() if self.opt("within") else None
            return ("nursery", size, n, w, self.block())
        q = self.opt("all", "any")
        if q: n = self.name(); self.eat("in"); r = self.bin(4); self.eat(":"); return (q, n, r, self.expr())
        self.err("an expression")
    def pattern(self): return self.level(1, self.pattern_here)
    def pattern_here(self):
        k, s, _ = self.cur
        if k in ("num", "str", "raw", "chr") or self.at("true", "false"): self.adv(); return ("lit", s)
        if self.opt("-"): return ("lit", "-" + self.adv()[1]) if self.cur[0] == "num" else self.err("a number")
        p = self.path()
        return ("pat", p, self.sep(")", self.pattern) if p != ["_"] and self.opt("(") else None)


def main(paths):
    n, wrong = 0, []
    for path in paths:
        text = open(path).read()
        units = [(text, 1)]
        if path.endswith(".md"):
            units = [(m.group(1), text[:m.start(1)].count("\n") + 1) for m in re.finditer(r"```lang\n(.*?)```", text, re.S)]
        for src, line in units:
            n += 1
            try: Parser(src, line).file()
            except SyntaxErr as e: wrong.append(f"{path}: {e}")
    return verdict.over(n, wrong, f"{n} units parsed, {len(wrong)} rejected")


def with_room(run):
    """A level takes a dozen calls here, and old Pythons keep them on the stack of the thread."""
    sys.setrecursionlimit(100 * DEEP); threading.stack_size(512 << 20)
    out = []
    thread = threading.Thread(target=lambda: out.append(run()))
    thread.start(); thread.join()
    return out[0]


if __name__ == "__main__": sys.exit(with_room(lambda: main(sys.argv[1:])))
