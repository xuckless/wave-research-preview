#!/usr/bin/env python3
"""What is written again and again, and what a shorter form of it would save.

  count.py                 the table: each pattern alone, and at the end those that hide nothing, one after the other
  count.py --all PATTERN   every place of one pattern, and what would stand there

Each pattern is a function that finds its places and says what would stand there instead. The saving is not guessed: the change is
made to the text of the file, in memory, and lines, words and tokens are counted before and after. A line counts if something is on
it, a word is what stands between spaces, and a token is one of the grammar, not one of a language model. Comments are left alone.
"""
import re, sys

from source import GROUPS, File, files

RULES = []


def rule(form, hides=None):
    """`hides` says why the form is out, or None."""
    def keep(find): RULES.append((find.__name__, form, hides, find)); return find
    return keep


# ---- Finding one's way in the tokens

def is_(f, i, *texts): return 0 <= i and i + len(texts) <= len(f.t) and all(f.t[i + k].text == s for k, s in enumerate(texts))
def words(f, i, j): return [t.text for t in f.t[i:j]]


def start_of(f, i):
    """Where the value begins whose last token is i: a name or a call with all that is in front of its dots and brackets."""
    while True:
        if f.t[i].text in (")", "]") and i in f.pair:
            i = f.pair[i]
            before = f.t[i - 1]
            if before.kind == "name" or before.text in (")", "]"): i -= 1; continue
            return i
        if is_(f, i - 1, ".") and f.t[i].kind in ("name", "num"): i -= 2; continue
        break
    while f.t[i - 1].text in ("await", "try"): i -= 1
    return i


def operand(f, i, step):
    """The other end of a sum that has i at one end, without comparisons."""
    last, wants = i - step, True
    while 0 <= i < len(f.t):
        t = f.t[i]
        if wants:
            if t.text in ("(", "[", ")", "]") and i in f.pair and (f.pair[i] - i) * step > 0:
                i = f.pair[i]
            elif t.kind not in ("name", "num", "chr", "str"): break
            last, i, wants = i, i + step, False
            # What belongs to the same value without a sign between.
            while step > 0 and f.t[i].text in ("(", "[") and i in f.pair: last, i = f.pair[i], f.pair[i] + 1
            if step < 0 and f.t[last].text in ("(", "[") and f.t[i].kind == "name": last, i = i, i - 1
        elif t.text in (".", "+", "-", "*", "/", "%"): i, wants = i + step, True
        else: break
    return last


def arms(f, i):
    """Of the `match` at i: where its value begins and ends, its arms as (pattern, end, body, end), and the brace that closes it."""
    j = begin = i + 1 + is_(f, i + 1, "move") + is_(f, i + 1, "mut")
    while f.t[j].text != "{":
        if f.t[j].text == "catch" and is_(f, j + 2, "{"): j = f.pair[j + 2]
        elif f.t[j].text in ("(", "["): j = f.pair[j]
        j += 1
    close, out, k = f.pair[j], [], j + 1
    while k < close:
        arrow = k
        while f.t[arrow].text != "=>": arrow = f.pair[arrow] + 1 if f.t[arrow].text in "([" else arrow + 1
        end = arrow + 1
        while end < close and f.t[end].text != ",": end = f.pair[end] + 1 if f.t[end].text in ("(", "[", "{") else end + 1
        out.append((k, arrow, arrow + 1, end)); k = end + 1
    return begin, j, out, close


def functions(f):
    """Each function with a name: the tokens of `fn`, its parameters, its `needs` and that one's end, its body and that one's end."""
    for i, t in enumerate(f.t):
        if t.text != "fn" or f.t[i + 1].kind != "name": continue
        j = i + 2
        if is_(f, j, "["): j = f.pair[j] + 1
        params = j
        j = f.pair[j] + 1
        while f.t[j].text not in ("needs", "{"): j = f.pair[j] + 1 if f.t[j].text in ("(", "[") else j + 1
        needs, after = (j, f.pair[j + 1] + 1) if f.t[j].text == "needs" else (j, j)
        k = after
        while k < len(f.t) and f.t[k].text != "{" and f.t[k].text not in ("fn", "pub", "type", "test"): k = f.pair[k] + 1 if f.t[k].text in ("(", "[") else k + 1
        if k < len(f.t) and f.t[k].text == "{": yield i, params, needs, after, k, f.pair[k]


def tests(f):
    for i, t in enumerate(f.t):
        if t.text == "test" and f.t[i + 1].kind == "str" and is_(f, i + 2, "{"): yield i + 2, f.pair[i + 2]


def around(f):
    """For each token the bracket that it is in."""
    out, open_ones = [], []
    for i, t in enumerate(f.t):
        if i in f.pair and f.pair[i] < i: open_ones.pop()
        out.append(open_ones[-1] if open_ones else -1)
        if i in f.pair and f.pair[i] > i: open_ones.append(i)
    return out


def calls(f):
    """The opening brackets of calls, which are not those of parameters, patterns or types."""
    heads = {i for i, t in enumerate(f.t) if t.text == "(" and (is_(f, i - 2, "fn") or is_(f, i - 1, "fn") or is_(f, i - 1, "fnptr")
             or is_(f, i - 1, "]") and (is_(f, f.pair[i - 1] - 1, "fn") or is_(f, f.pair[i - 1] - 2, "fn")))}
    return {i for i, t in enumerate(f.t) if t.text == "(" and i not in heads and f.t[i - 1].kind == "name" or t.text == "(" and i not in heads and f.t[i - 1].text == "]"}


# ---- The patterns. Each gives (from token, to token, what stands there instead).

LEAVES = {"return", "fail", "break", "continue"}


def value_or(f):
    """(from, to, value, other way, whether that leaves) for `match v { some(x) => x, none => … }` and `with x = v { x } else { … }`."""
    for i, t in enumerate(f.t):
        if t.text == "match":
            begin, end, a, close = arms(f, i)
            if len(a) == 2 and is_(f, a[1][0], "some") and is_(f, a[0][0], "none"): a.reverse()
            if len(a) != 2 or not is_(f, a[0][0], "some", "(") or words(f, a[1][0], a[1][1]) not in (["none"], ["_"]): continue
            name = f.t[a[0][0] + 2].text
            body = [w for w in words(f, a[0][2], a[0][3]) if w not in ("{", "}")]
            if a[0][1] - a[0][0] != 4 or body != [name]: continue
            other, last = a[1][2], a[1][3]
        elif t.text == "with" and is_(f, i + 2, "="):
            end = i + 3
            while f.t[end].text != "{": end = f.pair[end] + 1 if f.t[end].text in ("(", "[") else end + 1
            close, begin = f.pair[end], i + 3
            if words(f, end + 1, close) != [f.t[i + 1].text] or not is_(f, close + 1, "else", "{"): continue
            other = close + 2; last = close = f.pair[other]; last += 1
        else: continue
        inside = other + 1 if is_(f, other, "{") else other
        leaves = f.t[inside].text in LEAVES or is_(f, other, "{") and any(w in LEAVES for w in words(f, other, last))
        text = f.text(other, last)
        yield i, close + 1, f"{f.text(begin, end)} else {text if text.startswith('{') else '{ ' + text + ' }'}", leaves


@rule("let x = f() else { return }")
def option_or_leave(f): return [(a, b, s) for a, b, s, leaves in value_or(f) if leaves]


@rule("f() else { 0 }")
def option_or_value(f): return [(a, b, s) for a, b, s, leaves in value_or(f) if not leaves]


@rule("if v is some(x) { … }")
def match_of_one(f):
    for i, t in enumerate(f.t):
        if t.text != "match": continue
        begin, end, a, close = arms(f, i)
        if len(a) != 2: continue
        if words(f, a[0][2], a[0][3]) == ["{", "}"]: a.reverse()
        if words(f, a[1][2], a[1][3]) != ["{", "}"] or is_(f, i - 1, "="): continue
        body = f.text(a[0][2], a[0][3])
        yield i, close + 1, f"if {f.text(i + 1, end)} is {f.text(a[0][0], a[0][1])} {body if body.startswith('{') else '{ ' + body + ' }'}"


@rule("v is some(_)")
def match_to_truth(f):
    for i, t in enumerate(f.t):
        if t.text != "match": continue
        begin, end, a, close = arms(f, i)
        if len(a) != 2 or {f.t[x[2]].text for x in a} != {"true", "false"} or any(x[3] - x[2] != 1 for x in a): continue
        yield i, close + 1, ("" if f.t[a[0][2]].text == "true" else "not ") + f"{f.text(i + 1, end)} is {f.text(a[0][0], a[0][1])}"


def caught(f, begin, end, fits):
    """Each `f() catch e { … }` between two tokens whose block fits, as `try f()`."""
    for i in range(begin, end):
        if f.t[i].text != "catch" or not is_(f, i + 2, "{") or f.t[i + 1].kind != "name": continue
        if not fits(f.t[i + 1].text, i + 3, f.pair[i + 2]): continue
        first = start_of(f, i - 1)
        yield first, f.pair[i + 2] + 1, "try " + f.text(first, i)


@rule("try f(), and the test fails with what is wrong")
def catch_in_a_test(f):
    def fits(name, i, j):
        said = words(f, i, j)
        return said[:2] == ["assert", '"{' + name + '}"'] and said[-1] == '""' or said in (["return"], ["assert", "false"], ["assert", "false", "return"])
    for begin, end in tests(f): yield from caught(f, begin, end, fits)


def told(f, whole):
    def fits(name, i, j):
        if not (is_(f, i, "term", ".", "print", "(") or is_(f, i, "term", ".", "print_error", "(")): return False
        after = words(f, f.pair[i + 3] + 1, j)
        return (f.t[i + 4].text == '"{' + name + '}"') == whole and after in ([], ["return"], ["return", "1"], ["return", "2"])
    for i, _, _, _, body, end in functions(f):
        if f.t[i + 1].text == "main": yield from caught(f, body, end, fits)


@rule("main … fails e, try f(): it prints the error and gives 1")
def told_by_main(f): return told(f, True)


@rule("the same, with words in front of the error", "the words, so it stays as it is")
def told_by_main_in_words(f): return told(f, False)


@rule("reader(most:, separator:)")
def field_named_twice(f):
    inside, real = around(f), calls(f)
    for i, t in enumerate(f.t):
        if t.text == ":" and f.t[i - 1].kind == "name" and is_(f, i + 1, f.t[i - 1].text) and inside[i] in real and f.t[i + 2].text in (",", ")"):
            yield i - 1, i + 2, f.t[i - 1].text + ":"


EMPTY = ('""', "0", "[]", "none", "false")


@rule('program(name: "x", ..), and the rest is empty', "that a field was forgotten, also one that is new")
def field_with_nothing(f):
    for i in sorted(calls(f)):
        parts, k, close = [], i + 1, f.pair[i]
        while k < close:
            end = k
            while end < close and f.t[end].text != ",": end = f.pair[end] + 1 if f.t[end].text in ("(", "[", "{") else end + 1
            parts.append((k, end)); k = end + 1
        if not parts or any(not is_(f, a + 1, ":") for a, _ in parts): continue
        full = [f.text(a, b) for a, b in parts if f.text(a + 2, b) not in EMPTY]
        # Two at least: with one of them `..` is hardly shorter.
        if len(parts) - len(full) >= 2: yield i, close + 1, "(" + ", ".join(full + [".."]) + ")"


@rule("v[a..]")
def range_to_the_end(f):
    for i, t in enumerate(f.t):
        if t.text != "[" or i == 0 or f.t[i - 1].kind != "name" and f.t[i - 1].text not in (")", "]"): continue
        close, base = f.pair[i], words(f, start_of(f, i - 1), i)
        end = ["..", "len", "(", *base, ")"]
        if words(f, max(i, close - len(end)), close) == end: yield close - len(end), close, ".."


@rule("v[..b]")
def range_from_the_start(f):
    for i, t in enumerate(f.t):
        if t.text == "[" and i and (f.t[i - 1].kind == "name" or f.t[i - 1].text in (")", "]")) and is_(f, i + 1, "0", ".."): yield i + 1, i + 3, ".."


@rule("a <= x < b")
def between(f):
    for i, t in enumerate(f.t):
        if t.text != "and": continue
        right = i + 1
        mid = operand(f, right, 1) + 1
        if f.t[mid].text not in ("<", "<="): continue
        x, last = words(f, right, mid), operand(f, mid + 1, 1)
        first = operand(f, i - 1, -1)
        sign = f.t[first - 1].text
        if sign not in ("<", "<=", ">", ">="): continue
        begin = operand(f, first - 2, -1)
        if sign in ("<", "<=") and words(f, first, i) == x: low, middle, how = f.text(begin, first - 1), f.text(first, i), sign
        elif sign in (">", ">=") and words(f, begin, first - 1) == x: low, middle, how = f.text(first, i), f.text(begin, first - 1), "<" + sign[1:]
        else: continue
        yield begin, last + 1, f"{low} {how} {middle} {f.t[mid].text} {f.text(mid + 1, last + 1)}"


@rule("c in ['a', 'b']")
def one_of(f):
    done = -1
    for i, t in enumerate(f.t):
        if i <= done or t.text not in ("==", "!="): continue
        join = "or" if t.text == "==" else "and"
        begin = operand(f, i - 1, -1)
        x, these, at = words(f, begin, i), [], i
        while True:
            end = operand(f, at + 1, 1) + 1
            if end <= at + 1: break
            these.append(f.text(at + 1, end))
            if is_(f, end, join, *x, t.text): at = end + len(x) + 1
            else: break
        if len(these) < 2: continue
        done = end
        yield begin, end, ("" if join == "or" else "not ") + f"{f.text(begin, i)} in [{', '.join(these)}]"


@rule("var v = [], with the type of what is put in first", "no effect, but the type, which one then has to look for")
def empty_list(f):
    for i, t in enumerate(f.t):
        if is_(f, i, "vec", ".", "new", "["): yield i, f.pair[i + 3] + 3, "[]"
        if t.text in ("let", "var") and is_(f, i + 2, ":", "vec", "["):
            close = f.pair[i + 4]
            if is_(f, close + 1, "=", "[", "]"): yield i + 2, close + 1, ""


@rule("v[n], for a whole number of any type")
def index_of_i64(f):
    for i, t in enumerate(f.t):
        if t.text == "[" and is_(f, i + 1, "i64", "(") and f.pair[i + 2] + 1 == f.pair[i]: yield i + 1, f.pair[i], f.text(i + 3, f.pair[i] - 1)


@rule("nothing: a function without `needs` needs nothing, and is refused if it does")
def needs_nothing(f):
    for i, _, needs, after, _, _ in functions(f):
        if words(f, needs, after) == ["needs", "{", "}"]: yield needs, after, ""


@rule("nothing, for what allocates and does nothing else", "an allocation")
def needs_alloc(f):
    for i, _, needs, after, _, _ in functions(f):
        if words(f, needs, after) == ["needs", "{", "alloc", "}"]: yield needs, after, ""


@rule("needs files, with one line that says what `files` are", "effects, which then stand elsewhere")
def needs_said_before(f):
    seen = {}
    for i, _, needs, after, _, _ in functions(f):
        clause = f.text(needs + 1, after)
        if clause.count(",") < 1: continue
        if clause in seen: yield needs + 1, after, "files"
        seen[clause] = i


@rule("fails, with the one error of the module", "which failure it is, though not that there is one")
def fails_said_before(f):
    found = [i for i, t in enumerate(f.t) if t.text == "fails" and f.t[i + 1].kind == "name" and f.t[i + 2].text in ("needs", ".")]
    seen = set()
    for i in found:
        end = i + 2
        while f.t[end].text == ".": end += 2
        name = f.text(i + 1, end)
        if name in seen and f.t[end].text == "needs": yield i + 1, end, ""
        seen.add(name)


def marked(f, word):
    inside, real = around(f), calls(f)
    for i, t in enumerate(f.t):
        if t.text == word and inside[i] in real and f.t[i - 1].text in ("(", ","): yield i, i + 1, ""


@rule("f(x)", "that x is gone afterwards; for a file or a lock also where it ends")
def move_in_a_call(f): return marked(f, "move")


@rule("f(x)", "that x is changed")
def mut_in_a_call(f): return marked(f, "mut")


@rule("f(x)", "a copy and an allocation")
def copy_in_a_call(f): return marked(f, "copy")


@rule("return x", "nothing, but `none` and an option in an option are then hard to tell")
def return_some(f):
    for i, t in enumerate(f.t):
        if is_(f, i, "return", "some", "("): yield i + 1, f.pair[i + 2] + 1, f.text(i + 3, f.pair[i + 2])


@rule("read line: i64, a field that others may read and not change")
def function_for_a_field(f):
    fields = {f.t[i].text for i in range(len(f.t) - 1) if f.t[i].kind == "name" and is_(f, i + 1, ":")}
    for i, params, needs, after, body, end in functions(f):
        if not is_(f, i - 1, "pub") or f.pair[params] - params < 4: continue
        name = f.t[params + 1].text
        said = words(f, body + 1, end)
        if len(said) == 3 and said[:2] == [name, "."] and said[2] in fields: yield i - 1, end + 1, "read"


@rule("let unpacker(state, ..) = move u")
def fields_let_go(f):
    for i, t in enumerate(f.t):
        if t.text != "let" or f.t[i + 1].kind != "name": continue
        p = i + 2
        while f.t[p].text in (".", "["): p = p + 2 if f.t[p].text == "." else f.pair[p] + 1
        if f.t[p].text != "(": continue
        names = [t.text for t in f.t[p + 1:f.pair[p]] if t.kind == "name"]
        first = next((k for k, n in enumerate(names) if n != "_"), len(names))
        last = next((k for k, n in enumerate(reversed(names)) if n != "_"), 0)
        if max(first, last) < 2: continue
        yield p, f.pair[p] + 1, "(" + ", ".join([".."] + names[first:] if first > last else names[:len(names) - last] + [".."]) + ")"


@rule("fs.read_text(path), a function of the library")
def reads_a_whole_file(f):
    for i, _, needs, after, body, end in functions(f):
        said = words(f, body + 1, end)
        if said[:1] != ["var"] or said[2:8] != ["=", "try", "await", "fs", ".", "open"] or "defer" not in said or said.count("read_all") != 1: continue
        # Nothing but that, or its lines.
        if len(said) <= 39: yield i - is_(f, i - 1, "pub"), end + 1, ""


@rule("for step in csv.steps(mut r, mut f)", "a wait and an exit, if nothing at the loop says `await` and `try`")
def loop_of_a_reader(f):
    for i, t in enumerate(f.t):
        if t.text != "while" or not is_(f, i + 1, "true", "{", "match"): continue
        begin, end, a, close = arms(f, i + 3)
        less = [x for x in a if f.t[x[0]].text.split(".")[-1] in ("more", "over") and x[1] - x[0] == 1]
        if not any(f.t[x[0]].text == "more" and "give" in words(f, x[2], x[3]) for x in less): continue
        kept = [f.text(x[0], x[3]) for x in a if x not in less]
        yield i, f.pair[i + 2] + 1, f"for step in {f.text(begin, end)} {{\n" + ",\n".join(kept) + "\n}"


# ---- What is asked for and saves nothing, or could not be counted by a change

def one_value(f, params):
    end = params + 4
    return f.pair[params] == (f.pair[end] + 1 if is_(f, end, "[") else end)


def wishes(all_of):
    in_tests = lambda f: [k for a, b in tests(f) for k in range(a, b)]
    asserts, told, invariants, whole, readers = 0, [], 0, [], []
    for f in all_of:
        lines, tested, uses = f.src.split("\n"), set(in_tests(f)), {}
        for i, t in enumerate(f.t):
            if t.text == "invariant": invariants += 1
            if t.text == "json" and is_(f, i - 1, "import"): readers.append(f.path)
            if t.kind == "name" and is_(f, i + 1, "(") and not is_(f, i - 1, "fn"): uses.setdefault(t.text, []).append((i in tested, is_(f, i - 1, "assert")))
            if t.text == "assert" and i not in tested:
                asserts += 1
                if f.line(i) > 1 and lines[f.line(i) - 2].strip().startswith("//"): told.append(f"{f.path}:{f.line(i)}")
        types = {f.t[i + 1].text for i, t in enumerate(f.t) if t.text == "type"}
        for i, params, needs, _, _, _ in functions(f):
            name = f.t[i + 1].text
            # It says whether one value of a type of this file is sound, and nobody asks but tests.
            if words(f, f.pair[params] + 1, needs) == ["->", "bool"] and f.t[params + 3].text in types and one_value(f, params) and uses.get(name) \
               and all(t for t, _ in uses[name]) and any(a for _, a in uses[name]): whole.append(f"{f.path}:{f.line(i)} {name}")
    print(f"\nassert outside of tests: {asserts}, with a comment right above that says why: {len(told)}  {'  '.join(told[:3])}")
    print(f"invariants: {invariants}; functions that only tests ask whether a value is whole: {len(whole)}  {'  '.join(whole)}")
    print(f"files that import json: {len(readers)}  {'  '.join(readers)}")


# ---- What it saves

class Text(File):
    """A file after a change."""
    def __init__(self, before, src):
        self.path, self.src, self.group = before.path, src, before.group
        self.t = File.lex(src); self.pair = File.pairs(self.t)


def size(f): return sum(bool(l.strip()) for l in f.src.split("\n")), len(f.src.split()), len(f.t)


def changed(f, find):
    """The file with every place of a pattern rewritten, and those places. What lies inside of another one waits."""
    edits, last = [], 0
    for a, b, s in sorted(find(f), key=lambda e: (e[0], -e[1])):
        if a >= last: edits.append((a, b, s)); last = b
    out, at = [], 0
    for a, b, s in edits:
        start, end = f.t[a].at, f.end(a, b)
        if s == "" and f.src[start - 1:start] == " ": start -= 1
        out += [f.src[at:start], s]; at = end
    return (Text(f, "".join(out) + f.src[at:]) if edits else f), edits


def table(all_of):
    whole = {g: [sum(x) for x in zip(*(size(f) for f in all_of if f.group == g))] for g in GROUPS}
    for g, (l, w, t) in whole.items(): print(f"{g:12} {sum(f.group == g for f in all_of):4} files {l:7} lines {w:7} words {t:7} tokens")
    everything = sum(v[2] for v in whole.values())
    rows = []
    for name, form, hides, find in RULES:
        saved, by, places = [0, 0, 0], dict.fromkeys(GROUPS, 0), []
        for f in all_of:
            new, edits = changed(f, find)
            if not edits: continue
            less = [a - b for a, b in zip(size(f), size(new))]
            saved = [a + b for a, b in zip(saved, less)]
            by[f.group] += less[2]
            places += [f"{f.path}:{f.line(a)}" for a, _, _ in edits]
        rows.append((saved, name, form, hides, by, places))
    rows.sort(key=lambda r: -r[0][2])
    print(f"\n{'':24}{'places':>7}{'lines':>7}{'words':>7}{'tokens':>8}{'%':>6}  {''.join(f'{g:>12}' for g in GROUPS)}")
    for (l, w, t), name, form, hides, by, places in rows:
        print(f"{name:24}{len(places):7}{l:7}{w:7}{t:8}{100 * t / everything:6.2f}  {''.join(f'{by[g]:12}' for g in GROUPS)}{'   OUT' if hides else ''}")
    print("\nWhat would stand there, and three places")
    for _, name, form, hides, _, places in rows:
        some = [places[len(places) * k // 6] for k in (1, 3, 5)] if len(places) > 2 else places
        print(f"{name}: {form}{'. It hides ' + hides if hides else ''}\n    {'  '.join(some)}")
    now = all_of
    for name, _, hides, find in RULES:
        # A place inside of another one is found the second time.
        if not hides: now = [changed(changed(f, find)[0], find)[0] for f in now]
    before, after = ([sum(x) for x in zip(*map(size, fs))] for fs in (all_of, now))
    print("\nAll that hide nothing, one after the other: " + ", ".join(f"{a - b} {n} of {a} ({100 * (a - b) / a:.1f}%)" for a, b, n in zip(before, after, ("lines", "words", "tokens"))))
    wishes(all_of)


def every(all_of, name):
    find = next(r[3] for r in RULES if r[0] == name)
    for f in all_of:
        for a, b, s in changed(f, find)[1]: print(f"{f.path}:{f.line(a)}: {' '.join(f.text(a, b).split())}\n    {' '.join(s.split())}")


if __name__ == "__main__": every(files(), sys.argv[2]) if sys.argv[1:2] == ["--all"] else table(files())
