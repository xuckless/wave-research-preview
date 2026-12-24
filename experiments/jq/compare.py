"""Asks examples/jq.wave and the real `jq` the same random questions, and Python whether broken JSON is JSON.

usage: compare.py SECONDS SEED COMMAND...    where COMMAND runs the tool, as in `target/release/wave run examples/jq.wave`
"""
import collections
import decimal
import json
import math
import random
import re
import subprocess
import sys
import tempfile
import time

NAMES = ["a", "b", "c", "key", "\u00e9", "a b", ""]
TEXTS = ["", "a", "b", "ab", "\u00e9", "x\ny", "\u65e5\u672c", "\U0001f600", "\"q\"", "\\", "/", "\x01", "\x7f", "\ufffd"]
NUMBERS = ["0", "1", "2", "3", "-1", "-0", "10", "0.1", "0.2", "1.5", "-2.50", "1e3", "1E-2", "1.0", "123456789012345", "1e100", "5e-324", "0.30000000000000004"]
INFIX = ["|", ",", "or", "and", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/"]
TRAPPED = 101
# What jq gives a meaning that the tool does not.
LEFT_OUT = {r"cannot compute .* [*/] ": "`*` and `/` on other than numbers", "cannot take a list of a list": "searching a list for a list", "cannot take an object of": "slicing"}


def spelled(r, text):
    """One of the ways to write a text."""
    out = []
    for c in text:
        units = [f"\\u{int.from_bytes(c.encode('utf-16-be')[i:i + 2], 'big'):04x}" for i in range(0, len(c.encode('utf-16-be')), 2)]
        plain = json.dumps(c, ensure_ascii=False)[1:-1]
        out.append(r.choice([plain, plain, "".join(units), "".join(u.upper().replace("\\U", "\\u") for u in units)]))
    return '"' + "".join(out) + '"'


def number(r):
    # Few enough digits that a number is the same as itself plus nothing. `jq` rounds before it compares, the tool does not.
    return r.choice(NUMBERS) if r.random() < 0.8 else f"{r.choice(['', '-'])}{r.randrange(10 ** r.randrange(1, 7))}.{r.randrange(10 ** 7)}e{r.randrange(-40, 40)}"


def value(r, depth):
    kind = r.randrange(7 if depth else 4)
    if kind == 0:
        return r.choice(["null", "true", "false"])
    if kind < 3:
        return number(r)
    if kind == 3:
        return spelled(r, r.choice(TEXTS))
    gap = r.choice(["", " ", "\n"])
    if kind == 4 or kind == 5 and r.random() < 0.5:
        return "[" + ("," + gap).join(value(r, depth - 1) for _ in range(r.randrange(5))) + "]"
    return "{" + ("," + gap).join(spelled(r, r.choice(NAMES)) + gap + ":" + value(r, depth - 1) for _ in range(r.randrange(5))) + "}"


def query(r, depth):
    kind = r.randrange(16 if depth else 5)
    sub = lambda: query(r, depth - 1)
    if kind < 2:
        return "."
    if kind == 2:
        return r.choice([".a", ".b", ".key", '."a b"', ".a.b", ".[0]", ".[-1]", ".[]", ".[1.7]"])
    if kind == 3:
        return r.choice([number(r).lstrip("-"), spelled(r, r.choice(TEXTS)), "null", "true", "false", "[]", "{}"])
    if kind == 4:
        return r.choice(["keys", "length", "not"])
    if kind < 9:
        return f"({sub()} {r.choice(INFIX)} {sub()})"
    if kind == 9:
        return f"[{sub()}]"
    if kind == 10:
        names = lambda: r.choice(["a", "b", '"a b"', '"\\u00e9"', '("a","b")', f"({sub()})"])
        return "{" + ", ".join(f"{names()}: ({sub()})" for _ in range(r.randrange(1, 3))) + "}"
    if kind == 11:
        return f"({sub()})[{sub()}]"
    if kind == 12:
        return f"({sub()})[]"
    if kind == 13:
        return f"-({sub()})"
    return f"{r.choice(['map', 'select'])}({sub()})"


def broken(r, text):
    at = r.randrange(len(text) + 1)
    piece = r.choice(["", "", ",", "]", "}", "[", "{", '"', "\\", "\\u12", "0", "-", ".", "e", "nul", "\t", "\x00", "\u00e9", " ", ":", "//", "+"])
    return text[:at] + piece + text[at + r.randrange(3):]


def clean(s):
    """Half of a pair of surrogates is no character, and is printed as the mark for that."""
    return re.sub("[\ud800-\udfff]", "\ufffd", s)


def readable(text):
    """The values in a text, comparable, with numbers by their exact worth."""
    decoder = json.JSONDecoder(parse_float=decimal.Decimal, parse_int=decimal.Decimal, object_pairs_hook=lambda ps: ("object", [(clean(k), v) for k, v in ps]))
    out, at = [], 0
    while text[at:].strip():
        at += len(text[at:]) - len(text[at:].lstrip())
        v, at = decoder.raw_decode(text, at)
        out.append(v)
    return out


def same(a, b, notes):
    if isinstance(a, decimal.Decimal) and isinstance(b, decimal.Decimal):
        if a == b or float(a) == float(b) or min(abs(a), abs(b)) > decimal.Decimal(sys.float_info.max):
            return True
        near = abs(float(a) - float(b)) <= math.ulp(max(abs(float(a)), abs(float(b))))
        notes["numbers one step apart"] += near
        return near
    if type(a) is not type(b):
        return False
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(same(x, y, notes) for x, y in zip(a, b))
    return clean(a) == clean(b) if isinstance(a, str) else a == b


def ask(command, options, q, path):
    p = subprocess.run([*command, *options, q, path], capture_output=True, timeout=20)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def is_json(text):
    def refuse(word):
        raise ValueError(word)
    try:
        json.loads(text, parse_constant=refuse)
        return True
    except (ValueError, RecursionError):
        return False


def main():
    seconds, seed, tool = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]
    r, notes, wrong = random.Random(seed), collections.Counter(), []
    end = time.monotonic() + seconds
    with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", newline="") as f:
        while time.monotonic() < end and len(wrong) < 10:
            text = value(r, 3)
            q = query(r, 3)
            breaks = r.random() < 0.3
            if breaks:
                text, q = broken(r, text), "."
            if r.random() < 0.1:
                q = broken(r, q)
            if "\x00" in q:
                continue
            f.seek(0)
            f.truncate()
            f.write(text)
            f.flush()
            code, out, err = ask(tool, r.choice([[], ["-c"]]), q, f.name)
            if code == TRAPPED or code not in (0, 2, 3, 5):
                wrong.append(("stopped", text, q, err))
                continue
            if breaks and q == ".":
                good = is_json(text)
                notes["broken JSON, " + ("still good" if good else "refused" if code else "read as several values")] += 1
                if good and (code or not same(readable(out), readable(text), notes) and "{" not in text) or not good and not code and len(readable(out)) == 1:
                    wrong.append(("JSON or not", text, q, out + err))
                continue
            try:
                real_code, real_out, real_err = ask(["jq"], ["-c"], q, f.name)
            except subprocess.TimeoutExpired:
                # It repeats a text as often as a number says, however large.
                notes["left out: jq did not finish"] += 1
                continue
            left_out = next((what for sign, what in LEFT_OUT.items() if re.search(sign, err)), None)
            if left_out and (out != real_out or not real_code):
                notes[f"left out: {left_out}"] += 1
                continue
            if breaks and not is_json(text):
                notes["broken JSON, some query"] += 1
                continue
            if (code == 3) != (real_code == 3):
                kind = "a query only the tool reads" if code != 3 else "a query only jq reads"
                notes[kind] += 1
                if notes[kind] <= 6:
                    print(f"{kind}: {q!r} {err.strip()}")
                continue
            if code == 3:
                notes["queries both refuse"] += 1
                continue
            if bool(code) != bool(real_code) or not same(readable(out), readable(real_out), notes):
                wrong.append(("differs", text, q, f"{code} {out}{err}--- {real_code} {real_out}{real_err}"))
                continue
            notes["same failure after the same answers" if code else "same answers"] += 1
    for kind, text, q, said in wrong:
        print(f"WRONG, {kind}\n  json:  {text!r}\n  query: {q!r}\n  {said}")
    for note, n in sorted(notes.items()):
        print(f"{n:7} {note}")
    return bool(wrong)


sys.exit(main())
