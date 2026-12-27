#!/usr/bin/env python3
"""Random exports, called from C that is written along with them and knows what each call must give and change.

    python3 tools/exports.py [SECONDS] [SEED]   # 60 seconds from a random seed; a finding is kept and named
    python3 tools/exports.py mistakes           # spoils the C of the library or what is expected; each must be found

An export takes numbers, structs, lists and objects under names that C may not like. It mixes all it was given into one
number, and what it gives, what it changes and how it fails follow from that. The caller does so from two threads at once,
under the sanitizers, and nothing may be left allocated. Then each pointer is null once, each length negative and each
`requires` false. The header must also be good C++.
"""
import os, random, re, shutil, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import cache

import verdict

ROOT = Path(__file__).resolve().parent.parent
WAVE = ROOT / "target/debug/wave"
JOBS = int(os.environ.get("JOBS", 2))
SANITIZE = ["-std=gnu11", "-O1", "-g", "-w", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fbracket-depth=65536", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-DWAVE_CHECKED"]
STRICT = ["-Wall", "-Wextra", "-Wpedantic", "-Werror", "-Wno-unused-parameter", "-Wno-unused-but-set-variable", "-Wno-unused-variable"]
# The number of bits of each, below zero if it has a sign.
INTS = {"i8": -8, "i16": -16, "i32": -32, "i64": -64, "u8": 8, "u16": 16, "u32": 32, "u64": 64, "c_short": -16, "c_ushort": 16, "c_int": -32, "c_uint": 32, "c_long": -64, "c_ulong": 64, "c_longlong": -64, "c_ulonglong": 64}
FLOATS = ["f32", "f64"]
NUMBERS = [*INTS, *FLOATS, "bool"]
# What means something in C, C++, the header or the C that is written, and nothing in Wave.
NAMES = ["int", "class", "delete", "out", "out_", "this", "template", "double", "p0", "p1", "p0_len", "ret", "depth", "wave", "size_t", "it", "errno", "stdin", "small", "new", "private", "int_", "err", "t0", "main", "len_", "a_len", "a", "operator", "register", "union", "x_len", "x", "nullptr", "linux", "volatile"]
# How a type that C keeps is made of a number, takes another one and is summed up; and the same here, over all numbers it was given.
OBJECTS = [
    ("struct { n: i64 }", "{o}(n: h)", "o.n = o.n *% 31 +% h", "o.n", lambda all_: mixed(all_)),
    ("struct { had: vec[i64], first: i64 }", "{o}(had: vec.new[i64](), first: h)", "push(mut o.had, h)", "{ var s = o.first\n    for n in o.had { s = s *% 31 +% n }\n    s }", lambda all_: mixed(all_)),
    ("enum { one(string), many(vec[string]) }", '{o}.one("{h}")', 'match mut o {\n        one(t) => append(mut t, "{h}"),\n        many(v) => push(mut v, "{h}"),\n    }', "match o {\n        one(t) => len(t),\n        many(v) => len(v),\n    }", lambda all_: sum(len(str(n)) for n in all_)),
    ("struct { below: option[box[{o}]], n: i64 }", "{o}(below: none, n: h)", "let old = replace(mut o, {o}(below: none, n: h))\n    o.below = some(box move old)", "o.n +% match o.below {\n        some(b) => {o}_sum(b),\n        none => 0,\n    }", lambda all_: wrap(sum(all_), -64)),
    ("struct { seen: map[i64, string] }", "{ var m = map.new[i64, string]()\n    insert(mut m, h, \"{h}\")\n    {o}(seen: move m) }", 'insert(mut o.seen, h, "{h}")', "{ var s = len(o.seen)\n    for k, t in o.seen { s += len(t) }\n    s *% 2 }", lambda all_: 2 * (len(set(all_)) + sum(len(str(n)) for n in set(all_)))),
]


def wrap(n, bits):
    n &= (1 << abs(bits)) - 1
    return n - (1 << -bits) if bits < 0 and n >> (-bits - 1) else n


def mixed(all_, h=0):
    for n in all_: h = wrap(h * 31 + n, -64)
    return h


class Library:
    """A library and what C may do with it."""

    def __init__(self, seed):
        r = self.r = random.Random(seed)
        self.structs, self.errors, self.objects, self.exports, self.used = {}, {}, {}, [], set()
        lines = []
        for i in range(r.randrange(1, 4)):
            fields = list(zip(r.sample(NAMES, 5), [self.part(r) for _ in range(r.randrange(1, 6))]))
            self.structs[f"s{i}"] = [t for _, t in fields]
            lines.append(f"type s{i} = extern struct {{ {', '.join(f'{n}: {self.said(t)}' for n, t in fields)} }}")
            lines.append(f"fn fold_s{i}(was: i64, x: s{i}) -> i64 needs {{ ffi }} {{\n    var h = was\n" + "".join(self.folds(t, f"x.{n}", 1) for n, t in fields) + "    h\n}")
            lines.append(f"fn step_s{i}(x: mut s{i}) needs {{ ffi }} {{\n" + "".join(self.steps(t, f"x.{n}", 1) for n, t in fields) + "}")
        for i in range(r.randrange(1, 3)):
            self.errors[f"e{i}"] = r.sample([n for n in NAMES if n != "main"], r.randrange(2, 6))
            lines.append(f"type e{i} = copy enum {{ {', '.join(self.errors[f'e{i}'])} }}")
        for i, (shape, made, put, total, model) in enumerate(r.sample(OBJECTS, r.randrange(1, 4))):
            o, said = f"o{i}", lambda t: t.replace("{o}", f"o{i}")
            self.objects[o] = model
            lines += [f"type {o} = {said(shape)}", f"fn {o}_made(h: i64) -> {o} needs {{ alloc }} {{ {said(made)} }}", f"fn {o}_put(o: mut {o}, h: i64) needs {{ alloc }} {{\n    {said(put)}\n}}", f"fn {o}_sum(o: {o}) -> i64 needs {{}} {{ {said(total)} }}"]
            lines += [f"pub extern fn {o}_new(h: i64) -> box[{o}] needs {{ alloc }} {{ box {o}_made(h) }}", f"pub extern fn {o}_total(o: {o}) -> i64 needs {{}} {{ {o}_sum(o) }}"]
        for i in range(r.randrange(3, 9)): lines.append(self.export(i))
        self.source = "\n".join(lines) + "\n"

    def part(self, r, deep=0):
        """The type of a field: a number, an earlier struct, or an array of either."""
        if deep < 2 and r.random() < 0.25: return ("array", self.part(r, deep + 1), r.randrange(1, 4))
        return r.choice([*self.structs]) if self.structs and r.random() < 0.3 else r.choice(NUMBERS)

    def said(self, t):
        return f"array[{self.said(t[1])}, {t[2]}]" if isinstance(t, tuple) else t

    def folds(self, t, x, deep):
        pad = "    " * deep
        if isinstance(t, tuple): return f"{pad}for x{deep} in {x} {{\n{self.folds(t[1], f'x{deep}', deep + 1)}{pad}}}\n"
        if t in self.structs: return f"{pad}h = fold_{t}(h, {x})\n"
        return f"{pad}h = h *% 31 +% " + (f"if {x} {{ 1 }} else {{ 0 }}" if t == "bool" else f"i64({x})" if t in FLOATS else f"trunc[i64]({x})") + "\n"

    def steps(self, t, x, deep):
        pad = "    " * deep
        if isinstance(t, tuple): return f"{pad}for mut x{deep} in {x} {{\n{self.steps(t[1], f'x{deep}', deep + 1)}{pad}}}\n"
        if t in self.structs: return f"{pad}step_{t}(mut {x})\n"
        return f"{pad}{x} = " + (f"not {x}" if t == "bool" else f"{x} + 1.0" if t in FLOATS else f"{x} +% 1") + "\n"

    def export(self, i):
        r = self.r
        names = r.sample(NAMES, 6)
        params = []
        for name in names[:r.randrange(0, 6)]:
            how = r.choice(["number", "struct", "list", "list", "object", "object", "back"])
            t = r.choice(NUMBERS) if how == "number" else r.choice([*self.structs]) if how == "struct" else r.choice([*self.objects]) if how in ("object", "back") else r.choice([*NUMBERS, *self.structs, "u8"])
            params.append((name, how, t, how in ("struct", "list", "object") and r.random() < 0.5))
        gives = r.choice(["unit", "number", "number", "object"])
        gives = (gives, {"unit": "unit", "number": r.choice(NUMBERS), "object": r.choice([*self.objects])}[gives])
        fails = r.choice([None, *self.errors])
        early, late = [(r.choice(self.errors[fails]), r.randrange(2, 6)) if r.random() < 0.8 else None for _ in range(2)] if fails else (None, None)
        needs = next((n for n, how, t, _ in params if how == "number" and t in ("i64", "i8")), None) if r.random() < 0.5 else None
        name, seed = f"f{i}" if r.random() < 0.5 else f"{r.choice(NAMES)}_{i}", r.randrange(1000)
        self.exports.append((name, params, gives, fails, early, late, needs, seed))
        body = [f"    var h: i64 = {seed}\n"]
        for n, how, t, _ in params:
            if how in ("object", "back"): body.append(f"    h = h *% 31 +% {t}_sum({n})\n")
            else: body.append(self.folds(("array", t, 0) if how == "list" else t, n, 1))
        leave = lambda f: [f"    if trunc[u8](h) % {f[1]} == 0 {{ fail {fails}.{f[0]} }}\n"] if f else []
        body += leave(early)
        for n, how, t, mut in params:
            if mut: body.append(f"    {t}_put(mut {n}, h)\n" if how == "object" else self.steps(("array", t, 0) if how == "list" else t, n, 1))
        body += leave(late)
        kind, t = gives
        if kind == "object": body.append(f"    box {t}_made(h)\n")
        elif kind == "number": body.append(f"    {'trunc[u8](h) % 2 == 0' if t == 'bool' else f'{t}(trunc[u8](h))' if t in FLOATS else f'trunc[{t}](h)'}\n")
        spelled = {"number": "{t}", "struct": "{t}", "list": "slice[{t}]", "object": "{t}", "back": "box[{t}]"}
        head = ", ".join(f"{n}: {'mut ' if mut else 'move ' if how == 'back' else ''}{spelled[how].format(t=t)}" for n, how, t, mut in params)
        back = "" if kind == "unit" else f" -> {'box[' + t + ']' if kind == 'object' else t}"
        clause = f"\n    requires {needs} > -100\n" if needs else " "
        return f"pub extern fn {name}({head}){back}{f' fails {fails}' if fails else ''} needs {{ alloc, ffi }}{clause}{{\n{''.join(body)}}}"

    # ---- what C knows

    def value(self, t):
        r = self.r
        if isinstance(t, tuple): return [self.value(t[1]) for _ in range(t[2])]
        if t in self.structs: return [self.value(f) for f in self.structs[t]]
        if t == "bool": return r.random() < 0.5
        if t in FLOATS: return float(r.randrange(-2**20, 2**20))
        bits = INTS[t]
        low, high = (-(1 << -bits - 1), (1 << -bits - 1) - 1) if bits < 0 else (0, (1 << bits) - 1)
        return r.choice([low, high, 0, 1, r.randint(low, high), r.randint(low, high)])

    def leaves(self, t, v, at):
        """Every number in a value, with its type and where C finds it."""
        if isinstance(t, tuple): return [l for i, x in enumerate(v) for l in self.leaves(t[1], x, f"{at}[{i}]")]
        if t in self.structs: return [l for f, x, n in zip(self.structs[t], v, self.fields[t]) for l in self.leaves(f, x, f"{at}.{n}")]
        return [(t, v, at)]

    def fold(self, h, t, v): return mixed([wrap(int(x), -64) for _, x, _ in self.leaves(t, v, "")], h)

    def step(self, t, v):
        if isinstance(t, tuple): return [self.step(t[1], x) for x in v]
        if t in self.structs: return [self.step(f, x) for f, x in zip(self.structs[t], v)]
        return not v if t == "bool" else v + 1.0 if t in FLOATS else wrap(v + 1, INTS[t])

    def literal(self, t, v):
        if isinstance(v, list): return "{" + ", ".join(self.literal(t[1] if isinstance(t, tuple) else self.structs[t][i], x) for i, x in enumerate(v)) + "}"
        if t == "bool": return str(v).lower()
        if t in FLOATS: return f"{v!r}" + "f" * (t == "f32")
        return "(-9223372036854775807LL - 1)" if v == -2**63 else f"{v}{'ULL' if v > 2**63 - 1 else 'LL' if abs(v) > 2**31 - 1 else ''}"

    def caller(self, header, calls):
        """The C that makes `calls` calls, how many ways to trap it has and what each says."""
        r = self.r
        # The header may give a field another name, and has no struct that no export takes.
        self.fields = {s: re.findall(r"(\w+)(?:\[\d+\])*;", held) for held, s in re.findall(r"typedef struct \{([^}]*)\} lib_(s\d);", header)}
        body, pool, traps, says = [], [], [], []

        def given(o, h):
            pool.append([o, [h], f"b{len(pool)}"])
            body.append(f"lib_{o} *{pool[-1][2]} = lib_{o}_new({self.literal('i64', h)});")
            return pool[-1]

        def call(n):
            name, params, gives, fails, early, late, needs, seed = r.choice(self.exports)
            h, args, after, taken = seed, [], [], set()
            for i, (pname, how, t, mut) in enumerate(params):
                x = f"a{n}_{i}"
                if how in ("object", "back"):
                    free = [o for o in pool if o[0] == t and o[1] and o[2] not in taken]
                    o = r.choice(free) if free and r.random() < 0.7 else given(t, r.randrange(-1000, 1000))
                    taken.add(o[2])
                    args.append((o[2], how, pname))
                    h = mixed([self.objects[t](o[1])], h)
                    if how == "back": o[1] = None
                    elif mut: after.append(o)
                elif how == "list":
                    v = [self.value(t) for _ in range(r.choice([0, 1, 2, 5]))]
                    if v: body.append(f"{self.c_type(t)} {x}[] = {{{', '.join(self.literal(t, e) for e in v)}}};")
                    args.append((x if v else "NULL", how, pname, len(v)))
                    for e in v: h = self.fold(h, t, e)
                    after.append((t, v, x, mut, True))
                else:
                    v = self.value(t)
                    if pname == needs: v = abs(v) % 100
                    if how == "struct": body.append(f"{self.c_type(t)} {x} = {self.literal(t, v)};")
                    args.append((f"&{x}" if how == "struct" else self.literal(t, v), how, pname))
                    h = self.fold(h, t, v)
                    if how == "struct": after.append((t, v, x, mut, False))
            hits = lambda f: f and (h & 255) % f[1] == 0
            first, last = hits(early), hits(late)
            for a in after:
                if isinstance(a, list):
                    if not first: a[1].append(h)
                elif not first and a[3]: a[1][:] = [self.step(a[0], e) for e in a[1]] if a[4] else self.step(a[0], a[1])
            kind, t = gives
            out = kind != "unit" and fails
            listed = [f"{a[0]}, {a[3]}" if a[1] == "list" else a[0] for a in args]
            if kind != "unit": body.append(f"{'lib_' + t + ' *' if kind == 'object' else self.c_type(t)} g{n}{' = 0' if fails else ''};")
            made = f"lib_{name}({', '.join(listed + [f'&g{n}'] * bool(out))})"
            if fails:
                code = self.errors[fails].index((early if first else late)[0]) + 1 if first or last else 0
                body.append(f"SAME({made}, {code});" if not code else f"SAME({made}, lib_{fails}_{(early if first else late)[0]});\nSAME(lib_{fails}_{(early if first else late)[0]}, {code});")
            else: body.append(f"g{n} = {made};" if kind != "unit" else f"{made};")
            good = not (first or last)
            if kind == "number":
                v = (h & 255) % 2 == 0 if t == "bool" else float(h & 255) if t in FLOATS else wrap(h, INTS[t])
                v = v if good else type(v)()
                body.append(f"SAME(g{n}, {self.literal(t, v)});")
            elif kind == "object" and good:
                pool.append([t, [h], f"g{n}"])
            elif kind == "object": body.append(f"SAME(g{n} == NULL, true);")
            for a in after:
                if isinstance(a, list): body.append(f"SAME(lib_{a[0]}_total({a[2]}), {self.literal('i64', self.objects[a[0]](a[1]))});")
                else: body.extend(f"SAME({at}, {self.literal(lt, v)});" for e, x in ([(e, f"{a[2]}[{i}]") for i, e in enumerate(a[1])] if a[4] else [(a[1], a[2])]) for lt, v, at in self.leaves(a[0], e, x))

        for n in range(calls): call(n)
        for o, all_, name in pool:
            if all_: body += [f"SAME(lib_{o}_total({name}), {self.literal('i64', self.objects[o](all_))});", f"lib_{o}_free({name});"]
        for name, params, gives, fails, _, _, needs, _ in self.exports:
            def spoiled(which, instead, why):
                """The call with one argument spoiled. All before it are right, and pointers are looked at in order."""
                args, before = [], []
                for i, (pname, how, t, _) in enumerate(params):
                    good = [f"lib_{t}_new(1)"] if how in ("object", "back") else ["NULL", "0"] if how == "list" else ["0"]
                    if how == "struct":
                        before.append(f"static {self.c_type(t)} s{i};")
                        good = [f"&s{i}"]
                    args += instead if i == which else good
                if gives[0] != "unit" and fails:
                    before.append(f"static {'lib_' + gives[1] + ' *' if gives[0] == 'object' else self.c_type(gives[1])} g;")
                    args += ["NULL" if which == "out" else "&g"]
                # One that says `fails` gives C a number for it.
                traps.append(f"{' '.join(before)} {'if (-1 == ' * bool(fails)}lib_{name}({', '.join(args)}){') exit(5)' * bool(fails)};")
                says.append((5 if fails else 101, why))
            for i, (pname, how, t, _) in enumerate(params):
                by = from_outside(name)
                if how in ("struct", "object", "back"): spoiled(i, ["NULL"], f"{by} a null pointer for `{pname}`")
                if how == "list":
                    spoiled(i, ["NULL", "1"], f"{by} a null pointer for `{pname}`")
                    spoiled(i, ["NULL", "-1"], f"{by} a negative length for `{pname}`")
                    spoiled(i, ["NULL", "INT64_MAX"], f"{by} a length for `{pname}` that no list has")
                if pname == needs: spoiled(i, ["-100"], f"this `requires` of `{name}` is false")
            if gives[0] != "unit" and fails: spoiled("out", [], f"{from_outside(name)} a null pointer for its result")
        rows = "\n".join(f"case {i}: {{ {t} break; }}" for i, t in enumerate(traps))
        return CALLER % ("\n  ".join(body), rows), says

    def c_type(self, t):
        return C_TYPES.get(t) or f"lib_{t}"


def from_outside(name): return f"`{name}` was called from outside with"


C_TYPES = {
    "bool": "bool", "f32": "float", "f64": "double", **{t: f"{'u' * (t[0] == 'u')}int{t[1:]}_t" for t in INTS if t[0] != "c"},
    "c_short": "short", "c_ushort": "unsigned short", "c_int": "int", "c_uint": "unsigned int", "c_long": "long", "c_ulong": "unsigned long", "c_longlong": "long long", "c_ulonglong": "unsigned long long",
}
CALLER = """#include "lib.h"
#include "lib.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#define SAME(a, b) do { if ((a) != (b)) { fprintf(stderr, "line %%d: %%s is not %%s\\n", __LINE__, #a, #b); exit(3); } } while (0)
int64_t wave_left(void);
static void *calls(void *unused) {
  %s
  return unused;
}
static void trap(int which) {
  switch (which) {
%s
  }
}
int main(int count, char **args) {
  if (count > 1) return trap(atoi(args[1])), 4;
  pthread_t both[2];
  calls(NULL);
  for (int i = 0; i < 2; i++) pthread_create(&both[i], NULL, calls, NULL);
  for (int i = 0; i < 2; i++) pthread_join(both[i], NULL);
  SAME(wave_left(), 0);
  return 0;
}
"""


def told(args, **more):
    try: p = subprocess.run(["nice", *map(str, args)], capture_output=True, text=True, errors="replace", timeout=300, **more)
    except subprocess.TimeoutExpired: return None, "", "it does not end"
    return p.returncode, p.stdout, p.stderr


def one(seed, folder, spoil=lambda c: c, expect=lambda c: c):
    """How much was tried, and what went wrong."""
    into = folder / str(seed)
    into.mkdir()
    lib = Library(seed)
    source, c = into / "lib.wave", into / "lib.c"
    source.write_text(lib.source)
    code, out, err = told([WAVE, "build", "--lib", source, "-o", c])
    if code: return Counter(), f"{source}: is not built: {out[:600]} {err[:600]}"
    text = spoil(c.read_text())
    c.write_text(text + "\n__attribute__((visibility(\"default\"))) int64_t wave_left(void) { return wave_live; }\n")
    main, says = lib.caller((into / "lib.h").read_text(), 12)
    (into / "main.c").write_text(expect(main))
    code, _, err = told(["clang", *SANITIZE, "-c", c, "-o", into / "lib.o"])
    if code: return Counter(), f"{c}: Clang refuses the library: {err[:800]}"
    for language in (["-x", "c++", "-std=c++11"], ["-x", "c++", "-std=c++20"], ["-x", "c", "-std=c99"]):
        code, _, err = told(["clang", *language, *STRICT, "-fsyntax-only", "-"], input=f'#include "{into / "lib.h"}"\n')
        if code: return Counter(), f"{into / 'lib.h'}: the header is no {language[1]}: {err[:800]}"
    code, _, err = told(["clang", "-std=c11", *STRICT, "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-I", into, into / "main.c", into / "lib.o", "-lm", "-lpthread", "-o", into / "main"])
    if code: return Counter(), f"{into / 'main.c'}: Clang refuses the caller: {err[:1200]}"
    code, out, err = told([into / "main"])
    if code: return Counter(), f"{into / 'main.c'}: ended with {code}: {out[:200]} {err[:1200]}"
    for i, (ends, why) in enumerate(says):
        # What the call held is lost, as SPEC.md says, and only Linux looks for that by itself.
        code, _, err = told([into / "main", i], env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0"})
        if code != ends or why not in err: return Counter(), f"{into / 'main.c'}: trap {i} must say `{why}`, and ends with {code}: {err[:600]}"
    shutil.rmtree(into)
    kinds = Counter(f"{'mut ' * mut}{how}" for _, params, *_ in lib.exports for _, how, _, mut in params)
    return kinds + Counter(libraries=1, exports=len(lib.exports), calls=36, traps=len(says)), ""


def search(seconds, first, folder, enough=5, **how):
    end, seed, kinds, wrong = time.time() + seconds, first, Counter(), []
    with ThreadPoolExecutor(JOBS) as pool:
        while time.time() < end and len(wrong) < enough:
            for found, text in pool.map(lambda s: one(s, folder, **how), range(seed, seed + 2 * JOBS)):
                kinds += found
                wrong += [text] if text else []
            seed += 2 * JOBS
    return kinds, wrong


def changed(old, new): return lambda c: re.sub(old, new, c)


MISTAKES = [
    ("a negative length is taken", {"spoil": changed(r"\w+_len < 0\)", "false)")}), ("a null pointer is taken", {"spoil": changed(r"if \(UNLIKELY\(!p\d\)\)", "if (false)")}),
    ("nobody looks at the place of the result", {"spoil": changed(r"if \(UNLIKELY\(!out\)\)", "if (false)")}), ("errors count from 0", {"spoil": changed(r"ret\.err\.tag \+ 1", "ret.err.tag")}),
    ("what a box holds is not dropped", {"spoil": changed(r"(static void wave_drop_deep\([^{]*\{)", r"\1 return;")}), ("a number is another one", {"expect": changed(r"SAME\((g\d+),", r"SAME(\1 + 1,")}),
]


def mistakes(folder):
    missed = []
    for what, how in MISTAKES:
        _, wrong = search(90, 1, folder, enough=1, **how)
        print(f"{'found' if wrong else 'NOT FOUND'}: {what}" + (f"\n    {wrong[0].split(': ', 1)[1][:160]!r}" if wrong else ""), flush=True)
        if not wrong: missed.append(what)
        for d in folder.iterdir(): shutil.rmtree(d)
    return bool(missed)


def main():
    folder = Path(tempfile.mkdtemp(prefix="wave-exports-"))
    if sys.argv[1:2] == ["mistakes"]: return mistakes(folder)
    seconds, first = float((sys.argv[1:2] or [60])[0]), int((sys.argv[2:3] or [random.randrange(10**6)])[0])
    kinds, wrong = search(seconds, first, folder)
    print("taken:", ", ".join(f"{k} {n}" for k, n in sorted(kinds.items()) if k not in ("libraries", "exports", "calls", "traps")))
    if not wrong: shutil.rmtree(folder)
    return verdict.over(kinds["calls"], wrong, f"from seed {first}: {kinds['libraries']} libraries, {kinds['exports']} exports, {kinds['calls']} calls, {kinds['traps']} traps, {len(wrong)} findings")


if __name__ == "__main__":
    sys.exit(main())
