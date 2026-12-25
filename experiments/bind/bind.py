#!/usr/bin/env python3
"""A prototype of `wave bind`: drafts `extern "c"` declarations from what Clang says of a header.

    python3 experiments/bind/bind.py HEADER [--own FILE]... [--skip FILE]... [-I DIR]... [-D NAME=X]... [--only NAME,NAME] -o OUT.wave [--counts OUT.json]

What a header does not say, the draft does not say either: such a parameter has the type `undecided`, which does not
exist, so the draft does not check until somebody has written what it is. The choices stand above it."""
import argparse, collections, json, re, subprocess, sys, tempfile
from pathlib import Path

# ---- the rules, as data

NUMBERS = {  # what C calls it, once every typedef is looked through
    "_Bool": "bool", "bool": "bool", "char": "c_char", "signed char": "i8", "unsigned char": "u8", "short": "c_short",
    "unsigned short": "c_ushort", "int": "c_int", "unsigned int": "c_uint", "long": "c_long", "unsigned long": "c_ulong",
    "long long": "c_longlong", "unsigned long long": "c_ulonglong", "float": "f32", "double": "f64",
}
FIXED = {f"{u}int{n}_t": f"{u or 'i'}{n}" for u in ("", "u") for n in (8, 16, 32, 64)}  # the same size on every target
POINTER_WIDE = {"size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t"}  # not the same type of C on every target
CANNOT = {  # why the language of today has no words for it
    "variadic": "takes any number of arguments", "inline": "is `static inline`, so no library holds it", "va_list": "takes a `va_list`",
    "pointer to pointer": "takes or gives a pointer to a pointer", "struct by value": "passes a struct by value",
    "struct": "needs a struct that has no layout in Wave, and nothing in the header makes one",
    "struct of pointers": "needs a struct whose pointers all point to opaque types, and nothing in the header makes one",
    "union": "holds a union", "bit field": "holds a bit field", "pointer field": "holds a pointer to data", "opaque field": "holds a pointer to an opaque type", "function field": "holds a function",
    "flexible array": "ends in an array of no fixed length", "other": "has a type with no counterpart", "name": "has a name that Wave uses itself",
    "callback": "takes or gives a function, which waits for `hook`",
}
ASKS = {  # what only a person can say, and what the answers would be
    "text": ("text up to a zero byte: `cstr`; bytes that are counted: `slice[u8]` and a `requires`", ["cstr", "slice[u8]"]),
    "bytes": ("bytes: `{m}slice[u8]` and a `requires`; something that only C looks into: `cptr[c_bytes]`", ["{m}slice[u8]", "cptr[c_bytes]"]),
    "length": ("`{m}slice[{t}]`, and a `requires` that says how long", ["{m}slice[{t}]"]),
    "struct": ("one: `{m}{t}`; several: `{m}slice[{t}]` and a `requires`", ["{m}{t}", "{m}slice[{t}]"]),
    "owner": ("`option[cptr[{t}]]`, or `cptr[{t}]` if never null. Who frees it, and until when is it valid?", ["option[cptr[{t}]]"]),
}
KEPT = " Does C keep it after the call? May it be null?"
WORDS = set("""import pub type const interface impl for test struct enum copy linear derives invariant fn access iter interrupt extern needs fails
requires ensures changes audit example traps let var defer errdefer return break continue yield assert fail par in while with else mut move if match
nursery within all any try await box catch and or not true false fnptr some none ok err from id result len min max abs""".split())  # `len` too: a parameter of that name hides the function that every clause needs

# ---- types of C, read from how Clang spells them

Int = collections.namedtuple("Int", "name wide")      # a number, by its name in Wave
Ptr = collections.namedtuple("Ptr", "to const")       # `const` is that of what it points to
Rec = collections.namedtuple("Rec", "name")
Odd = collections.namedtuple("Odd", "why")            # one of CANNOT
Arr = collections.namedtuple("Arr", "of n")
VOID, FN = "void", "function"
NOISE = {"volatile", "restrict", "__restrict", "_Nonnull", "_Nullable", "_Null_unspecified", "_Nullable_result", "register"}
BASIC = {"unsigned", "signed", "long", "short", "int", "char", "float", "double", "_Bool", "bool"}


class Types:
    def __init__(self):
        self.typedefs, self.records, self.enums, self.unions = {}, {}, {}, set()

    def read(self, text):
        """The type, and whether it is `const` itself."""
        text = re.sub(r"__attribute__\s*\(\(.*?\)\)", " ", text)
        text = re.sub(r"\((?:unnamed|anonymous) (\w+) at [^)]*\)", r"unnamed_\1", text)
        self.toks = re.findall(r"\.\.\.|\w+|[*()\[\],^]", text)
        out = self.whole()
        return out if not self.toks else (Odd("other"), False)

    def whole(self):
        const, tag, words = False, None, []
        while self.toks and re.match(r"\w", self.toks[0]):
            t = self.toks.pop(0)
            if t == "const": const = True
            elif t in ("struct", "union", "enum"): tag = t
            elif t not in NOISE: words.append(t)
        base, known = self.named(tag, words)
        return self.declarator(base, const or known)

    def named(self, tag, words):
        name = " ".join(words)
        if tag == "enum" or not tag and name in self.enums: return Int(self.enums.get(name, "c_uint"), False), False
        if tag == "union" or name in self.unions or name == "unnamed_union": return Odd("union"), False
        if tag or name in self.records: return Rec(name), False
        if name == "void": return VOID, False
        if name in ("va_list", "__builtin_va_list", "__gnuc_va_list"): return Odd("va_list"), False
        if name in FIXED: return Int(FIXED[name], False), False
        if name in self.typedefs:
            held, self.toks = self.toks, []
            got, const = self.read(self.typedefs[name])
            self.toks = held
            return (Int(got.name, name in POINTER_WIDE or got.wide) if isinstance(got, Int) else got), const
        if set(words) <= BASIC:
            n = collections.Counter(words)
            u = "unsigned " if n["unsigned"] else ""
            full = "signed char" if n["signed"] and n["char"] else u + "char" if n["char"] else "long double" if n["long"] and n["double"] else \
                u + "short" if n["short"] else u + "long long" if n["long"] > 1 else u + "long" if n["long"] else name if name in NUMBERS else u + "int"
            return (Int(NUMBERS[full], False) if full in NUMBERS else Odd("other")), False
        return Odd("other"), False

    def declarator(self, base, const):
        while self.toks and self.toks[0] in ("*", "^"):
            self.toks.pop(0)
            base, const = Ptr(base, const), False
            while self.toks and (self.toks[0] == "const" or self.toks[0] in NOISE):
                const |= self.toks.pop(0) == "const"
        inner = None
        if self.toks[:1] == ["("] and self.toks[1:2] and self.toks[1] in ("*", "^"):
            depth, end = 0, 0
            for end, t in enumerate(self.toks):
                depth += (t == "(") - (t == ")")
                if not depth: break
            inner, self.toks = self.toks[1:end], self.toks[end + 1:]
        if self.toks[:1] == ["("]:
            depth = 0
            while self.toks:
                t = self.toks.pop(0)
                depth += (t == "(") - (t == ")")
                if not depth: break
            base = FN
        sizes = []
        while self.toks[:1] == ["["]:
            self.toks.pop(0)
            sizes.append(int(self.toks.pop(0)) if self.toks[0] != "]" else 0)
            self.toks.pop(0)
        for n in reversed(sizes): base = Arr(base, n)
        if inner is not None:
            held, self.toks = self.toks, inner
            base, const = self.declarator(base, const)
            self.toks = held
        return base, const

    def result(self, text):
        """What a function gives back: its own list of parameters stands behind the first one that is not a declarator."""
        held = self.read(text)
        if held[0] is FN:  # a plain result
            depth = 0
            for i in range(len(text) - 1, -1, -1):
                depth += (text[i] == ")") - (text[i] == "(")
                if text[i] == "(" and not depth: return self.read(text[:i])[0]
        return held[0]


# ---- what Clang says of the header

def clang(args, text=None):
    return subprocess.run(["nice", "clang", *args], input=text, capture_output=True, text=True, timeout=120)


def placed(node, at):
    """Follows the file that Clang names only when it changes, and gives the one in which `node` is declared."""
    here = None
    for key, v in node.items():
        if key == "file": at[0] = v
        elif key == "includedFrom": continue
        elif isinstance(v, dict):
            placed(v, at)
            if key == "loc": here = at[0]
        elif isinstance(v, list):
            for x in v:
                if isinstance(x, dict): placed(x, at)
    return here


def said(node):
    """The words of a comment."""
    return " ".join(([node["text"].strip()] if "text" in node else []) + [said(n) for n in node.get("inner", [])]).strip()


class Header:
    def __init__(self, path, own, skip, flags):
        self.path, self.flags, self.types = path, flags, Types()
        out = clang(["-x", "c", "-std=gnu11", *flags, "-Xclang", "-ast-dump=json", "-fsyntax-only", "-fparse-all-comments", path])
        if out.returncode: sys.exit(out.stderr)
        at, self.decls = [path], []
        self.mine = lambda f: any(f == o or f.startswith(o.rstrip("/") + "/") for o in own) and not any(f.endswith(s) for s in skip)
        ids = {}
        for n in json.loads(out.stdout)["inner"]:
            file, kind, t = placed(n, at), n["kind"], self.types
            if kind == "RecordDecl":
                fields = None
                if n.get("completeDefinition"): fields = [f for f in n.get("inner", []) if f["kind"] == "FieldDecl"]
                ids[n["id"]] = (n.get("tagUsed"), fields)
                if n.get("name"): self.record(n["name"], n["tagUsed"], fields)
            elif kind == "EnumDecl":
                values = [c for c in n.get("inner", []) if c["kind"] == "EnumConstantDecl"]
                sign = "c_int" if '"value": "-' in json.dumps(values) else "c_uint"
                ids[n["id"]] = ("enum", sign)
                if n.get("name"): t.enums[n["name"]] = sign
            elif kind == "TypedefDecl":
                t.typedefs[n["name"]] = n["type"]["qualType"]
                tag = n.get("inner", [{}])[0].get("ownedTagDecl")
                if tag and not tag.get("name") and tag["id"] in ids:
                    what, held = ids[tag["id"]]
                    del t.typedefs[n["name"]]
                    if what == "enum": t.enums[n["name"]] = held
                    else: self.record(n["name"], what, held)
            if file and self.mine(file) and not n.get("isImplicit"): self.decls.append(n)

    def record(self, name, tag, fields):
        if tag == "union": self.types.unions.add(name)
        elif fields is not None or name not in self.types.records: self.types.records[name] = fields

    def macros(self):
        """Each macro of the header itself: (name, whether it takes arguments, its text)."""
        out, file, mine = clang(["-x", "c", "-std=gnu11", *self.flags, "-E", "-dD", self.path]).stdout, None, {}
        for line in out.splitlines():
            if m := re.match(r'# \d+ "([^"]*)"', line): file = m[1]
            elif (m := re.match(r"#define (\w+)(\(.*?\))? ?(.*)", line)) and file and self.mine(file): mine[m[1]] = (m[1], bool(m[2]), m[3])
            elif m := re.match(r"#undef (\w+)", line): mine.pop(m[1], None)
        return list(mine.values())

    def values(self, names):
        """What each name stands for, asked of Clang: (type in Wave, literal), or nothing where it is no constant."""
        def probe(lines):
            with tempfile.NamedTemporaryFile("w", suffix=".c", dir=Path(ARGS.o).parent) as f:
                f.write(f'#include "{self.path}"\n' + "\n".join(lines) + "\n"); f.flush()
                return clang(["-std=gnu23", "-ferror-limit=0", *self.flags, "-Xclang", "-ast-dump=json", "-fsyntax-only", f.name]), f.name
        out = {}
        for form in ("enum {{ wave_{n} = ({n}) }}; extern __typeof__({n}) wave_t_{n};", "static const char wave_{n}[] = {n};", "static const double wave_{n} = {n};"):
            left = [n for n in names if n not in out]
            lines = [form.format(n=n) for n in left]
            got, file = probe(lines)
            bad = {int(m) - 2 for m in re.findall(re.escape(file) + r":(\d+):\d+: (?:error|note)", got.stderr)}
            good = [n for i, n in enumerate(left) if i not in bad]
            got, _ = probe([form.format(n=n) for n in good])
            if got.returncode: sys.exit(got.stderr)
            found, kinds = {}, {}
            for d in json.loads(got.stdout)["inner"]:
                if d["kind"] == "VarDecl" and d["name"].startswith("wave_t_"): kinds[d["name"][7:]] = d["type"].get("desugaredQualType", d["type"]["qualType"])
                elif d["kind"] == "VarDecl" and d["name"].startswith("wave_"): found[d["name"][5:]] = d
                for c in d.get("inner", []) if d["kind"] == "EnumDecl" else []:
                    if c.get("name", "").startswith("wave_"): found[c["name"][5:]] = c
            for name, node in found.items():
                values = re.findall(r'"value": ("(?:\\.|[^"\\])*")', json.dumps(node))
                if not values: continue
                value = json.loads(values[0])
                if form.startswith("enum"):
                    ty = self.types.read(kinds[name])[0]
                    if isinstance(ty, Int): out[name] = ("c_int" if ty.name == "c_uint" and value[0] == "-" else ty.name, value)
                elif "char" in form:
                    if re.fullmatch(r'"[\x20-\x7e]*"', value): out[name] = ("str", value.replace("{", "\\{"))
                elif re.search(r'"FloatingLiteral"', json.dumps(node)) and len(values) == 1 and re.fullmatch(r"[\d.]+", value):
                    out[name] = ("f64", value if "." in value else value + ".0")
        return out


# ---- the draft

class Draft:
    def __init__(self, header):
        self.h, self.t, self.used, self.rows = header, header.types, {}, []
        self.fns = [d for d in header.decls if d["kind"] == "FunctionDecl"]
        # A pointer to one of these comes out of the library, so its fields may stay unseen.
        self.made = set()
        for f in self.fns:
            r = self.t.result(f["type"]["qualType"])
            if isinstance(r, Ptr) and isinstance(r.to, Rec): self.made.add(r.to.name)
            for p in self.params(f):
                ty = self.t.read(p["type"]["qualType"])[0]
                if isinstance(ty, Ptr) and isinstance(ty.to, Ptr) and isinstance(ty.to.to, Rec): self.made.add(ty.to.to.name)

    def params(self, f): return [p for p in f.get("inner", []) if p["kind"] == "ParmVarDecl"]

    def blocks(self, name, seen=()):
        """What keeps a struct from having a layout in Wave."""
        fields = self.t.records.get(name)
        if fields is None or name in seen: return {"other"}
        out = set()
        for f in fields:
            ty = self.t.read(f["type"]["qualType"])[0]
            while isinstance(ty, Arr):
                if not ty.n: out.add("flexible array")
                ty = ty.of
            if f.get("isBitfield"): out.add("bit field")
            elif isinstance(ty, Ptr): out.add("function field" if ty.to is FN else "opaque field" if isinstance(ty.to, Rec) and self.t.records.get(ty.to.name) is None else "pointer field")
            elif isinstance(ty, Rec): out |= self.blocks(ty.name, (*seen, name))
            elif isinstance(ty, Odd): out.add(ty.why)
            if not re.fullmatch(r"[A-Za-z]\w*", f.get("name", "")): out.add("other")
        return out

    def field(self, ty):
        if isinstance(ty, Arr): return f"array[{self.field(ty.of)}, {ty.n}]"
        if isinstance(ty, Rec): self.need(ty.name); return ty.name
        return ty.name

    def need(self, name): self.used.setdefault(name, None)

    def opaque(self, name): return self.t.records.get(name) is None or bool(self.blocks(name))

    def meets(self, ty, const, result):
        """How a type passes: ("done", type), ("ask", question, names to put into it) or ("cannot", why)."""
        if ty is VOID: return "done", None
        if isinstance(ty, Int): return "done", ty.name
        if isinstance(ty, Rec): return "cannot", "struct by value"
        if isinstance(ty, Odd): return "cannot", ty.why
        if not isinstance(ty, Ptr): return "cannot", "callback" if ty is FN else "other"
        to, m = ty.to, "" if ty.const else "mut "
        if to is FN: return "cannot", "callback"
        if isinstance(to, Ptr): return "cannot", "callback" if to.to is FN else "pointer to pointer"
        if isinstance(to, Odd): return "cannot", to.why
        if isinstance(to, Arr): return "cannot", "other"
        if isinstance(to, Rec):
            if self.opaque(to.name):
                if self.t.records.get(to.name) is not None and to.name not in self.made:
                    return "cannot", "struct of pointers" if self.blocks(to.name) == {"opaque field"} else "struct"
                self.need(to.name)
                return ("ask", "owner", {"t": to.name}) if result else ("done", f"cptr[{to.name}]")
            if result: return "ask", "owner", {"t": "c_bytes"}
            self.need(to.name)
            return "ask", "struct", {"t": to.name, "m": m}
        name = "c_bytes" if to is VOID else to.name
        if result:
            t = "c_text" if name == "c_char" else "c_bytes"
            self.need(t)
            return "ask", "owner", {"t": t}
        if name == "c_char" and ty.const: return "ask", "text", {}
        if to is VOID or name == "c_char":
            self.need("c_bytes")
            return "ask", "bytes", {"m": m}
        return "ask", "length", {"t": name, "m": m}

    def function(self, f):
        ret = self.t.result(f["type"]["qualType"])
        about = {c.get("param"): said(c) for n in f.get("inner", []) if n["kind"] == "FullComment" for c in n.get("inner", []) if c["kind"] == "ParamCommandComment"}
        parts = [("", *self.meets(ret, False, True))]
        names, wide = set(), False
        for i, p in enumerate(self.params(f)):
            ty = self.t.read(p["type"]["qualType"])[0]
            wide |= isinstance(ty, Int) and ty.wide
            name = re.sub(r"^_+", "", p.get("name", "")) or f"a{i}"
            while name in WORDS or name in names or name == f["name"]: name += "_"
            names.add(name)
            parts.append((name, *self.meets(ty, False, False)))
        why = {p[2] for p in parts if p[1] == "cannot"}
        if f.get("variadic"): why.add("variadic")
        if f.get("inline") or f.get("storageClass") == "static": why.add("inline")
        asks = [(p[0], p[2], p[3]) for p in parts if p[1] == "ask"]
        row = {"kind": "function", "name": f["name"], "why": sorted(why), "asks": [a[1] for a in asks], "wide": wide or isinstance(ret, Int) and ret.wide}
        row["null"] = sorted(a[0] for a in asks if a[0] and re.search(r"(may|can) be NULL|or NULL|NULL (to|if|for)|, NULL", about.get(a[0], "")))
        words = " ".join(said(n) for n in f.get("inner", []) if n["kind"] == "FullComment")
        row["told"] = "owner" in row["asks"] and bool(re.search(r"\b(free|freed|SDL_free|destroy|SDL_Destroy\w*|SDL_Close\w*|owned by)\b", words))
        row["opaque"] = any(p[1] == "done" and p[2] and p[2].startswith("cptr") for p in parts)
        row["gives"] = isinstance(ret, Ptr) and ret.to is not FN and not isinstance(ret.to, (Ptr, Rec))
        row["how"] = "cannot" if why else "ask" if asks else "done"
        self.rows.append(row)
        if why:
            proto = f["type"]["qualType"].replace("(", f"{f['name']}(", 1)
            return "".join(f"// Not in Wave: `{f['name']}` {CANNOT[w]}.\n" for w in sorted(why)) + f"//   {proto}\n"
        text = ""
        for name, ask, into in asks:
            about_it = f"\n//     The header says: {about[name]}" if about.get(name) else ""
            text += f"// `{name or 'result'}`: {ASKS[ask][0].format(**{'m': '', 't': '', **into}).rstrip('?.')}{'?' if ask == 'owner' else '.'}{KEPT if name else ''}{about_it}\n"
        shown = lambda p: p[2] if p[1] == "done" else "undecided"
        row["parts"] = [(p[0], p[2]) if p[1] == "done" else (p[0], [a.format(**{"m": "", "t": "", **p[3]}) for a in ASKS[p[2]][1]]) for p in parts]
        ret = shown(parts[0])
        return text + line(f["name"], [(p[0], shown(p)) for p in parts[1:]], ret)

    def whole(self):
        fns, seen = [], set()
        for f in self.fns:
            if f["name"] in seen or not wanted(f["name"]): continue
            seen.add(f["name"])
            fns.append(self.function(f))
        consts = self.constants()
        records = [r for r in self.t.records if any(d["kind"] in ("RecordDecl", "TypedefDecl") and d.get("name") == r for d in self.h.decls)]
        types, done = [], set()
        def write(name):
            if name in done: return
            done.add(name)
            if name in ("c_text", "c_bytes") or self.opaque(name):
                types.append(f"type {name} = extern struct {{}}\n")
                return
            fields = [(f["name"], self.field(self.t.read(f["type"]["qualType"])[0])) for f in self.t.records[name]]
            for f in self.t.records[name]:  # what it holds goes in front of it
                ty = self.t.read(f["type"]["qualType"])[0]
                while isinstance(ty, Arr): ty = ty.of
                if isinstance(ty, Rec): write(ty.name)
            types.append(f"type {name} = extern struct {{ " + ", ".join(f"{n + '_' if n in WORDS else n}: {t}" for n, t in fields) + " }\n")
        for r in records:
            known = self.t.records[r] is not None
            why = sorted(self.blocks(r)) if known else []
            self.rows.append({"kind": "struct" if known else "opaque struct", "name": r, "why": why, "how": "cannot" if why else "done", "made": r in self.made})
            if known and not why and not ONLY: self.need(r)
        for u in sorted(self.t.unions):
            if any(d["kind"] in ("RecordDecl", "TypedefDecl") and d.get("name") == u for d in self.h.decls):
                self.rows.append({"kind": "union", "name": u, "why": ["union"], "how": "cannot"})
        for name in list(self.used): write(name)
        for d in self.h.decls:
            if d["kind"] == "VarDecl": self.rows.append({"kind": "variable", "name": d["name"], "why": ["variable"], "how": "cannot"})
            if d["kind"] == "TypedefDecl":
                ty = self.t.read(d["type"]["qualType"])[0]
                if isinstance(ty, Ptr) and ty.to is FN: self.rows.append({"kind": "function type", "name": d["name"], "why": ["callback"], "how": "cannot"})
        head = f"// Drafted from {Path(self.h.path).name}. It checks once every `undecided` has been answered.\n\n"
        return head + "".join(types) + "\n" + "".join(consts) + "\n" + "\n".join(fns)

    def constants(self):
        enums = [c["name"] for d in self.h.decls if d["kind"] == "EnumDecl" for c in d.get("inner", []) if c["kind"] == "EnumConstantDecl"]
        macros = self.h.macros()
        plain = [m[0] for m in macros if not m[1] and m[2] and m[0] not in enums]
        values = self.h.values(enums + plain)
        for name in enums: self.rows.append({"kind": "enum constant", "name": name, "how": "done", "why": []})
        for name, takes, text in macros:
            if not takes and not text or name in enums: continue  # says only that it is defined
            how = "done" if name in values else "cannot"
            self.rows.append({"kind": "macro with arguments" if takes else "macro", "name": name, "how": how, "why": [] if how == "done" else ["macro"], "text": text[:80]})
        lost = [n for n in enums if n not in values]
        if lost: sys.exit(f"no value for {lost}")
        return [f"const {n}: {values[n][0]} = {values[n][1]}\n" for n in enums + plain if n in values and wanted(n)]


def wanted(name): return not ONLY or name in ONLY


ONLY = None  # what was asked for, or everything


def line(name, params, ret):
    return f'extern "c" fn {name}({", ".join(f"{n}: {t}" for n, t in params)}){f" -> {ret}" if ret else ""} needs {{ ffi }}\n'


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("header"); p.add_argument("--own", action="append", default=[]); p.add_argument("--skip", action="append", default=[])
    p.add_argument("--only", help="names of functions and constants, with commas between them")
    p.add_argument("-I", action="append", default=[]); p.add_argument("-D", action="append", default=[]); p.add_argument("-o", required=True); p.add_argument("--counts")
    ARGS = p.parse_args()
    ARGS.header = str(Path(ARGS.header).resolve())
    flags = [f"-I{i}" for i in ARGS.I] + [f"-D{d}" for d in ARGS.D]
    ONLY = ARGS.only and set(ARGS.only.split(","))
    draft = Draft(Header(ARGS.header, ARGS.own or [ARGS.header], ARGS.skip, flags))
    Path(ARGS.o).write_text(draft.whole())
    if ARGS.counts: Path(ARGS.counts).write_text(json.dumps(draft.rows))
