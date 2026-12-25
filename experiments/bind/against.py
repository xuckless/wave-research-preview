#!/usr/bin/env python3
"""Has Clang compare the `extern "c"` declarations and structs of a Wave file with the real header.

    python3 experiments/bind/against.py FILE.wave HEADER [-I DIR]... [-D NAME=X]... [--target TARGET]

It reads the Wave text and nothing that bind.py knew, so a mistake there shows here. The questions are asked in C++,
because only templates can take the type of a function apart; the header is included as C. Exits with 1 if Clang objects.
With a target, such as `x86_64-windows-gnu`, it asks the Clang inside `zig`, which has the headers of other systems."""
import argparse, re, subprocess, sys

IN_C = {"bool": "bool", "i8": "int8_t", "i16": "int16_t", "i32": "int32_t", "i64": "int64_t", "u8": "uint8_t", "u16": "uint16_t", "u32": "uint32_t", "u64": "uint64_t",
        "f32": "float", "f64": "double", "c_char": "char", "c_short": "short", "c_ushort": "unsigned short", "c_int": "int", "c_uint": "unsigned int", "c_long": "long",
        "c_ulong": "unsigned long", "c_longlong": "long long", "c_ulonglong": "unsigned long long"}
ANY = ("c_text", "c_bytes")  # the two opaque types that stand for no type of the header
RULES = r"""
#include <stddef.h>
#include <stdint.h>
#include <type_traits>
extern "C" {
#include "HEADER"
}
struct c_text; struct c_bytes;
template<class T> struct bare { using type = std::remove_cv_t<T>; };
template<class T> using plain = typename bare<T>::type;
template<class T, bool = std::is_enum_v<T>> struct under { using type = T; };
template<class T> struct under<T, true> { using type = std::underlying_type_t<T>; };
// A number of the same size and the same kind. Two names for one size, such as `long` and `long long`, are the same.
template<class W, class H> constexpr bool number() {
    using C = typename under<plain<H>>::type;
    if constexpr (!std::is_arithmetic_v<W> || !std::is_arithmetic_v<C>) return false;
    else return sizeof(W) == sizeof(C) && std::is_floating_point_v<W> == std::is_floating_point_v<C> && std::is_same_v<W, bool> == std::is_same_v<C, bool>
        && std::is_signed_v<W> == std::is_signed_v<C>;
}
template<class W, class H> constexpr bool element() {
    using C = plain<H>;
    if constexpr (std::is_same_v<W, C>) return true;
    else if constexpr (std::is_void_v<C>) return true;
    else if constexpr (std::is_arithmetic_v<W> && (std::is_arithmetic_v<C> || std::is_enum_v<C>)) return number<W, C>() || (sizeof(W) == 1 && sizeof(C) == 1 && !std::is_same_v<C, bool>);
    else return false;
}
template<class W> struct lent {};            // read: C must promise not to write
template<class W> struct changed {};         // `mut`: C must not have promised it
template<class W> struct opaque {};          // `cptr`
struct text {};                              // `cstr`
template<class W, class H> struct fits { static constexpr bool ok = number<W, H>(); };
template<> struct fits<void, void> { static constexpr bool ok = true; };
template<class W, class T> struct fits<lent<W>, T *> { static constexpr bool ok = std::is_const_v<T> && element<W, T>(); };
template<class W, class T> struct fits<changed<W>, T *> { static constexpr bool ok = !std::is_const_v<T> && element<W, T>(); };
template<class T> struct fits<text, T *> { static constexpr bool ok = std::is_const_v<T> && std::is_same_v<plain<T>, char>; };
template<class W, class T> struct fits<opaque<W>, T *> { static constexpr bool ok = std::is_same_v<W, plain<T>> || std::is_void_v<plain<T>>; };
template<class T> struct fits<opaque<c_text>, T *> { static constexpr bool ok = sizeof(char) == 1 && (std::is_same_v<plain<T>, char> || std::is_same_v<plain<T>, unsigned char> || std::is_void_v<plain<T>>); };
template<class T> struct fits<opaque<c_bytes>, T *> { static constexpr bool ok = !std::is_function_v<T>; };
template<class R, class... W> struct wave {
    template<class S, class... H> static constexpr bool result(S (*)(H...)) { return fits<R, S>::ok; }
    template<class S, class... H> static constexpr bool count(S (*)(H...)) { return sizeof...(W) == sizeof...(H); }
    template<class S, class... H> static constexpr bool params(S (*)(H...)) { if constexpr (sizeof...(W) == sizeof...(H)) return (fits<W, H>::ok && ...); else return true; }
    template<class S, class... H> static constexpr bool result(S (*)(H..., ...)) { return false; }
};
"""


def split(text):
    out, depth, last = [], 0, ""
    for c in text:
        depth += (c in "[(") - (c in "])")
        if c == "," and not depth: out.append(last.strip()); last = ""
        else: last += c
    return out + [last.strip()] if last.strip() else out


def c_type(t):
    """How the rules above see a type in a signature."""
    mut, t = t.startswith("mut "), t.removeprefix("mut ")
    if m := re.fullmatch(r"option\[(.*)\]", t): t = m[1]
    if m := re.fullmatch(r"cptr\[(\w+)\]", t): return f"opaque<{m[1] if m[1] in ANY else '::' + m[1]}>"
    if t == "cstr": return "text"
    held = "changed" if mut else "lent"
    if m := re.fullmatch(r"slice\[(\w+)\]", t): return f"{held}<{IN_C.get(m[1], '::' + m[1])}>"
    return IN_C[t] if t in IN_C else f"{held}<::{t}>"


def field(t, name):
    dims = ""
    while m := re.fullmatch(r"array\[(.*), (\d+)\]", t): t, dims = m[1], dims + f"[{m[2]}]"
    return f"{IN_C.get(t, 'mirror_' + t)} {name}{dims};"


def questions(wave):
    out = []
    for name, body in re.findall(r"^type (\w+) = extern struct \{ (.+) \}$", wave, re.M):
        fields = [f.split(": ", 1) for f in split(body)]
        out.append(f"struct mirror_{name} {{ {' '.join(field(t, n) for n, t in fields)} }};")
        out.append(f'static_assert(sizeof(mirror_{name}) == sizeof(::{name}), "{name}: its size");')
        for n, t in fields:
            c = n.rstrip("_") if n.endswith("_") else n
            out.append(f'static_assert(offsetof(mirror_{name}, {n}) == offsetof(::{name}, {c}) && sizeof(mirror_{name}::{n}) == sizeof(::{name}::{c}), "{name}.{n}: its place");')
            if t in IN_C: out.append(f'static_assert(number<{IN_C[t]}, decltype(::{name}::{c})>(), "{name}.{n}: its type");')
    for name, params, ret in re.findall(r'^extern "c" fn (\w+)\((.*)\)(?: -> (\S+(?: \S+)?))? needs', wave, re.M):
        types = [c_type(ret) if ret else "void"] + [c_type(p.split(": ", 1)[1]) for p in split(params)]
        for part in ("result", "count", "params"):
            out.append(f'static_assert(wave<{", ".join(types)}>::{part}(&::{name}), "{name}: its {part}");')
    return out


def compare(path, header, flags, target=None):
    """What Clang objects to, and how many questions it was asked."""
    asked = questions(open(path).read())
    text = RULES.replace("HEADER", header) + "\n".join(asked)
    clang = ["zig", "c++", "-target", target, "-c", "-o", "/dev/null"] if target else ["clang", "-fsyntax-only"]
    got = subprocess.run(["nice", *clang, "-x", "c++", "-std=c++17", "-ferror-limit=0", "-w", "-Wno-invalid-offsetof", *flags, "-"], input=text, capture_output=True, text=True, timeout=300)
    return re.findall(r":\d+: (?:fatal )?error: (.*)", got.stderr), len(asked)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("wave"); p.add_argument("header"); p.add_argument("-I", action="append", default=[]); p.add_argument("-D", action="append", default=[]); p.add_argument("--target")
    a = p.parse_args()
    wrong, asked = compare(a.wave, a.header, [f"-I{i}" for i in a.I] + [f"-D{d}" for d in a.D], a.target)
    print("\n".join(wrong) or f"Clang agrees with all {asked}")
    sys.exit(bool(wrong))
