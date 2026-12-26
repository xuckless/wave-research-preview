"""What `packages/fetch.py` leaves out of AWS-LC and s2n-tls, and which files of ours it puts around them. `[c]` has no options for
Clang, so what their builds do by options and folders for headers is said by files here.

  python3 packages/tls.py CLANG...   puts wave_tls_ in front of the names that this Clang makes of the package and that have none yet

After a new release that is done for each system and processor, since each has some of its own, and it needs `nm`:

  for arch in arm64 x86_64; do python3 packages/tls.py clang --target=$arch-apple-macos; done
  for arch in aarch64 x86_64; do python3 packages/tls.py zig cc -target $arch-linux-gnu; done
"""
import concurrent.futures, os, re, subprocess, sys, tempfile

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tls")
FIPS = "aws-lc/crypto/fipsmodule/"
BIGNUM = "aws-lc/third_party/s2n-bignum/s2n-bignum-imported/"
# These say what is compiled.
LISTS = ["aws-lc/crypto/CMakeLists.txt", FIPS + "CMakeLists.txt"]
SYSTEMS = "ios-aarch64|linux-aarch64|mac-x86_64|linux-x86_64"
ARM, X86 = "defined(__aarch64__)", "defined(__x86_64__)"
# The headers here are included by the name in a macro.
BY_MACRO = rf"{FIPS}(ml_kem|ml_dsa)/\w+\.h"
# Only arm64 calls it, and the assembler of macOS reads `$0` in its macros as an argument.
UNUSED = {BIGNUM + "x86_att/fastmul/bignum_emontredc_8n.S"}
# Its last act would be a function that wipes keys while the program ends. A package has none that nobody calls.
FIRST = {FIPS + "bcm.c": "#define destructor\n"}
# Assembly includes these without their folder.
BARE = ["_internal_s2n_bignum.h", "_internal_s2n_bignum_arm.h", "_internal_s2n_bignum_x86_att.h"]
# The release has them empty.
PREFIXED = ["openssl/boringssl_prefix_symbols.h", "openssl/boringssl_prefix_symbols_asm.h"]
NOTE = "/* Written by packages/tls.py. */\n"
OPTIONS = "-O1 -std=gnu11 -fbracket-depth=65536 -w -I . -c -o".split()


def sources(files):
    """What is compiled, and for which processor a file is that does not say so itself."""
    crypto, fips = (re.sub(r"#.*", "", files[p].decode()) for p in LISTS)
    crypto = crypto[crypto.index("add_library(\n  crypto_objects"):]
    found = {("aws-lc/generated-src/" if n == "err_data.c" else "aws-lc/crypto/") + n: None for n in re.findall(r"^\s+([\w/.-]+\.c)$", crypto[:crypto.index("\n)")], re.M)}
    found |= {FIPS + n: None for n in ("bcm.c", "fips_shared_support.c", "cpucap/cpucap.c")}
    found["aws-lc/crypto/hrss/asm/poly_rq_mul.S"] = None
    found |= {f"{BIGNUM}{d}/{n}": chip for n in re.findall(r"\$\{S2N_BIGNUM_DIR\}/([\w/]+\.S)", fips) for d, chip in (("arm", ARM), ("x86_att", X86)) if f"{BIGNUM}{d}/{n}" in files}
    found |= {"aws-lc/" + p: ARM for p in re.findall(r"\$\{AWSLC_SOURCE_DIR\}/(third_party/[\w/.-]+/arm/[\w/.-]+\.S)", fips)}
    for p in files:
        native = re.fullmatch(FIPS + r"(ml_kem/mlkem|ml_dsa/mldsa)/native/(aarch64|x86_64)/.*\.S", p)
        if native:
            found[p] = ARM if native[2] == "aarch64" else X86
        elif re.fullmatch(rf"aws-lc/generated-src/({SYSTEMS})/crypto/.*\.S|(crypto|error|stuffer|utils|tls)/.*\.c", p):
            found[p] = None
    return {p: found[p] for p in sorted(found.keys() - UNUSED)}


def around(files):
    """Those of `files`, bytes by place, that a source includes, whatever the conditions around that are, and ours by place."""
    compiled = sources(files)
    ours = {n: f'#include "{BIGNUM}include/{n}"\n' for n in BARE}
    taken, todo = set(LISTS), [*compiled, *(BIGNUM + "include/" + n for n in BARE), *(p for p in files if re.fullmatch(BY_MACRO, p))]
    while todo:
        at = todo.pop()
        if at in taken:
            continue
        taken.add(at)
        for quote, name in re.findall(r'^\s*#\s*include\s*([<"])([^>"]+)[>"]', files[at].decode(errors="replace"), re.M):
            near = os.path.normpath(os.path.join(os.path.dirname(at), name))
            to = next((p for p in [near] * (quote == '"') + [os.path.normpath(d + name) for d in ("", "aws-lc/include/", "api/")] if p in files), None)
            # AWS-LC names some from its folder `include`, and s2n-tls from `api`. Ours lies where Clang looks first.
            if to and to not in (near, name):
                lead = near if name.startswith("../") else name
                ours[lead] = f'#include "{os.path.relpath(to, os.path.dirname(lead))}"\n'
            todo += [to] if to else []
    for path, chip in compiled.items():
        kind = "aws-lc" if path.startswith("aws-lc/") else "s2n"
        short = path.removeprefix("aws-lc/").replace("third_party/s2n-bignum/s2n-bignum-", "bignum/").replace("crypto/fipsmodule/", "fips/")
        text = f'#include "../with-{kind}.h"\n{FIRST.get(path, "")}#include "../{path}"\n'
        ours[f"made/{kind}-{re.sub(r'[/.]', '-', short[:-2])}{path[-2:]}"] = f"#if {chip}\n{text}#endif\n" if chip else text
    ours |= prefixes(known())
    return {p: files[p] for p in taken - set(PREFIXED)}, {p: (NOTE + text).encode() for p, text in ours.items()}


def prefixes(names):
    """So that a program may have another libcrypto too."""
    plain, assembly = ("".join(f"#define {mark}{n} {mark}wave_tls_{n}\n" for n in sorted(names)) for mark in ("", "_"))
    return dict(zip(PREFIXED, [f"#pragma once\n#define BORINGSSL_PREFIX wave_tls\n{plain}", f'#ifdef __APPLE__\n{assembly}#else\n#include "{PREFIXED[0]}"\n#endif\n']))


def known():
    path = os.path.join(HERE, PREFIXED[0])
    return set(re.findall(r" wave_tls_(\w+)$", open(path).read(), re.M)) if os.path.exists(path) else set()


def main():
    with tempfile.TemporaryDirectory() as made, concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as many:
        names = [n for n in sorted(os.listdir(os.path.join(HERE, "made"))) if n.startswith("aws-lc-")]
        compile = lambda n: subprocess.run([*sys.argv[1:], *OPTIONS, os.path.join(made, n + ".o"), "made/" + n], cwd=HERE, check=True)
        list(many.map(compile, names))
        shown = "".join(subprocess.run(["nm", "-g", os.path.join(made, n + ".o")], check=True, capture_output=True, text=True).stdout for n in names)
    # macOS puts a `_` in front.
    mark = "_" if re.search(r" T _wave_tls_|^\S+ T _OPENSSL_", shown, re.M) else ""
    new = {n for n in re.findall(rf"^[0-9a-f]+ [A-TV-Z] {mark}(\w+)$", shown, re.M) if not n.startswith("wave_tls_")}
    for path, text in prefixes(known() | new).items():
        with open(os.path.join(HERE, path), "w") as f:
            f.write(NOTE + text)
    print(f"{len(new)} new names")


if __name__ == "__main__":
    main()
