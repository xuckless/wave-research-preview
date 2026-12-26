#!/usr/bin/env python3
"""Switches off each place that reports an error, one at a time, and lists those no program in tests/reject or tests/remark would miss.
Those that only `wave build` reports are looked for with the files of tests/settings and tests/headers.

One build serves every mutant: a copy of the checker under target/ takes the place to silence from an environment variable.
"""
import os, re, shutil, signal, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import cache

import verdict

ROOT = Path(__file__).resolve().parent.parent
COPY = ROOT / "target" / "mutant"
FILES = ["callback.rs", "check.rs", "check/isolate.rs", "check/par.rs", "export.rs", "flow.rs", "source.rs", "types.rs", "settings.rs", "native.rs", "headers.rs", "package.rs", "project.rs", "ceiling.rs", "reach.rs"]
# What is wrong here shows with one of these, and with nothing else.
BUILT = {"settings.rs": "settings packages", "native.rs": "settings packages", "headers.rs": "checked headers settings libraries",
         "source.rs": "checked packages", "package.rs": "packages", "project.rs": "packages", "ceiling.rs": "packages", "reach.rs": "packages"}
REPORTERS = "say|bad|leak|outlives|ask|count|put|unmarked|no_work"
# Files without a `say` name the code where they make the diagnostic.
NAMED = r"Diag::new\((\"E\d+\")"
# These pass their caller's line on to `say`.
FORWARDERS = re.compile(r"fn (bad|leak|outlives|ask|count|unmarked|no_work)\(")
MUTED = ('std::env::var("MUTE").is_ok_and(|m| m == format!("{}:{}", place.0.rsplit(\'/\').next().unwrap(), place.1))')
# The endless ones would only cost time.
SKIP_CODES = {"nothing"}
SKIP = {"example_endless", "example_idle", "example_idle_list", "example_idle_removed", "example_idle_copy", "example_idle_equal", "example_idle_text", "par_idle", "await_par_idle"}
# In MB. Without a check a program may ask for memory without end, faster than the limit of time can stop it.
MOST_MEMORY = 1000


def watch_memory():
    """Ends each program of ours that takes too much, which counts as noticed. macOS has no limit that a program could be given."""
    while True:
        rows = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True).stdout.splitlines()
        for pid, parent, size in (map(int, row.split()) for row in rows):
            if parent == os.getpid() and size > MOST_MEMORY * 1000:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
        time.sleep(0.1)


def instrument(text):
    text = re.sub(rf"\b(self|cx)\.({REPORTERS})\(", r"\1.\2(PLACE, ", text)
    text = re.sub(NAMED, lambda m: f'Diag::new({{ let place = PLACE; if {MUTED} {{ "MUTED" }} else {{ {m[1]} }} }}', text)
    text = re.sub(rf"fn ({REPORTERS})\(&mut self, ", r"fn \1(&mut self, place: (&str, u32), ", text)
    lines, forwards = [], False
    for l in text.split("\n"):
        forwards = bool(FORWARDERS.search(l)) or (forwards and l != "    }")
        lines.append(re.sub(r"\.(say|put)\(PLACE, ", r".\1(place, ", l) if forwards else l)
    # A question of `headers.rs` is not asked, and in other files the code is another one.
    text = re.sub(r"(fn put\(&mut self, [^\n]*\n)", lambda m: m[1] + f"        if {MUTED} {{ return }}\n", "\n".join(lines))
    head = r"(fn say\(&mut self, place: \(&str, u32\), code: &'static str[^\n]*\n)"
    return re.sub(head, lambda m: m[1] + f'        let code = if {MUTED} {{ "MUTED" }} else {{ code }};\n', text).replace("PLACE", "(file!(), line!())")


def build():
    # `explain` holds programs from the tests, and `driver` what comes from elsewhere.
    for d in ("src", "tests", "vendor"):
        shutil.copytree(ROOT / d, COPY / d, dirs_exist_ok=True)
    shutil.copy(ROOT / "Cargo.toml", COPY)
    for f in FILES:
        (COPY / "src" / f).write_text(instrument((ROOT / "src" / f).read_text()))
    main = (ROOT / "src" / "main.rs").read_text()
    last = "    diags.extend(wrong);\n"
    assert last in main, "main.rs changed: say where all diagnostics are together"
    first = "    let (mut world, diags) = types::collect(source.clone());\n"
    assert first in main, "main.rs changed: say where the diagnostics about declarations are together"
    drop = '    diags.retain(|d| d.code != "MUTED");\n'
    reads = "        if !diags.is_empty() {\n            return Err(refused(stage)(diags));\n"
    assert reads in main, "main.rs changed: say where the diagnostics about imports are together"
    main = main.replace(reads, '        let diags: Vec<Diag> = diags.into_iter().filter(|d| d.code != "MUTED").collect();\n' + reads)
    main = main.replace(last, last + drop).replace(first, first.replace("diags", "mut diags") + drop)
    (COPY / "src" / "main.rs").write_text(main)
    headers = (COPY / "src" / "headers.rs").read_text()
    for last in ("    // There is no code as long as anything is wrong.\n", "    diags.sort_by_key(|d| d.at.start);\n"):
        assert last in headers, "headers.rs changed: say where all diagnostics are together"
        headers = headers.replace(last, drop + last)
    (COPY / "src" / "headers.rs").write_text(headers)
    subprocess.run(["cargo", "build", "-q"], cwd=COPY, check=True, env={**os.environ, "RUSTFLAGS": "-Awarnings"})
    return COPY / "target" / "debug" / "wave"


def roots(folder):
    """A program of several files is a folder, and its root has the folder's name."""
    found = (p / f"{p.name}.wave" if p.is_dir() else p for p in folder.iterdir())
    return sorted(p for p in found if p.suffix == ".wave")


def beside(toml):
    """A folder with this `wave.toml`, the C files that it may name and a program, as in tests/c/mod.rs."""
    folder = COPY / "settings" / toml.stem / "folder"
    shutil.rmtree(folder.parent, ignore_errors=True)
    shutil.copytree(ROOT / "tests" / "settings" / "lib", folder / "lib")
    (folder.parent / "outside.h").write_text("int outside(void);\n")
    (folder.parent / "outside.c").write_text("int outside(void) { return 1; }\n")
    (folder / "lib" / "linked.c").symlink_to("../../outside.c")
    shutil.copy(toml, folder / "wave.toml")
    (folder / "main.wave").write_text('extern "c" fn abs(n: c_int) -> c_int needs { ffi }\n'
                                       "fn main() needs {} { }\n")
    return folder / "main.wave"


def packages():
    """Each folder of tests/packages with `check` or `build`, and its `wave.toml` alone among other packages, as in its mod.rs."""
    here = ROOT / "tests" / "packages"
    app = lambda p: p / "app" if (p / "app").is_dir() else p
    found = [(["check"], app(p)) for p in sorted((here / "cases").iterdir())]
    found += [(["build", "-o", COPY / "package"], app(p)) for p in sorted((here / "built").iterdir())]
    for toml in sorted((here / "settings").glob("*.toml")):
        folder = COPY / "packages" / toml.stem
        shutil.rmtree(folder, ignore_errors=True)
        shutil.copytree(here / "settings" / "around", folder)
        shutil.copy(toml, folder / "folder" / "wave.toml")
        found.append((["check"], folder / "folder"))
    first = lambda p: (p / "wave.toml").read_text().split()[1]
    return [(words, first(p), p) for words, p in found if first(p) not in SKIP_CODES]


def places(files=FILES):
    """Each place of these files that reports an error: where it is, how the copy names it and which kind of run finds it, and its line."""
    # The added lines shift the copy: a place is silenced by its line there, and shown by its line here.
    report = re.compile(rf"\b(self|cx)\.({REPORTERS})\(|{NAMED}|Diag::new\(\{{ let place")
    sites = []
    for f in files:
        here, there = ([(i, l.strip()) for i, l in enumerate((d / "src" / f).read_text().split("\n"), 1) if report.search(l)] for d in (ROOT, COPY))
        # A helper that passes its caller's line on is not a place of its own.
        sites += [(f"{f}:{i}", (f"{Path(f).name}:{j}", BUILT.get(f, "checked")), l) for (i, l), (j, k) in zip(here, there, strict=True) if "line!()" in k]
    return sites


def main():
    wave = build()
    programs = [(p, p.read_text(errors="replace").split()[1]) for d in ("reject", "remark") for p in roots(ROOT / "tests" / d) if p.stem not in SKIP]
    checked = [(["check", p], code) for p, code in programs if code not in SKIP_CODES]
    tomls = [(p, p.read_text(errors="replace").split()[1]) for p in sorted((ROOT / "tests" / "settings").glob("*.toml"))]
    settings = [(["build", beside(p), "-o", COPY / "settings" / p.stem / "main"], code) for p, code in tomls if code not in SKIP_CODES]
    externs = [(p, p.read_text().split()[1]) for p in roots(ROOT / "tests" / "headers")]
    headers = [(["build", p, "-o", COPY / "header.c"], code) for p, code in externs if code not in SKIP_CODES]
    # What `tests/lib.py` has refused with a code.
    refused = [(p, p.read_text().split()[1]) for p in roots(ROOT / "tests" / "lib" / "refused")]
    (COPY / "refused").mkdir(exist_ok=True)
    libraries = [(["build", "--lib", p, "-o", COPY / "refused" / p.stem], code) for p, code in refused if code.startswith("E")]
    programs = {"checked": checked, "settings": settings, "headers": headers, "libraries": libraries, "packages": packages()}

    def noticed(site, of):
        for words, code, *folder in sum(map(programs.get, of.split()), []):
            try:
                r = subprocess.run([wave, *words], capture_output=True, text=True, env={**os.environ, "MUTE": site}, cwd=folder[0] if folder else None, timeout=60)
            except subprocess.TimeoutExpired:
                return True
            if f": {code} " not in r.stdout + r.stderr:
                return True
        return False

    threading.Thread(target=watch_memory, daemon=True).start()
    assert not any(noticed("nothing", of) for of in programs), "the copy must behave like the checker"
    # Such as `tools/mutate.py headers.rs`.
    sites = places(sys.argv[1:] or FILES)
    with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        results = list(pool.map(lambda s: noticed(*s[1]), sites))
    missed = [(here, line) for (here, _, line), ok in zip(sites, results) if not ok]
    return verdict.over(len(sites), [f"src/{site}: {line[:140]}" for site, line in missed], f"{len(sites)} places report an error; {len(missed)} can be switched off unnoticed")


if __name__ == "__main__":
    sys.exit(main())
