#!/usr/bin/env python3
"""Switches off each place that reports an error, one at a time, and lists those no program in tests/reject or tests/remark would miss.

One build serves every mutant: a copy of the checker under target/ takes the place to silence from an environment variable.
"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COPY = ROOT / "target" / "mutant"
FILES = ["check.rs", "check/par.rs", "export.rs", "flow.rs", "source.rs", "types.rs"]
REPORTERS = "say|bad|leak|outlives"
# export.rs, source.rs and types.rs have no `say`: they name the code where they make the diagnostic.
NAMED = r"Diag::new\((\"E\d+\")"
# These pass their caller's line on to `say`.
FORWARDERS = re.compile(r"fn (bad|leak|outlives)\(")
MUTED = ('std::env::var("MUTE").is_ok_and(|m| m == format!("{}:{}", place.0.rsplit(\'/\').next().unwrap(), place.1))')
# The endless ones would only cost time.
SKIP_CODES = {"nothing"}
SKIP = {"example_endless", "example_idle", "example_idle_list", "example_idle_removed", "example_idle_copy", "example_idle_equal", "example_idle_text", "par_idle", "await_par_idle"}


def instrument(text):
    text = re.sub(rf"\b(self|cx)\.({REPORTERS})\(", r"\1.\2(PLACE, ", text)
    text = re.sub(NAMED, lambda m: f'Diag::new({{ let place = PLACE; if {MUTED} {{ "MUTED" }} else {{ {m[1]} }} }}', text)
    text = re.sub(rf"fn ({REPORTERS})\(&mut self, ", r"fn \1(&mut self, place: (&str, u32), ", text)
    lines, forwards = [], False
    for l in text.split("\n"):
        forwards = bool(FORWARDERS.search(l)) or (forwards and l != "    }")
        lines.append(l.replace(".say(PLACE, ", ".say(place, ") if forwards else l)
    head = r"(fn say\(&mut self, place: \(&str, u32\), code: &'static str[^\n]*\n)"
    return re.sub(head, lambda m: m[1] + f'        let code = if {MUTED} {{ "MUTED" }} else {{ code }};\n', "\n".join(lines)).replace("PLACE", "(file!(), line!())")


def build():
    # `explain` holds programs from the tests, and `driver` what comes from elsewhere.
    for d in ("src", "tests", "vendor"):
        shutil.copytree(ROOT / d, COPY / d, dirs_exist_ok=True)
    shutil.copy(ROOT / "Cargo.toml", COPY)
    for f in FILES:
        (COPY / "src" / f).write_text(instrument((ROOT / "src" / f).read_text()))
    main = (ROOT / "src" / "main.rs").read_text()
    last = "    diags.extend(flow::check(&world, &program));\n"
    assert last in main, "main.rs changed: say where all diagnostics are together"
    first = "    let (world, diags) = types::collect(source.clone());\n"
    assert first in main, "main.rs changed: say where the diagnostics about declarations are together"
    drop = '    diags.retain(|d| d.code != "MUTED");\n'
    reads = "        if !diags.is_empty() {\n            return Err(refused(stage)(diags));\n"
    assert reads in main, "main.rs changed: say where the diagnostics about imports are together"
    main = main.replace(reads, '        let diags: Vec<Diag> = diags.into_iter().filter(|d| d.code != "MUTED").collect();\n' + reads)
    main = main.replace(last, last + drop).replace(first, first.replace("diags", "mut diags") + drop)
    (COPY / "src" / "main.rs").write_text(main)
    subprocess.run(["cargo", "build", "-q"], cwd=COPY, check=True, env={**os.environ, "RUSTFLAGS": "-Awarnings"})
    return COPY / "target" / "debug" / "wave"


def roots(folder):
    """A program of several files is a folder, and its root has the folder's name."""
    found = (p / f"{p.name}.wave" if p.is_dir() else p for p in folder.iterdir())
    return sorted(p for p in found if p.suffix == ".wave")


def main():
    wave = build()
    programs = [(p, p.read_text().split()[1]) for d in ("reject", "remark") for p in roots(ROOT / "tests" / d) if p.stem not in SKIP]
    programs = [(p, code) for p, code in programs if code not in SKIP_CODES]

    def noticed(site):
        for p, code in programs:
            try:
                r = subprocess.run([wave, "check", p], capture_output=True, text=True, env={**os.environ, "MUTE": site}, timeout=10)
            except subprocess.TimeoutExpired:
                return True
            if f": {code} " not in r.stdout:
                return True
        return False

    assert not noticed("nothing"), "the copy must behave like the checker"
    # The added lines shift the copy: a place is silenced by its line there, and shown by its line here.
    report = re.compile(rf"\b(self|cx)\.({REPORTERS})\(|{NAMED}|Diag::new\(\{{ let place")
    sites = []
    for f in FILES:
        here, there = ([(i, l.strip()) for i, l in enumerate((d / "src" / f).read_text().split("\n"), 1) if report.search(l)] for d in (ROOT, COPY))
        # A helper that passes its caller's line on is not a place of its own.
        sites += [(f"{f}:{i}", f"{Path(f).name}:{j}", l) for (i, l), (j, k) in zip(here, there, strict=True) if "line!()" in k]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        results = list(pool.map(noticed, (there for _, there, _ in sites)))
    missed = [(here, line) for (here, _, line), ok in zip(sites, results) if not ok]
    print(f"{len(sites)} places report an error; {len(missed)} can be switched off unnoticed")
    for site, line in missed:
        print(f"src/{site}: {line[:140]}")
    return bool(missed)


if __name__ == "__main__":
    sys.exit(main())
