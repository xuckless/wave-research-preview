#!/usr/bin/env python3
"""Small models write and repair small programs in Wave, Go and Rust, with the compiler's messages to go by.

    python3 run.py --check                                    every answer passes, every planted mistake is noticed
    WAVE=… python3 run.py MODEL URL REPEATS OUT.jsonl [LANGUAGES]    URL is a server with the chat interface of llama.cpp

A model sees the task, two or three examples, and after each try what went wrong, up to TRIES times. For Wave it gets GUIDE.md as
well, since it cannot know the language. Hidden cases decide. What it writes runs without network, and can write only to its own folder.
WAVE names another compiler than the one in target/release. Needs macOS (`sandbox-exec`), Go, Rust and `cargo build --release`."""
import collections, json, os, re, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path
from tasks import TASKS

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parents[2] / "tools"))
import cache

WAVE = os.environ.get("WAVE", str(HERE.parents[2] / "target/release/wave"))
TRIES = 6
LANGUAGES = {
    "wave": dict(name="Wave", file="p.wave", builds=[[WAVE, "check", "p.wave"], [WAVE, "build", "p.wave", "-o", "p"]]),
    "go": dict(name="Go", file="p.go", builds=[["go", "build", "-o", "p", "p.go"]]),
    "rs": dict(name="Rust", file="p.rs", builds=[["rustc", "--edition", "2021", "-A", "warnings", "-O", "-o", "p", "p.rs"]]),
}


def boxed(command, folder, seconds, network="(deny network*)"):
    """Runs a command that may write only to its folder, and gives its exit code and what it printed."""
    rule = f'(version 1)(allow default){network}(deny file-write*)(allow file-write* (subpath "{folder}") (literal "/dev/null"))'
    env = {**os.environ, "TMPDIR": str(folder), "GOCACHE": str(folder.parent / "go-cache"), "GOFLAGS": "-mod=mod", "GO111MODULE": "off", "GOTELEMETRY": "off"}
    if command[0] == "go":
        rule = rule.replace("(literal", f'(subpath "{folder.parent}") (literal')
    try:
        p = subprocess.run(["sandbox-exec", "-p", rule, *command], cwd=folder, env=env, capture_output=True, timeout=seconds)
        return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return None, "", f"stopped after {seconds} seconds"


def build(lang, text, folder):
    """Empty when it builds, or the compiler's messages."""
    (folder / LANGUAGES[lang]["file"]).write_text(text)
    (folder / "p").unlink(missing_ok=True)
    for command in LANGUAGES[lang]["builds"]:
        code, out, err = boxed(command, folder, 60)
        if code != 0:
            return (out + err).strip() or "the compiler failed without a message"
    return ""


def failures(cases, folder):
    wrong = []
    for arg, want, code in cases:
        got, out, err = boxed(["./p", arg], folder, 5)
        if (out, got) != (want, code):
            wrong.append(f"argument {arg!r}: expected {want!r} and exit code {code}, got {out!r} and exit code {got}" + (f", with the message {err.strip()[:200]!r}" if err.strip() else ""))
    return wrong


def ask(url, messages, seed):
    body = json.dumps(dict(messages=messages, temperature=0.4, seed=seed, max_tokens=2500, cache_prompt=True)).encode()
    request = urllib.request.Request(url + "/v1/chat/completions", body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=600) as r:
        return json.load(r)["choices"][0]["message"]["content"]


def planted(name, lang):
    text = (HERE / "answers" / f"{name}.{lang}").read_text()
    old, new = TASKS[name]["bug"][lang]
    assert text.count(old) == 1, (name, lang, text.count(old))
    return text.replace(old, new)


def attempt(url, name, kind, lang, seed, folder):
    task, spec = TASKS[name], LANGUAGES[lang]
    system = f"You write programs in {spec['name']}. Answer with one complete program in a single code block, and nothing else. Use only the standard library."
    if lang == "wave":
        system += " Wave is a new language that you do not know. This is its guide:\n\n" + (HERE.parent / "GUIDE.md").read_text()
    examples = "\n".join(f"- argument {a!r}: prints {w!r}, exit code {c}" for a, w, c in task["seen"])
    first = f"Write a {spec['name']} program that takes one command line argument.\n\n{task['ask']}\n\nExamples:\n{examples}"
    text = None
    if kind == "fix":
        text = planted(name, lang)
        (folder / "p").unlink(missing_ok=True)
        assert build(lang, text, folder) == ""
        wrong = failures(task["hidden"], folder)[0]
        first = f"This {spec['name']} program has one mistake. What it should do:\n\n{task['ask']}\n\nExamples:\n{examples}\n\nThe program:\n\n```\n{text}```\n\nWhat goes wrong: {wrong}\n\nFind the mistake and answer with the whole corrected program."
    said, steps = "", []
    for n in range(TRIES):
        messages = [dict(role="system", content=system), dict(role="user", content=first)]
        if n:
            messages += [dict(role="assistant", content=f"```\n{text}\n```"), dict(role="user", content=f"{said}\n\nAnswer with the whole corrected program.")]
        answer = ask(url, messages, seed * 100 + n)
        blocks = re.findall(r"```[^\n]*\n(.*?)(?:```|\Z)", answer, re.S)
        text = max(blocks, key=len) if blocks else answer
        errors = build(lang, text, folder)
        if errors:
            steps.append(dict(step="build", codes=re.findall(r"\bE\d{4}\b", errors), text=text, said=errors[:3000]))
            said = "It does not compile:\n\n" + errors[:3000]
            continue
        wrong = failures(task["seen"], folder)
        steps.append(dict(step="wrong" if wrong else "passes", text=text, said="\n".join(wrong)[:1500]))
        if not wrong:
            break
        said = "It compiles, but gives wrong answers:\n\n" + "\n".join(wrong)[:1500]
    built = steps[-1]["step"] != "build"
    hidden = failures(task["hidden"], folder) if built else ["it was never built"]
    return dict(task=name, kind=kind, lang=lang, seed=seed, built=built, right=not hidden, tries=len(steps), hidden=hidden, steps=steps)


def check(folder):
    for name, task in TASKS.items():
        for lang in LANGUAGES:
            text = (HERE / "answers" / f"{name}.{lang}").read_text()
            bad = build(lang, text, folder) or failures(task["seen"] + task["hidden"], folder)
            assert not bad, (name, lang, bad)
            assert not build(lang, planted(name, lang), folder), (name, lang, "the planted mistake does not build")
            assert failures(task["hidden"], folder), (name, lang, "nothing notices the planted mistake")
    print(f"{len(TASKS)} tasks in {len(LANGUAGES)} languages: every answer passes, every planted mistake is noticed")


def main():
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d).resolve() / "work"
        folder.mkdir()
        if sys.argv[1:] == ["--check"]:
            return check(folder)
        model, url, repeats, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), Path(sys.argv[4])
        langs = sys.argv[5].split(",") if len(sys.argv) > 5 else list(LANGUAGES)
        with out.open("a") as log:
            for seed in range(repeats):
                for name in TASKS:
                    for kind in ("write", "fix"):
                        for lang in langs:
                            start = time.time()
                            r = dict(model=model, **attempt(url, name, kind, lang, seed, folder), seconds=0)
                            r["seconds"] = round(time.time() - start, 1)
                            log.write(json.dumps(r) + "\n")
                            log.flush()
                            print(model, seed, name, kind, lang, "right" if r["right"] else "built" if r["built"] else "-", r["tries"], f"{r['seconds']}s", flush=True)


if __name__ == "__main__":
    main()
