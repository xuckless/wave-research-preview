#!/usr/bin/env python3
"""An agent run by the OpenCode command line does three jobs in Wave, Go and Rust, each in a folder of its own.

    cargo build --release && python3 experiments/agent/opencode.py MODEL FOLDER REPEATS [JOBS [LANGUAGES]]

`jq` is TASK.md. `five` is the five programs of small/tasks.py. `fix` is the same five with one mistake planted in each; the agent is not
told what goes wrong. For Wave the folder holds the compiler and GUIDE.md. The agent sees nothing of this repository (box.sb), and the
record of each session says what it ran. Hidden questions decide. macOS only."""
import collections, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "small"))
from run import WAVE, build, failures, planted
from tasks import TASKS

MINUTES = 25
AT_ONCE = 3
BUILDS = {"wave": "./wave build {0}.wave -o {0}", "go": "go build -o {0} {0}.go", "rs": "rustc -O -o {0} {0}.rs"}
NAMES = {"wave": "Wave", "go": "Go", "rs": "Rust"}
RULES = """Work only in this folder. Do not look at files outside it, and do not use the web: this measures what can be done from what is here.
{guide}Use only {name} and its standard library, one file for each program. Test what you write yourself. Keep going until everything works.
When you are done, say in a few lines what works, what does not, and what about the language or its messages cost you the most time."""
WAVE_GUIDE = "Wave is a new language that you do not know. GUIDE.md is its documentation and ./wave its compiler; `./wave explain CODE` says more about an error.\n"


def described():
    out = []
    for name, task in TASKS.items():
        cases = "\n".join(f"- argument {a!r}: prints {w!r}, exit code {c}" for a, w, c in task["seen"])
        out.append(f"## {name}\n\n{task['ask']}\n\nExamples:\n\n{cases}\n")
    return "\n".join(out)


def prepare(job, lang, box):
    """Fills the folder and gives the message to the agent."""
    name = NAMES[lang]
    if lang == "wave":
        shutil.copy(WAVE, box / "wave")
        shutil.copy(HERE / "GUIDE.md", box)
    if job == "jq":
        text = (HERE / "TASK.md").read_text()
        for old, new in [("in the language Wave. `GUIDE.md` is its documentation, and `./wave` its\ncompiler.", f"in {name}."), (BUILDS["wave"].format("q"), BUILDS[lang].format("q")), ("q.wave", f"q.{lang}")]:
            text = text if lang == "wave" else text.replace(old, new)
        assert lang == "wave" or not re.search(r"\b[Ww]ave\b|GUIDE", text), text
        (box / "TASK.md").write_text(text)
        ask = "Do what TASK.md asks."
    else:
        how = "\n".join(f"- `{BUILDS[lang].format(n)}`" for n in TASKS)
        (box / "TASKS.md").write_text(f"# Five programs in {name}\n\nEach takes one command line argument. They are built with\n\n{how}\n\n{described()}")
        ask = "TASKS.md describes five programs. Write all five."
        if job == "fix":
            ask = f"TASKS.md describes five programs. They are here already, and each has exactly one mistake. Find it and correct it in the file, and change nothing else."
            for n in TASKS:
                (box / f"{n}.{lang}").write_text(planted(n, lang))
    return ask + "\n\n" + RULES.format(name=name, guide=WAVE_GUIDE if lang == "wave" else "")


def scored(job, lang, box, room):
    """Right answers, questions, and what was wrong."""
    def built(name):
        path = box / f"{name}.{lang}"
        return build(lang, path.read_text(), room) if path.exists() else "there is no such file"
    if job == "jq":
        if why := built("q"):
            return 0, 81, [why[:300]]
        rule = f'(version 1)(allow default)(deny network*)(deny file-write*)(allow file-write* (literal "/dev/null"))'
        out = subprocess.run([sys.executable, str(HERE / "score.py"), "sandbox-exec", "-p", rule, str(room / "p")], capture_output=True, text=True).stdout.splitlines()
        right, _, total = out[-1].split()[1:]
        return int(right), int(total), [l.strip() for l in out if l.startswith("  ")]
    wrong = {n: built(n) or failures(TASKS[n]["hidden"], room) for n in TASKS}
    return sum(not w for w in wrong.values()), len(wrong), [f"{n}: {w if isinstance(w, str) else w[0]}"[:300] for n, w in wrong.items() if w]


def session(model, root, job, lang, n):
    place = root / f"{job}-{lang}-{n}"
    box, room = place / "box", place / "room" / "work"
    shutil.rmtree(place, ignore_errors=True)
    for d in (box / ".tmp", room):
        d.mkdir(parents=True)
    ask = prepare(job, lang, box)
    home = str(Path.home())
    env = {**os.environ, "TMPDIR": str(box / ".tmp"), "GOCACHE": str(box / ".tmp/go"), "GOPATH": str(box / ".tmp/gopath"), "GO111MODULE": "off", "GOTELEMETRY": "off"}
    command = ["sandbox-exec", "-D", f"BOX={box}", "-D", f"HOME={home}", "-D", "HIDDEN=/private/tmp", "-f", str(HERE / "box.sb"),
               "opencode", "run", "--standalone", "--auto", "--archived", "--format", "json", "-m", model, ask]
    start, ended = time.time(), "finished"
    with (place / "events.jsonl").open("w") as out, (place / "errors.txt").open("w") as err:
        try:
            code = subprocess.run(command, cwd=box, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=MINUTES * 60).returncode
            ended = "finished" if code == 0 else f"exit code {code}"
        except subprocess.TimeoutExpired:
            ended = f"stopped after {MINUTES} minutes"
    seconds = round(time.time() - start)
    calls, tokens, errors, said = [], collections.Counter(), collections.Counter(), ""
    for line in (place / "events.jsonl").read_text().splitlines():
        part = json.loads(line).get("part", {}) if line.startswith("{") else {}
        if part.get("type") == "tool":
            state = part.get("state", {})
            calls.append((part.get("tool"), json.dumps(state.get("input"))))
            errors.update(re.findall(r"(?m)^\S+?:\d+:\d+: (E\d{4})", str(state.get("output", "")) + str(state.get("error", ""))))
        if part.get("type") == "step-finish":
            t = part.get("tokens", {})
            tokens.update(input=t.get("input", 0), output=t.get("output", 0) + t.get("reasoning", 0), cached=t.get("cache", {}).get("read", 0))
        if part.get("type") == "text":
            said = part["text"]
    right, total, wrong = scored(job, lang, box, room)
    size = sum(len(p.read_text().splitlines()) for p in box.glob(f"*.{lang}"))
    # Anything that reaches for the web or another folder is worth reading by hand.
    outside = [f"{t}: {i[:200]}" for t, i in calls if "web" in t or re.search(r"https?://|curl |/Users/|\bgh |\.\./|git clone", i)]
    r = dict(model=model, job=job, lang=lang, n=n, right=right, total=total, seconds=seconds, ended=ended, lines=size, calls=len(calls), tokens=tokens, errors=errors, outside=outside, wrong=wrong, said=said)
    with (root / "results.jsonl").open("a") as log:
        log.write(json.dumps(r) + "\n")
    print(job, lang, n, f"{right} of {total}", f"{seconds}s", ended, f"{len(calls)} calls", dict(tokens), dict(errors.most_common(5)), f"{len(outside)} to read" if outside else "", flush=True)


def main():
    model, root, repeats = sys.argv[1], Path(sys.argv[2]).resolve(), int(sys.argv[3])
    jobs = sys.argv[4].split(",") if len(sys.argv) > 4 else ["jq", "five", "fix"]
    langs = sys.argv[5].split(",") if len(sys.argv) > 5 else list(NAMES)
    root.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(AT_ONCE) as pool:
        for f in [pool.submit(session, model, root, j, l, n) for n in range(repeats) for j in jobs for l in langs]:
            f.result()


if __name__ == "__main__":
    main()
