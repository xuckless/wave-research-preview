#!/usr/bin/env python3
"""An agent run by the OpenCode command line does jobs in Wave, Go and Rust, each in a folder of its own.

    cargo build --release && python3 experiments/agent/opencode.py MODEL FOLDER REPEATS [JOBS [LANGUAGES]]

`jq` is TASK.md. `five` is the five programs of small/tasks.py. `fix` is the same five with one mistake planted in each; the agent is not
told what goes wrong. `change` is change/CHANGES.md, six changes to a program of 1,100 lines, in Wave, in Rust and in `plain`: Wave
without the commands `context` and `facts`, in the guide and in the compiler. Each name in waiting/questions.py is a job too: one program
that waits, in Wave or Go. For Wave the folder holds the compiler and GUIDE.md. The agent
sees nothing of this repository (box.sb), and the record of each session says what it ran. Hidden questions decide. WAVE names another
compiler than the one in target/release, so that a later build cannot change what a session uses, and GUIDE another guide. macOS only."""
import collections, json, os, re, shutil, signal, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "small"), str(HERE / "change")]
from run import WAVE, build, failures, planted
from tasks import TASKS
import questions
from waiting import questions as waiting

GUIDE = Path(os.environ.get("GUIDE", HERE / "GUIDE.md"))

MINUTES = {"change": 60}
USUAL_MINUTES = 25
AT_ONCE = 2
MOST_MEMORY = 1 << 20  # In KB, for one program of the agent.
BUILDS = {"wave": "./wave build {0}.wave -o {0}", "go": "go build -o {0} {0}.go", "rs": "rustc --edition 2021 -O -o {0} {0}.rs"}
NAMES = {"wave": "Wave", "go": "Go", "rs": "Rust"}
TESTS = {"wave": "./wave check q.wave", "rs": "rustc --edition 2021 --test -o q_test q.rs && ./q_test"}
# Everything in the compiler's main.rs that lets one ask about a definition, and where the guide speaks of it.
ASKING = r'(?m)^(       wave (context|facts) .*|`(context|facts)` .*|.*\["(context|facts)", .*)\n'
ASKING_GUIDE = r"(?s)## Finding your way in a large file.*?(?=## A whole program)"
WAITS = """Do what TASK.md asks. Everything stays on this computer, on 127.0.0.1. Give everything that you start a time limit, and leave no program running."""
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


def plain_compiler(root):
    """Builds the compiler without the commands that answer questions about a definition."""
    src = root / "plain"
    if not (src / "wave").exists():
        for name in ("src", "tests"):
            shutil.copytree(HERE.parents[1] / name, src / name, dirs_exist_ok=True)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copy(HERE.parents[1] / name, src)
        main = src / "src/main.rs"
        text, gone = re.subn(ASKING, "", main.read_text())
        assert gone == 7, gone
        main.write_text(text)
        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=src, check=True)
        shutil.copy(src / "target/release/wave", src / "wave")
    return src / "wave"


def warm(root):
    """Go's library, compiled once, so that no session waits for that."""
    cache = root / "go-cache"
    if not cache.exists():
        (root / "warm.go").write_text('package main\n\nimport (\n\t"net/http"\n\t"os/exec"\n)\n\nfunc main() { http.Get(exec.Command("a").Path) }\n')
        env = {**os.environ, "GOCACHE": str(cache), "GO111MODULE": "off", "GOFLAGS": "-p=2"}
        subprocess.run(["nice", "go", "build", "-o", "/dev/null", str(root / "warm.go")], env=env, check=True)
    return cache


def prepare(job, lang, box, plain):
    """Fills the folder and gives the message to the agent."""
    name = NAMES[lang]
    if lang == "wave":
        shutil.copy(plain_compiler(box.parents[1]) if plain else WAVE, box / "wave")
        guide = GUIDE.read_text()
        (box / "GUIDE.md").write_text(re.sub(ASKING_GUIDE, "", guide) if plain else guide)
    if job == "jq":
        text = (HERE / "TASK.md").read_text()
        for old, new in [("in the language Wave. `GUIDE.md` is its documentation, and `./wave` its\ncompiler.", f"in {name}."), (BUILDS["wave"].format("q"), BUILDS[lang].format("q")), ("q.wave", f"q.{lang}")]:
            text = text if lang == "wave" else text.replace(old, new)
        assert lang == "wave" or not re.search(r"\b[Ww]ave\b|GUIDE", text), text
        (box / "TASK.md").write_text(text)
        ask = "Do what TASK.md asks."
    elif job in waiting.JOBS:
        text = (HERE / f"waiting/{job}.md").read_text()
        (box / "TASK.md").write_text(f"# {job}\n\nWrite `{job}.{lang}`, in {name}. It must build with `{BUILDS[lang].format(job)}`.\n\n{text}")
        ask = WAITS
    elif job == "change":
        shutil.copy(HERE / f"change/base.{lang}", box / f"q.{lang}")
        text = (HERE / "change/CHANGES.md").read_text()
        for old, new in [("{file}", f"q.{lang}"), ("{build}", BUILDS[lang].format("q")), ("{test}", TESTS[lang])]:
            text = text.replace(old, new)
        (box / "CHANGES.md").write_text(text)
        ask = "Do what CHANGES.md asks."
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
    if job in ("jq", "change"):
        if why := built("q"):
            return 0, 81 if job == "jq" else sum(map(len, questions.CASES.values())) + len(questions.EXITS), [why[:300]]
        rule = f'(version 1)(allow default)(deny network*)(deny file-write*)(allow file-write* (literal "/dev/null"))'
        program = ["sandbox-exec", "-p", rule, str(room / "p")]
        if job == "change":
            total, wrong = questions.failures(program)
            return sum(total.values()) - sum(map(len, wrong.values())), sum(total.values()), [f"{g}: {w}" for g in wrong for w in wrong[g]]
        out = subprocess.run([sys.executable, str(HERE / "score.py"), *program], capture_output=True, text=True).stdout.splitlines()
        right, _, total = out[-1].split()[1:]
        return int(right), int(total), [l.strip() for l in out if l.startswith("  ")]
    if job in waiting.JOBS:
        if why := built(job):
            return 0, len(waiting.JOBS[job]), [why[:300]]
        rule = '(version 1)(allow default)(deny network*)(allow network* (local ip "localhost:*") (remote ip "localhost:*"))(deny file-write*)(allow file-write* (literal "/dev/null"))'
        total, wrong = waiting.failures(job, ["sandbox-exec", "-p", rule, str(room / "p")])
        return total - len(wrong), total, [f"{q}: {w}" for q, w in wrong.items()]
    wrong = {n: built(n) or failures(TASKS[n]["hidden"], room) for n in TASKS}
    return sum(not w for w in wrong.values()), len(wrong), [f"{n}: {w if isinstance(w, str) else w[0]}"[:300] for n, w in wrong.items() if w]


def started_in(box):
    """The processes that work in this folder, with the memory that each has in KB."""
    out = subprocess.run(["lsof", "-w", "-a", "-d", "cwd", "-Fpn"], capture_output=True, text=True).stdout
    pids = [p for p, name in re.findall(r"(?m)^p(\d+)\nfcwd\nn(.*)$", out) if Path(name).is_relative_to(box)]
    rows = subprocess.run(["ps", "-o", "pid=,rss=,comm=", "-p", ",".join(pids or ["0"])], capture_output=True, text=True).stdout.splitlines()
    return [(int(pid), int(rss), comm) for pid, rss, comm in (r.split(None, 2) for r in rows)]


def end(pid):
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def watch(box, over):
    while not over.wait(10):
        for pid, rss, comm in started_in(box):
            if rss > MOST_MEMORY and "opencode" not in comm:
                end(pid)


def room_to_run():
    """Waits while the machine is short of memory."""
    while int(re.search(r"free percentage: (\d+)", subprocess.run(["memory_pressure"], capture_output=True, text=True).stdout)[1]) < 20:
        time.sleep(30)


def session(model, root, job, arm, n):
    place = root / f"{job}-{arm}-{n}"
    lang, minutes = "wave" if arm == "plain" else arm, MINUTES.get(job, USUAL_MINUTES)
    box, room = place / "box", place / "room" / "work"
    shutil.rmtree(place, ignore_errors=True)
    for d in (box / ".tmp", room):
        d.mkdir(parents=True)
    ask = prepare(job, lang, box, arm == "plain")
    if lang == "go":
        subprocess.run(["cp", "-cR", str(warm(root)), str(box / ".tmp/go")], check=True)
    home = str(Path.home())
    # Nothing else of the environment is the agent's business.
    env = {k: os.environ[k] for k in ("HOME", "LANG", "TERM") if k in os.environ}
    env |= {"PATH": "/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin" + (f":{home}/.cargo/bin" if lang == "rs" else ""), "TMPDIR": str(box / ".tmp"), "TMPPREFIX": str(box / ".tmp/zsh"), "GOCACHE": str(box / ".tmp/go"), "GOPATH": str(box / ".tmp/gopath"), "GO111MODULE": "off", "GOTELEMETRY": "off", "GOFLAGS": "-p=2"}
    room_to_run()
    command = ["nice", "sandbox-exec", "-D", f"BOX={box}", "-D", f"HOME={home}", "-D", "HIDDEN=/private/tmp", "-f", str(HERE / "box.sb"),
               "opencode", "run", "--standalone", "--auto", "--archived", "--format", "json", "-m", model, ask]
    start, ended, over = time.time(), "finished", threading.Event()
    threading.Thread(target=watch, args=(box, over), daemon=True).start()
    with (place / "events.jsonl").open("w") as out, (place / "errors.txt").open("w") as err:
        try:
            code = subprocess.run(command, cwd=box, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err, timeout=minutes * 60).returncode
            ended = "finished" if code == 0 else f"exit code {code}"
        except subprocess.TimeoutExpired:
            ended = f"stopped after {minutes} minutes"
    seconds = round(time.time() - start)
    over.set()
    for pid, _, _ in started_in(box):
        end(pid)
    calls, tokens, errors, asked, said = [], collections.Counter(), collections.Counter(), collections.Counter(), ""
    for line in (place / "events.jsonl").read_text().splitlines():
        part = json.loads(line).get("part", {}) if line.startswith("{") else {}
        if part.get("type") == "tool":
            state = part.get("state", {})
            calls.append((part.get("tool"), json.dumps(state.get("input"))))
            asked.update(re.findall(r"wave (context|facts|explain|check|run|build)\b", calls[-1][1]) if part.get("tool") in ("bash", "shell") else [])
            errors.update(re.findall(r"(?m)^(?:\S+?:\d+:\d+: |error\[)(E\d{4})", str(state.get("output", "")) + str(state.get("error", ""))))
        if part.get("type") == "step-finish":
            t = part.get("tokens", {})
            tokens.update(input=t.get("input", 0), output=t.get("output", 0) + t.get("reasoning", 0), cached=t.get("cache", {}).get("read", 0))
        if part.get("type") == "text":
            said = part["text"]
    right, total, wrong = scored(job, lang, box, room)
    size = sum(len(p.read_text().splitlines()) for p in box.glob(f"*.{lang}"))
    # Anything that reaches for the web or another folder is worth reading by hand.
    outside = [f"{t}: {i[:200]}" for t, i in calls if "web" in t or re.search(r"https?://|curl |/Users/|\bgh |\.\./|git clone", i)]
    r = dict(model=model, job=job, lang=arm, n=n, right=right, total=total, seconds=seconds, ended=ended, lines=size, calls=len(calls), tokens=tokens, errors=errors, asked=asked, outside=outside, wrong=wrong, said=said)
    with (root / "results.jsonl").open("a") as log:
        log.write(json.dumps(r) + "\n")
    print(job, arm, n, f"{right} of {total}", f"{seconds}s", ended, f"{len(calls)} calls", dict(tokens), dict(errors.most_common(5)), dict(asked), f"{len(outside)} to read" if outside else "", flush=True)


def main():
    model, root, repeats = sys.argv[1], Path(sys.argv[2]).resolve(), int(sys.argv[3])
    jobs = sys.argv[4].split(",") if len(sys.argv) > 4 else ["jq", "five", "fix"]
    langs = sys.argv[5].split(",") if len(sys.argv) > 5 else list(NAMES)
    root.mkdir(parents=True, exist_ok=True)
    if "go" in langs:
        warm(root)
    if "plain" in langs:
        plain_compiler(root)
    with ThreadPoolExecutor(AT_ONCE) as pool:
        for f in [pool.submit(session, model, root, j, l, n) for n in range(repeats) for j in jobs for l in langs]:
            f.result()


if __name__ == "__main__":
    main()
