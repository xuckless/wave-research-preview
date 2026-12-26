#!/usr/bin/env python3
"""What the sessions of the jobs that wait ran into, out of their records.

    python3 read.py FOLDER            a row for each job and language, and the errors of the Wave compiler, ranked
    python3 read.py FOLDER said       what the agent says at the end that cost it time
    python3 read.py FOLDER CODE       each error with this code: the session, the message and the line"""
import collections, json, re, sys
from pathlib import Path

ERROR = re.compile(r"(?m)^\S+?:\d+:\d+: (E\d{4}|trap:) (.*?)(?: \(in `[^`]*`\))?$(?:\n    \| (.*))?")
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|\w+|[^\w\s]')


def session(folder):
    """The errors shown, in order, and how many runs of the compiler showed one."""
    errors, rounds = [], 0
    for line in (folder / "events.jsonl").read_text().splitlines():
        part = json.loads(line).get("part", {}) if line.startswith("{") else {}
        if part.get("type") == "tool" and part.get("tool") in ("bash", "shell"):
            found = ERROR.findall(str(part.get("state", {}).get("output", "")))
            errors += found
            rounds += bool(found)
    return errors, rounds


def shape(message):
    return re.sub(r"`[^`]*`", "`_`", message)


def tokens(text):
    return len(TOKEN.findall(re.sub(r"(?m)//.*$", "", text)))


def mean(xs):
    return sum(xs) / max(1, len(xs))


def main():
    root, what = Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else ""
    rows = [json.loads(l) for l in (root / "results.jsonl").read_text().splitlines()]
    groups, shapes = collections.defaultdict(list), collections.defaultdict(list)
    for r in rows:
        name = f"{r['job']}-{r['lang']}-{r['n']}"
        errors, r["rounds"] = session(root / name)
        source = root / name / "box" / f"{r['job']}.{r['lang']}"
        r["tokens"]["program"] = tokens(source.read_text()) if source.exists() else 0
        r["lines"] = len(source.read_text().splitlines()) if source.exists() else 0
        r["shown"] = len(errors)
        groups[r["job"], r["lang"]].append(r)
        if what == "said":
            print(f"## {name}: {r['right']} of {r['total']}\n{r['said']}\n")
        for code, message, line in errors:
            shapes[code, shape(message)].append(name)
            if what == code:
                print(f"{name}: {message}\n    {line.strip()}")
    if what:
        return
    print("| Job | Language | Right | Seconds | Calls | Rounds with errors | Errors shown | Lines | Tokens of the program | Output tokens, thousands |\n|" + "---|" * 10)
    for (job, lang), rs in sorted(groups.items()):
        each = lambda f: ", ".join(str(f(r)) for r in rs)
        print(f"| {job} | {lang} | {each(lambda r: r['right'])} of {rs[0]['total']} | {each(lambda r: r['seconds'])} | {each(lambda r: r['calls'])} | {each(lambda r: r['rounds'])} | {each(lambda r: r['shown'])} | {each(lambda r: r['lines'])} | {each(lambda r: r['tokens']['program'])} | {each(lambda r: round(r['tokens'].get('output', 0) / 1000))} |")
    for lang in sorted({r["lang"] for r in rows}):
        rs = [r for r in rows if r["lang"] == lang]
        print(f"\n{lang}: {len(rs)} sessions, " + ", ".join(f"{k} {mean([f(r) for r in rs]):.1f}" for k, f in {
            "all right": lambda r: r["right"] == r["total"], "seconds": lambda r: r["seconds"], "calls": lambda r: r["calls"], "rounds": lambda r: r["rounds"], "errors": lambda r: r["shown"],
            "lines": lambda r: r["lines"], "tokens": lambda r: r["tokens"]["program"], "output": lambda r: r["tokens"].get("output", 0)}.items()))
    print("\n| Times | Sessions | Code | Message |\n|---|---|---|---|")
    for (code, message), where in sorted(shapes.items(), key=lambda x: (-len(set(x[1])), -len(x[1]))):
        print(f"| {len(where)} | {len(set(where))} | {code} | {message} |")
    print("\nWrong:")
    for r in rows:
        for w in r["wrong"]:
            print(f"- {r['job']}-{r['lang']}-{r['n']}: {w[:300]}")


if __name__ == "__main__":
    main()
