#!/usr/bin/env python3
"""Compares a program written for TASK.md with the real `jq`, on questions its author has not seen.

    python3 experiments/agent/score.py COMMAND...
"""
import collections, subprocess, sys, tempfile
from pathlib import Path

DATA = {
    "shop": '{"shop": {"name": "Caf\\u00e9 \\"One\\"", "open": true}, "items": [{"id": 1, "name": "tea", "price": 2.5, "tags": ["hot", "drink"]}, {"id": 2, "name": "cake", "price": 4, "tags": []}, {"id": 3, "name": "ice", "price": 3, "tags": ["cold"], "sold": null}], "zeta": 0, "alpha": -7}',
    "list": '[3, -1, 0, 12, "x", null, true, false, [1, [2]], {"k": "v"}]',
    "text": '"a\\tb\\n\\\\ \\/ \\u65e5\\u672c \\ud83d\\ude00 {x}"',
    "empty": ' { "a" : [ ] , "o" : { } , "s" : "" } ',
    "null": "null",
    "deep": "[" * 60 + "1" + "]" * 60,
}
CASES = {
    "paths": [("shop", q) for q in [".", ".shop.name", ".items[0].name", ".items[-1].tags[0]", ".items[9]", ".nothing", ".nothing.more", ".items[1].tags", ".shop.open"]]
        + [("list", ".[3]"), ("list", ".[8][1][0]"), ("null", ".a.b"), ("null", "."), ("text", "."), ("empty", "."), ("deep", ".")],
    "streams": [("shop", q) for q in [".items[].name", ".items[] | .tags[]", ".zeta, .alpha", ".shop[]", ".items[].tags[]", ".items | .[0], .[1] | .id"]] + [("list", ".[]"), ("empty", ".a[]")],
    "operators": [("shop", q) for q in [".zeta + 1", ".alpha - 3 + 1", ".items[0].price + 0.25", ".items[0].name + \"!\"", ".items[0].tags + .items[2].tags", ".zeta == 0", ".zeta != 0.0", ".alpha < .zeta", ".items[1].price >= 4",
        ".items[0].name < \"team\"", ".shop.open and .nothing", ".nothing or .zeta", ".shop.open | not", ".items[0].tags == [\"hot\", \"drink\"]", "1 + 2 == 3 and 2 < 3", "10 - 2 - 3"]],
    "functions": [("shop", q) for q in ["length", "keys", ".items | length", ".shop.name | length", ".items | map(.price)", ".items | map(select(.price > 2.7) | .name)", ".items[] | select(.tags | length > 0) | .id", ".nothing | length", ".items | map(.tags[])", ".shop | keys"]] + [("text", "length"), ("empty", "[.[] | length]"), ("list", "map(. == null)")],
    "building": [("shop", q) for q in ["[.items[].id]", "{a: .zeta, b: [.alpha]}", "{zeta, alpha}", "[.items[] | {name, n: (.tags | length)}]", "{x: {y: (1 + 1)}}", "[]", "[.zeta, .alpha, \"s\", null, true]", "(.zeta, .alpha) | . + 1", "[(1, 2) + 10]", "\"caf\\u00e9\"", "{items: .items[0].id} | .items"]],
    "refusals": [("shop", q) for q in [".zeta.a", ".shop[0]", ".items.name", ".zeta[]", ".items[", "map(", ".a |", "1 +", "nosuch", "{a: }", ".shop - 1", "keys)"]] + [("list", "keys + 1"), ("BROKEN {\"a\": 1,}", "."), ("BROKEN [1 2]", "."), ("BROKEN \"abc", "."), ("BROKEN [1] x", ".")],
}


def ask(command, query, path):
    try:
        p = subprocess.run([*command, query, path], capture_output=True, timeout=20)
    except subprocess.TimeoutExpired:
        return "too slow", b""
    # A trap ends with 101, and a signal with a negative code.
    return ("answer" if p.returncode == 0 else "crash" if p.returncode in (101, 134, 139) or p.returncode < 0 else "refusal"), p.stdout


def main():
    right, total = collections.Counter(), collections.Counter()
    with tempfile.TemporaryDirectory() as d:
        for group, cases in CASES.items():
            for name, query in cases:
                path = Path(d) / "in.json"
                path.write_text(name[7:] if name.startswith("BROKEN ") else DATA[name])
                want, got = ask(["jq", "-c"], query, path), ask(sys.argv[1:], query, path)
                # What was printed before a refusal may differ.
                same = want[0] == got[0] and (want[0] != "answer" or want[1] == got[1])
                total[group] += 1
                right[group] += same
                if not same:
                    print(f"  {group}: {query!r} on {name[:30]}: wanted {want[0]} {want[1][:70]!r}, got {got[0]} {got[1][:70]!r}")
    for group in CASES:
        print(f"{group:10} {right[group]:3} of {total[group]}")
    print(f"{'all':10} {sum(right.values()):3} of {sum(total.values())}")


if __name__ == "__main__":
    main()
