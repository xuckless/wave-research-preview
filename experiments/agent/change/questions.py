#!/usr/bin/env python3
"""Hidden questions about a program that was changed as CHANGES.md asks. The real `jq` answers them.

    python3 experiments/agent/change/questions.py PROGRAM...      one program and its first arguments
    python3 experiments/agent/change/questions.py --check         reference.wave gets everything right, and the unchanged programs only what
                                                                  worked before
"""
import collections, json, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "small")]
import score

SHOP = '{"items":[{"n":"tea","price":0.05,"tags":["hot"]},{"n":"cake","price":4,"tags":[]},{"n":"ice","price":0.5,"tags":["cold","sweet"]}],"till":{"open":true,"sum":10},"none":null}'
LIST = '[1,"a",{"a":5},null,[1,2]]'
N = 80000
LARGE = json.dumps({"prices": {f"item number {i}": i for i in range(N)}, "names": [f"item number {i * 7919 % N}" for i in range(N)]})
# How the answer is judged. SAME: as `jq` answers, and a refusal is a refusal. REST: prints what `jq` prints, and ends with 5. QUERY: ends with 3
# and prints nothing. TEXT: gives one text that is well formed JSON. SPACED: as `jq` without -c.
SAME, REST, QUERY, TEXT, SPACED = "same", "rest", "query", "text", "spaced"
CASES = {
    "before": [(SAME, score.DATA.get(name, name.removeprefix("BROKEN ")), q) for cases in score.CASES.values() for name, q in cases] + [(SAME, d, q) for d, q in [
        ('[1.000,1E2,123456789012345678901234567890,"\\u00e9\\n"]', ".[0], .[3]"),
        ('{"try":1,"catch":2,"error":3,"as":4,"reduce":5,"del":6}', ".try, .catch, .error, .as, .reduce, .del"),
        ('{"a":1}', "{try: .a, as: 2, reduce: 3, error: 4}"),
        ('{"b":1,"a":2,"b":3}', "."), ('{"b":1,"a":2,"b":3}', "keys, length, .[]"),
        ('{"a b":{"c":1},"\\u0061":7}', '."a b".c, .a, ."\\u0061"'),
        ('[{"a":1,"b":[2]},{"b":[2.0],"a":1.0}]', ".[0] == .[1], .[0] < .[1]"),
        ('[{"a":1,"b":2},{"a":1,"c":0},{"b":9}]', ".[0] < .[1], .[1] < .[2], .[0] < .[2]"),
        ('{"b":1,"a":2}', ". + {c: 3, b: 4}"), ('{"b":1,"a":2}', "{a: 1} + ."), ("[1,2,3,2]", ". - [2]"),
        ('{"a":8,"b":2}', ".a/.b, .a*.b, .a-.b, .a+.b, .a==.b, .a<=.b, .a>=.b, .a!=.b"), ('{"a":[1,2]}', ".a|.[0]|.+1"),
        ("0", "{a: (1,2), (\"b\",\"c\"): 3}"), ("1 2 3", ". + 1"), ("[[1,2],[3,4]]", ".[0,1][0,1]"), ('{"a":[],"o":{}}', ".[]"),
    ]] + [(SPACED, SHOP, "."), (SPACED, SHOP, ".items[0], .till"), (SPACED, '{"a":{},"b":[],"c":[{}]}', ".")],
    "prices": [(SAME, SHOP, ".items | map(select(.price < 0.1)) | map(.n)")] + [(SAME, "0", q) for q in [
        "0.05 < 0.1, 0.05 == 0.5, 0.05 < 0.5", "0.007 < 0.07, 0.07 < 0.7, 0.7 < 7", "0.05 == 5e-2, 0.050 == 0.05, 5e-3 < 0.01", "-0.05 > -0.1, -0.05 < 0.01",
        "[0.5, 0.05, 5] - [0.05]", "0.001 >= 0.01, 100 > 0.01, 0.10 == 0.1", "{a: 0.05} == {a: 0.5}, [0.01] < [0.1]"]],
    "large": [(SAME, LARGE, "[.prices[.names[]]] | length"), (SAME, LARGE, "[.prices[.names[]]] | .[1], .[79999]"), (SAME, LARGE, ".prices | keys | .[0], .[-1], length"), (SAME, LARGE, ".prices | [.[]] | .[0], .[4321]")],
    "rest": [(REST, d, q) for d, q in [('{"a":1} 2 {"a":3}', ".a"), ('{"a":1} 2', ".a"), ('[1,"x",2] [3] ["y"] [4]', ".[] | . - 1"), ('[1] {"a":2} [3', ".[0]"), ("1 0 2", "4 / ."), ('"a" "b"', ". - 1"), ("1 2 [", ". + 1"), ('{"a":1} 2 3 {"a":4}', "(.a, 7) | . + 1")]],
    "failures": [(SAME, d, q) for d, q in [
        ("0", 'try error("x") catch .'), ("0", "try error({a: [1, 2]}) catch .a[1]"), ("0", "try error(null) catch ."), ('{"a":7}', "try error catch .a"), ("0", 'error("x")'), ("0", "error({a: 1})"),
        ("0", '[try (1, 2, error("x"), 3) catch .]'), ("0", '[try (1, 2, error("x"), 3)]'), (LIST, '[.[] | try .a catch "no"]'), (LIST, "[.[] | .a?]"), (LIST, "[.[] | .[]?]"), (LIST, "[.[]?]"), ("5", "[.[]?], [.a?]"),
        ('{"a":{"b":{"c":3}}}', ".a.b?.c, [.a.b.c.d?], [.a.b.c?.d?]"), ('{"a":1}', '(try .a catch 0) | error("late")'), ('{"a":1}', "[(.a?, 2) | .b]"), ('{"a":1}', "[(try .a catch 9) | . + 1]"),
        ('{"a":1}', 'try ((try .a catch "inner") | error("late")) catch ["outer", .]'), ("0", 'try (try error("a") catch error("b")) catch .'), ("0", 'try (try error("a") catch (. + "b") | error) catch [.]'),
        ("[1,2,3]", '[.[] | try (select(. > 1) | error(.)) catch (. * 10)]'), ("[1,2,3]", 'try (map(select(. > 2) | error({n: .}))) catch .n'), ("0", 'try error("\\u00e9\\n\\"q\\"") catch .'), ("0", 'try error("a\\\\b") catch ., (try error("a\\"b") catch length)'),
        ("0", '[try error("x") catch ., 1]'), ("0", 'try error("x") catch . | . + "y"'), ("0", '{a: (try error("x") catch .), b: 1}'), ("[1,2]", '(.[] | error("x"))?'), ("[[1],2,[3]]", "[.[] | .[0]?]")]]
        + [(TEXT, d, q) for d, q in [("[1]", "try .a catch ."), ('{"a":"x"}', "try .a.b catch ."), ("1", 'try (. + "q\\"q") catch .'), ("true", "try length catch .")]] + [(REST, "1 2 3", '[try . catch 0] | error("x")'), (REST, "1 2 3", 'select(. > 1) | (., error("x"))')],
    "variables": [(SAME, d, q) for d, q in [
        ('{"a":1,"b":2}', ".a as $x | .b + $x"), ("[1,2,3]", "[.[] as $x | $x * $x]"), ("[1,2]", "[.[] as $x | .[] as $y | [$x, $y]]"), ("0", "1 as $x | (2 as $x | $x), $x"), ("0", "[1 as $x | $x, 5]"), ("0", "(1 as $x | $x), 5"),
        ("[1,2,3,4]", "reduce .[] as $x (0; . + $x)"), ("[]", "reduce .[] as $x (7; . + $x)"), ("[1,2,3]", "reduce .[] as $x ([]; [$x] + .)"), ('["a","b"]', "reduce .[] as $k ({}; . + {($k): ($k | length)})"),
        ("[[1,2],[3]]", "reduce .[] as $r (0; . + (reduce $r[] as $x (0; . + $x)))"), ("3", "10 as $x | reduce (1, 2) as $x (0; . + $x) | . + $x"),
        ('{"a":1}', "2 as $x | {$x, a}"), ('{"a":[1,2]}', ".a as $x | {$x, n: ($x | length)}"), ('{"k":"b","b":4}', ".k as $k | .[$k], {($k): 1}"), ("[5,6,7]", "1 as $i | .[$i], .[$i + 1]"), ('{"a":{"b":9}}', ". as $x | .a | .b + 1, $x.a.b"),
        ("[3,1,2]", ". as $l | map(select(. >= $l[2]))"), ("0", '[1, 2 as $x | $x + 1]'), ("0", '"a" as $x | "b" as $y | $x + $y + $x'), ("[1,2]", ".[0] as $a | .[1] as $b | {$a, $b}"), ("0", "[(1, 2) as $x | (3, 4) | . + $x]"), ("0", "1 as $x_1 | [$x_1, $x_1] | length"),
        ("[1,2]", "map(. as $x | [$x, $x + 1])"), ("0", "[1,2] as $l | $l[], $l[0]")]]
        + [(QUERY, "1", q) for q in ["$x", "1, $x", "(1 as $x | $x) | $x", "[1 as $x | 2] | $x", "try $x catch 1", "reduce $x as $x (0; .)", "reduce . as $x ($x; .)", "{$y}"]],
    "changing": [(SAME, d, q) for d, q in [
        ('{"a":1}', ".a = 2"), ('{"a":1}', ".b = .a + 1"), ('{"a":1}', ".a = (5, 6)"), ("null", ".a.b.c = 1"), ("[0]", ".[2] = 1"), ("null", ".[1].x = 1"), ("[1,2,3]", ".[-1] = 9"), ("[1]", ".[-3] = 1"), ("3", ".a = 1"), ('{"a":[1]}', ".a.b = 1"), ("[1,2]", ".[] = 0"),
        ('{"a":1,"b":2}', "(.a, .b) = 9"), ('{"a":1,"b":2}', "(.a, .b) |= . + 1"), ('{"a":{"c":1},"b":[2]}', ".a.c |= . * 10"), ('{"a":1}', ".a |= (7, 8)"), ('{"a":1}', '.a |= (7, error("x"))'), ('{"a":5,"b":2}', ".a -= .b, .a *= .b, .a /= .b, .a += .b"), ('{"a":5,"b":2}', ".a += (1, 2)"),
        ("[1,2,3]", ".[] += 10"), ("[1,2,3]", "(.[] | select(. > 1)) |= . * 2"), ("[1,2,3]", "(.[] | select(. > 1)) = 0"), (SHOP, "(.items[] | select(.price < 1)).price *= 2"), (SHOP, ".items |= map(.n)"), (SHOP, ".items[].tags |= length"), (SHOP, ".till.sum += 1 | .till"), (SHOP, "(.items[0], .items[2]).n = null | .items | map(.n)"),
        ("[1,2,3]", "del(.[0])"), ("[1,2,3]", "del(.[0, 1])"), ("[1,2,3,4,5]", "del(.[0, 2, -1])"), ("[1,2,3]", "del(.[])"), ("[1,2,3,4]", "del(.[] | select(. > 2))"), ('{"a":1,"b":{"c":2,"d":3}}', "del(.a, .b.c)"), ('{"a":1,"b":{"c":2}}', "del(.b, .b.c)"), ('{"a":1}', "del(.x), del(.x.y)"), ("[1]", "del(.[5], .[7])"), ("5", "del(.a)"), ("[[1,2],[3,4]]", "del(.[][0])"), ("[1,2,3]", "del(.[1], .[1])"),
        ("0", "1 = 2"), ('{"a":1}', "(.a + 1) = 2"), ('{"a":1}', "del(.a + 1)"), ('{"a":1}', ".a = .b = 1"), ('{"a":1}', ".a = 2, .a"), ('{"a":1}', ".a = true and false"), ('{"a":1,"b":3}', ".a = 2 | .b += .a"), ('{"a":1}', "[.a = 2 | .a, 3]"), ('{"a":1}', "(.a | .) = 4"), ("1", ". = 2, (. |= . + 1), (. += 5)"),
        ('{"i":1,"l":[5,6]}', ".l[.i] = 0"), ('{"a":[{"b":1},{"b":2}]}', ".a[1].b = .a[0].b"), ('{"a":[{"b":1},{"b":2}]}', "del(.a[] | select(.b == 1))"), ('{"b":1,"a":2}', ".c = 3 | .b = 4"), ('{"a b":1}', '."a b" += 1'), ("[1,2]", ".[0] == .[1], .[0] != 1")]],
    "together": [(SAME, d, q) for d, q in [
        ('["a","b","a"]', "reduce .[] as $k ({}; .[$k] += 1)"), ('[["x",1],["y",2]]', "reduce .[] as $p ({}; .[$p[0]] = $p[1])"), ('{"a":1}', ".x as $x | .a as $y | .a = $y + 1 | .b = $x"), (LIST, "[.[] | try (.a = 1) catch \"no\"]"), (LIST, "[.[] | (.a |= 1)?]"),
        ("[1,2,3]", "2 as $m | (.[] | select(. >= $m)) |= . * $m"), ("[1,2,3]", "2 as $m | del(.[] | select(. == $m))"), ('{"a":1}', 'try (.a |= error("x")) catch .'), ('{"a":[3,4]}', "reduce (0, 1) as $i (.; .a[$i] += $i)"), ('{"p":{"0.05":1}}', '.p["0.05"] += 0.05 | .p'),
        ("0", 'try error({a: 0.05}) catch (.a < 0.1)'), ('{"b":1,"a":{"z":1,"y":2}}', ". as $o | .a.y = $o.b | .c = $o.a"), ("[1,2]", '. as $l | try error($l) catch (.[0] = 5)'), ('{"a":1,"b":2}', '{a: 1} as $x | . == ($x | .b = 2)')]]
        + [(REST, '{"a":1} 3 {"a":2}', ".a += 1"), (REST, '1 "x" 3', "reduce (1, 2) as $x (.; . + $x)"), (REST, "1 [2] 3", '. as $x | try (. + 1) catch error($x)')],
}
EXITS = [(["-c", "."], 2), (["-c", ".", "/nowhere"], 2), (["-c", ".[", "FILE"], 3), (["-c", "nosuch", "FILE"], 3)]


def run(command, query, path, seconds):
    try:
        p = subprocess.run([*command, query, path], capture_output=True, timeout=seconds)
        return p.returncode, p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired:
        return None, ""


def judged(how, program, query, path):
    """Why the program is wrong, or nothing. A trap or a panic ends with 101, a signal with a code below 0."""
    code, out = run([*program, *([] if how == SPACED else ["-c"])], query, path, 5)
    want, said = run(["jq", *([] if how == SPACED else ["-c"])], query, path, 60)
    if code is None or code == 101 or code < 0:
        return "too slow" if code is None else f"it crashed with {code}"
    if how == TEXT:
        try:
            fine = code == 0 and isinstance(json.loads(out), str)
        except ValueError:
            fine = False
    elif how == QUERY:
        fine = (code, out, want) == (3, "", 3)
    elif how == REST:
        fine = (code, out) == (5, said)
    else:
        fine = (code == 0) == (want == 0) and (want != 0 or out == said)
    return None if fine else f"wanted {said[:80]!r} and {'0' if want == 0 else 'a refusal'} ({how}), got {out[:80]!r} and {code}"


def failures(program):
    """For each group, how many questions there are and what was wrong."""
    wrong, total = collections.defaultdict(list), collections.Counter()
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "in.json"
        for group, cases in CASES.items():
            for how, data, query in cases:
                path.write_text(data)
                total[group] += 1
                if why := judged(how, program, query, str(path)):
                    wrong[group].append(f"{query!r} on {data[:60]}: {why}")
        for args, want in EXITS:
            total["before"] += 1
            code = subprocess.run([*program, *(str(path) if a == "FILE" else a for a in args)], capture_output=True).returncode
            if code != want:
                wrong["before"].append(f"arguments {args}: wanted exit code {want}, got {code}")
    return total, wrong


def check():
    from run import build
    with tempfile.TemporaryDirectory() as d:
        room = Path(d).resolve() / "work"
        room.mkdir()
        for name, done in [("reference.wave", True), ("base.wave", False), ("base.rs", False)]:
            assert not (bad := build(name.split(".")[1], (HERE / name).read_text(), room)), bad
            total, wrong = failures([str(room / "p")])
            print(name, {g: f"{total[g] - len(wrong[g])} of {total[g]}" for g in total})
            assert not wrong["before"], wrong["before"]
            assert all((not wrong[g]) == done for g in total if g != "before"), wrong


def main():
    if sys.argv[1:] == ["--check"]:
        return check()
    total, wrong = failures(sys.argv[1:])
    for group in total:
        print(f"{group:10} {total[group] - len(wrong[group]):3} of {total[group]}")
        print(*(f"  {w}\n" for w in wrong[group]), sep="", end="")
    print(f"{'all':10} {sum(total.values()) - sum(map(len, wrong.values())):3} of {sum(total.values())}")


if __name__ == "__main__":
    main()
