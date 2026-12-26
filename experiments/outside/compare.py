#!/usr/bin/env python3
"""What it costs that work in an isolate asks a function outside.

    cargo build && python3 experiments/outside/compare.py [SECONDS]

First one question and its answer, against a plain call, and an isolate that never asks against one that has nobody to ask.
Then `server.wave` beside this, whose connection stays outside, so that the session asks for the next bytes and hands over the
answer, against the same that takes the connection along, and against `http.serve` in examples/server.wave: requests a
second, time for each, and memory of a connection that waits. All in turns, and the middle of RUNS.
"""
import re, shutil, socket, statistics, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path += [str(ROOT / "experiments" / "away"), str(ROOT / "tools")]
import cache
from trial import Server, once, told

WAVE = ROOT / "target" / "debug" / "wave"
SECONDS = float((sys.argv[1:] or [4])[0])
RUNS, IDLE = 9, 150
# The two rows that are compared, and the size of the answer.
PAIRS = [("number", "call, number", "ask, number", 0), *((f"text of {n} bytes", "call, text", "ask, text", n) for n in (10, 400, 16384)),
         ("begin and end", "isolate, alone", "isolate, silent", 0)]

# What every read and write of a session goes through, instead of the connection.
TURNS = "mut fn(slice[u8]) -> vec[u8] fails net_err needs { suspend, alloc }"
TAKEN = "                    await isolate.run(mb(32), ms(100), session, move c) catch _ { }\n"
OUTSIDE = """                    var sock = move c
                    defer await net.close(move sock)
                    await isolate.run(mb(32), ms(100), session, isolate.outside(fn[mut sock](data: slice[u8]) {
                        // Nothing to send means that it waits for more.
                        if len(data) > 0 { try await net.write(mut sock, data) }
                        %s
                        try await net.read(mut sock, 16384)
                    })) catch _ { }
"""
SESSION = """fn session(c: move net.conn) needs { suspend, par, io.clock, alloc } {
    var sock = move c
    defer await net.close(move sock)
    // Whoever left does not hear why it ended.
    await converse(mut sock) catch _ { }
}
"""
# The answer goes along with the question for the next request.
TOGETHER = """fn session(turn: TURNS) needs { suspend, par, io.clock, alloc } {
    var kept: vec[u8] = []
    await converse(fn[mut kept, mut turn](data: slice[u8]) {
        if len(data) > 0 {
            append(mut kept, data)
            return []
        }
        let got = try await turn(kept)
        clear(mut kept)
        got
    }) catch _ { }
    if len(kept) > 0 { _ = await turn(kept) catch _ { return } }
}
"""


def outside(text, together):
    """The server with its connections outside. It says no goodbye to whoever it refuses, which none of these requests is."""
    before, after = text.index("// Closing a connection with something unread"), text.index("fn page(")
    text = text[:before] + text[after:]
    text = once(text, "        await let_go(mut c)\n", "")
    text = once(text, SESSION, TOGETHER.replace("TURNS", TURNS) if together else f"fn session(turn: {TURNS}) needs {{ suspend, par, io.clock, alloc }} {{\n    await converse(mut turn) catch _ {{ }}\n}}\n")
    text = text.replace("c: mut net.conn", f"c: {TURNS}").replace("await net.read(mut c, 16384)", "await c([])")
    text = re.sub(r"try await net\.write\(mut c, (.*?)\)( \}|$)", r"_ = try await c(\1)\2", text, flags=re.M)
    # Where both go together an answer never comes alone, but in the end.
    return once(text, TAKEN, OUTSIDE % ("" if together else "if len(data) > 0 { return [] }"))


EXAMPLE = "http.serve"
WAYS = {
    EXAMPLE: lambda text: text,
    "taken along": lambda text: text,
    "outside, two questions": lambda text: outside(text, False),
    "outside, one question": lambda text: outside(text, True),
    "no isolate for the session": lambda text: once(text, TAKEN, "                    await session(move c)\n"),
}


def server(room, name, change):
    into = room / re.sub(r"\W+", "_", name)
    into.mkdir()
    source = ROOT / "examples" / "server.wave" if name == EXAMPLE else HERE / "server.wave"
    (into / "server.wave").write_text(change(source.read_text()))
    told([WAVE, "build", into / "server.wave", "-o", into / "server"])
    return into / "server"


def resident(pid):
    return int(told(["ps", "-o", "rss=", "-p", pid])) * 1024


def idle(program):
    """Bytes for each connection that has asked once and waits."""
    with Server(program) as s:
        def more(n):
            made = [socket.create_connection(("127.0.0.1", int(s.port))) for _ in range(n)]
            for c in made:
                c.sendall(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n")
                assert c.recv(4096).startswith(b"HTTP/1.1 200")
            return made
        # The first ones bring what the server needs once. All together stay below the 256 files that a program may have open.
        held = more(100)
        before = resident(s.p.pid)
        held += more(IDLE)
        return (resident(s.p.pid) - before) / IDLE


def middle(rows):
    return statistics.median(rows)


def main():
    room = Path(tempfile.mkdtemp(prefix="wave-outside-"))
    try:
        ask, load = room / "ask", room / "load"
        told([WAVE, "build", HERE / "ask.wave", "-o", ask])
        told(["clang", "-O2", ROOT / "experiments" / "away" / "load.c", "-lpthread", "-o", load])
        made = {name: server(room, name, change) for name, change in WAYS.items()}

        print("| Nanoseconds for one | Plain call, or nobody to ask | Asked, or could be | Between |\n|---|---|---|---|")
        for name, *ways, size in PAIRS:
            times = 200_000 if size > 1000 else 2_000_000
            rows = {way: [] for way in ways}
            for _ in range(RUNS):
                for way in ways:
                    each, total = told([ask, way, times, size]).split()
                    assert int(total) > 0, (way, total)
                    rows[way].append(int(each) / 100)
            a, b = (middle(rows[way]) for way in ways)
            print(f"| {name} | {a:.1f} | {b:.1f} | {b - a:.1f} |", flush=True)

        print("\n| Session | Requests a second, 64 connections | One after the other, middle in us | Slowest hundredth | Bytes of a waiting connection |\n|---|---|---|---|---|")
        rows = {name: [] for name in WAYS}
        for _ in range(RUNS):
            for name in WAYS:
                with Server(made[name]) as s:
                    (count, bad, *_), _ = s.asked(load, SECONDS, 64, 0)
                    (_, wrong, half, slow, *_), _ = s.asked(load, SECONDS / 2, 1, 0)
                assert not bad and not wrong, (name, bad, wrong)
                rows[name].append((count / SECONDS, half * 1000, slow * 1000, idle(made[name])))
        for name in WAYS:
            rate, half, slow, held = map(middle, zip(*rows[name]))
            print(f"| {name} | {rate:,.0f} | {half:.1f} | {slow:.1f} | {held:,.0f} |", flush=True)
    finally: shutil.rmtree(room)


if __name__ == "__main__": main()
