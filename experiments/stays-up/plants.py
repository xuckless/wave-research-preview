#!/usr/bin/env python3
"""Puts a fault into a copy of each server and runs them, to see that the run notices all four: plants.py [FOLDER].

About 5 minutes. It ends by itself, with 0 if each fault was reported.
"""
import os, shutil, signal, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SITE, ECHO = "experiments/stays-up/site/main.wave", "tests/websockets/main.wave"
SECONDS = 300


# A file that stays open: beside the server, a task that opens one every second and never closes it. It is cancelled when
# the server has ended.
KEEPS_FILES = [
    ("import fs\n", "import clock\nimport fs\n"),
    ("fn is_server(", "fn holds() needs { suspend, io.fs.read, io.clock, alloc } {\n"
     '    var f = await fs.open("/proc/self/exe") catch _ { return }\n'
     "    defer await fs.close(move f)\n"
     "    await clock.sleep(sec(100_000))\n"
     "}\n\nfn keeps() needs { suspend, par, io.fs.read, io.clock, alloc } {\n"
     "    await nursery held {\n"
     "        for _ in 0..100_000 {\n"
     "            spawn(held, fn() { await holds() })\n"
     "            await clock.sleep(sec(1))\n"
     "        }\n"
     "    }\n"
     "}\n\nfn is_server("),
    ("    if secure {\n        try await https", "    await nursery beside {\n        spawn(beside, fn() { await keeps() })\n"
     "    if secure {\n        try await https"),
    ('    term.print("ended")\n', '    fail disconnected\n    } catch _ { }\n    term.print("ended")\n'),
]


# The server, the file it is made of, what is changed there, and the words that odd.txt must then have.
PLANTS = [
    # A leak: the room keeps 64 KB for each line that it is told.
    ("chat", "examples/room.wave", [
        ("    var there: vec[websocket.member[string]] = []\n    for await e in events {\n",
         "    var there: vec[websocket.member[string]] = []\n    var kept: vec[string] = []\n    for await e in events {\n"
         '        push(mut kept, repeat("x", 65536))\n'),
    ], "chat: rss_kb grew"),
    # A wrong answer.
    ("http", SITE, [("no such file", "no such filf")], "http: a wrong answer"),
    # A server that ends: after 90 s, by a trap that no isolate holds.
    ("https", SITE, [
        ("import files\n", "import clock\nimport files\n"),
        ("fn serves(", "fn ends_soon(zero: i64) needs { suspend, io.clock, io.term, alloc } {\n"
         "    await clock.sleep(sec(90))\n"
         '    term.print("{1 / zero}")\n'
         "}\n\nfn serves("),
        ('    term.print("port {net.port(l)}")\n', '    term.print("port {net.port(l)}")\n    await nursery beside {\n'
         "        spawn(beside, fn() { await ends_soon(len(args) - 4) })\n"),
        ('    term.print("ended")\n', '    } catch e { fail move e }\n    term.print("ended")\n'),
    ], "https: the server ended"),
    ("echo", ECHO, KEEPS_FILES, "echo: fds grew"),
]


def main():
    folder = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="stays_up_plants_"))
    command = [sys.executable, os.path.join(HERE, "run.py"), "--out", os.path.join(folder, "run"), "--settle", "60", "--window", "30"]
    for name, source, changes, _ in PLANTS:
        copy = os.path.join(folder, name)
        if os.path.basename(source) == "main.wave":
            shutil.copytree(os.path.join(ROOT, os.path.dirname(source)), copy, dirs_exist_ok=True)
            manifest = os.path.join(copy, "wave.toml")
            text = open(manifest).read().replace("../../../packages", ROOT + "/packages").replace("../../packages", ROOT + "/packages")
            open(manifest, "w").write(text)
        else:
            os.makedirs(copy, exist_ok=True)
        text = open(os.path.join(ROOT, source)).read()
        for old, new in changes:
            assert old in text, (name, old)
            text = text.replace(old, new, 1)
        path = os.path.join(copy, os.path.basename(source))
        open(path, "w").write(text)
        command += ["--source", f"{name}={path}"]
    run = subprocess.Popen(command)
    for s in (signal.SIGTERM, signal.SIGINT):
        signal.signal(s, lambda *_: run.terminate())
    try:
        run.wait(SECONDS)
    except subprocess.TimeoutExpired:
        run.terminate()
        run.wait()
    with open(os.path.join(folder, "run", "odd.txt")) as f:
        odd = f.read()
    missed = [words for *_, words in PLANTS if words not in odd]
    print(odd, f"not noticed: {missed}" if missed else "all four noticed", sep="")
    sys.exit(len(missed) > 0)


main()
