#!/usr/bin/env python3
"""tests/http/cores.wave: a server on four cores, whose connections are shared out, break and end.

    python3 tests/http/cores.py [WAY]    after `cargo build`. WAY is `shipped`, `thread` for the thread sanitizer, or `run`
"""
import os, select, shutil, socket, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path += [os.path.dirname(HERE), os.path.join(os.path.dirname(os.path.dirname(HERE)), "tools")]
import alarm, cache, par
from net import LONGEST, crowd, dial, without_report

CORES, SESSIONS, GRACE = 4, 40, 8
# A server hears one signal and ends. Where that disturbs the other threads, the sanitizer sees it in two of three, so there are more.
ENDS = 5
PROGRAM = os.path.join(HERE, "cores.wave")


def started(folder, way):
    if way == "run":
        return [par.WAVE, "run", PROGRAM]
    out = os.path.join(folder, "cores")
    if way == "shipped":
        subprocess.run([par.WAVE, "build", PROGRAM, "-o", out], check=True, timeout=120)
        return [out]
    par.watched(folder, PROGRAM, out, way)
    return [out]


class Client:
    def __init__(self, port):
        self.socket = dial(port)

    def asks(self, path):
        self.socket.sendall(b"GET %s HTTP/1.1\r\nHost: a\r\n\r\n" % path)

    def hears(self):
        """The body of one reply, or nothing if the connection has ended."""
        got = b""
        try:
            while not got.endswith(b"\r\n\r\nhello"):
                more = self.socket.recv(4096)
                if not more:
                    return None
                got += more
        except ConnectionResetError:
            return None
        return b"hello"

    def told(self, path):
        self.asks(path)
        return self.hears()

    def close(self):
        self.socket.close()


def running(pid):
    """How many threads of the server the system has running, or ready to, at this moment."""
    states = []
    for task in os.listdir(f"/proc/{pid}/task"):
        with open(f"/proc/{pid}/task/{task}/stat") as f:
            states.append(f.read().rpartition(")")[2].split()[0])
    return states.count("R")


def at_once(pid, there):
    """The most threads that stay running for some looks in a row while each is asked for work that holds its core."""
    for c in there:
        c.asks(b"/holds")
    seen, most = [0] * 5, 0
    while not select.select([c.socket for c in there], [], [], 0.02)[0]:
        seen = [*seen[1:], running(pid)]
        most = max(most, min(seen))
    assert [c.hears() for c in there] == [b"hello"] * len(there)
    return most


def finds_the_idle_core(pid, port, _errors):
    """One connection for each core, and all of them at work at once. Whoever comes for one that left gets its core."""
    there = []
    for left in [None, 0, 2, 1, 3, 3, 0]:
        if left is not None:
            there.pop(left).close()
            time.sleep(0.1)
        while len(there) < CORES:
            there.append(Client(port))
            assert there[-1].told(b"/") == b"hello"
        most = at_once(pid, there)
        assert most >= CORES, f"after {left} left, only {most} threads ran for {CORES} answers, so two were on one core"
    for c in there:
        c.close()


def ends_alone(port, errors):
    """What breaks one session is told and ends no other, on whatever core."""
    good = [Client(port) for _ in range(8)]
    bad = [(Client(port), path) for path in [b"/breaks", b"/never", b"/grows"] * CORES]
    for c in good:
        assert c.told(b"/") == b"hello"
    for c, path in bad:
        c.asks(path)
    assert [c.hears() for c, _ in bad] == [None] * len(bad)
    for c in good:
        assert c.told(b"/waits") == b"hello"
    said = errors.read()
    traps = [said.count(word) for word in ("is outside a length of", "went on for longer", "out of memory")]
    assert traps == [CORES] * 3, said


def counts_all_together(port, _errors):
    """`sessions` is for all cores. One more is heard when another one leaves."""
    there = [Client(port) for _ in range(SESSIONS)]
    for c in there:
        assert c.told(b"/") == b"hello"
    late = Client(port)
    late.asks(b"/")
    late.socket.settimeout(0.5)
    try:
        raise AssertionError(f"one too many got in: {late.hears()}")
    except TimeoutError:
        pass
    late.socket.settimeout(20)
    there.pop(7).close()
    assert late.hears() == b"hello"
    for c in [late, *there]:
        c.close()


def ends_in_order(port, process):
    """On every core what has begun is finished, and who says nothing has the time of grace, all at the same time."""
    busy, quiet = [Client(port) for _ in range(3 * CORES)], [Client(port) for _ in range(3 * CORES)]
    for c in busy + quiet:
        assert c.told(b"/") == b"hello"
    with crowd(port, SESSIONS - len(busy + quiet), b"hello"):
        time.sleep(1)
        for c in busy:
            c.asks(b"/waits")
        time.sleep(0.1)
        start = time.monotonic()
        process.terminate()
        assert [c.hears() for c in busy] == [b"hello"] * len(busy)
        assert not select.select([c.socket for c in quiet], [], [], 0)[0], "an answer took all of the grace"
    assert [c.hears() for c in quiet] == [None] * len(quiet)
    took = time.monotonic() - start
    # Only too early can be told. What never comes ends at the time limit of a socket.
    assert GRACE - 0.2 < took, f"the silent ones left after {took:.1f} s"
    assert process.wait(60) == 0 and process.stdout.read() == "over\n"


def serves(command, folder, parts):
    """One server goes through the parts and is asked to end. The first part is given its number too."""
    with open(os.path.join(folder, "errors"), "w+") as errors:
        process = subprocess.Popen([*command, str(CORES)], stdout=subprocess.PIPE, stderr=errors, text=True, preexec_fn=alarm.after(LONGEST))
        try:
            port = int(process.stdout.readline().removeprefix("port "))
            hears = open(errors.name)
            for part in parts:
                part(*([process.pid] if part is finds_the_idle_core else []), port, hears)
            ends_in_order(port, process)
            assert not (said := hears.read()), said
        finally:
            process.kill()
            process.wait()
            # First what a sanitizer said, since that is why a part failed.
            without_report(open(errors.name).read())


def main():
    way = (sys.argv[1:] + ["shipped"])[0]
    folder = tempfile.mkdtemp(prefix="wave_cores_", dir=os.environ.get("TMPDIR"))
    try:
        command = started(folder, way)
        # All items of `wave run` are on one thread.
        several = way != "run" and os.cpu_count() >= CORES and sys.platform == "linux"
        serves(command, folder, [*([finds_the_idle_core] if several else []), ends_alone, counts_all_together])
        for _ in range(ENDS if way == "thread" else 0):
            serves(command, folder, [])
        print(f"{way}: a server on {CORES} cores shares out, breaks and ends as it should")
    finally:
        shutil.rmtree(folder)


if __name__ == "__main__":
    main()
