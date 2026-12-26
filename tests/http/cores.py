#!/usr/bin/env python3
"""tests/http/cores.wave: a server on four cores, whose connections are shared out, break and end.

    python3 tests/http/cores.py [WAY]    after `cargo build`. WAY is `shipped`, `thread` for the thread sanitizer, or `run`
"""
import os, shutil, socket, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path += [os.path.dirname(HERE), os.path.join(os.path.dirname(os.path.dirname(HERE)), "tools")]
import cache, par
from net import dial

CORES, SESSIONS, GRACE, WORK = 4, 40, 2, 0.4
PROGRAM = os.path.join(HERE, "cores.wave")


def started(folder, way):
    if way == "run":
        return [par.WAVE, "run", PROGRAM]
    out = os.path.join(folder, "cores")
    if way == "shipped":
        subprocess.run([par.WAVE, "build", PROGRAM, "-o", out], check=True, timeout=120)
        return [out]
    subprocess.run([par.WAVE, "build", PROGRAM, "-o", out + ".c"], check=True, timeout=120)
    subprocess.run(["clang", *par.FLAGS, *par.CHECKS[way], out + ".c", *par.driver(folder, way), "-lm", "-o", out], check=True, timeout=300)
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


def finds_the_idle_core(port, _errors):
    """One connection for each core, and all of them at work at once. Whoever comes for one that left gets its core."""
    with ThreadPoolExecutor(CORES) as pool:
        there = []
        for left in [None, 0, 2, 1, 3, 3, 0]:
            if left is not None:
                there.pop(left).close()
                time.sleep(0.1)
            while len(there) < CORES:
                there.append(Client(port))
                assert there[-1].told(b"/") == b"hello"
            start = time.monotonic()
            assert list(pool.map(lambda c: c.told(b"/works"), there)) == [b"hello"] * CORES
            took = time.monotonic() - start
            assert took < 1.8 * WORK, f"after {left} left, {CORES} answers of {WORK} s each took {took:.2f} s, so two were on one core"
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
    for c in busy:
        c.asks(b"/waits")
    time.sleep(0.1)
    start = time.monotonic()
    process.terminate()
    assert [c.hears() for c in busy] == [b"hello"] * len(busy)
    assert time.monotonic() - start < GRACE, "an answer took all of the grace"
    assert [c.hears() for c in quiet] == [None] * len(quiet)
    took = time.monotonic() - start
    assert GRACE - 0.2 < took < GRACE + 2, f"the silent ones left after {took:.1f} s"
    assert process.wait(20) == 0 and process.stdout.read() == "over\n"


def main():
    way = (sys.argv[1:] + ["shipped"])[0]
    folder = tempfile.mkdtemp(prefix="wave_cores_", dir=os.environ.get("TMPDIR"))
    try:
        command = started(folder, way)
        with open(os.path.join(folder, "errors"), "w+") as errors:
            process = subprocess.Popen([*command, str(CORES)], stdout=subprocess.PIPE, stderr=errors, text=True)
            try:
                port = int(process.stdout.readline().removeprefix("port "))
                hears = open(errors.name)
                for part in (finds_the_idle_core, ends_alone, counts_all_together):
                    # All items of `wave run` are on one thread.
                    if part is not finds_the_idle_core or way != "run" and os.cpu_count() >= CORES:
                        part(port, hears)
                ends_in_order(port, process)
                assert not (said := hears.read()), said
            finally:
                process.kill()
                process.wait()
        print(f"{way}: a server on {CORES} cores shares out, breaks and ends as it should")
    finally:
        shutil.rmtree(folder)


if __name__ == "__main__":
    main()
