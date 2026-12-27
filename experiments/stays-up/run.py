#!/usr/bin/env python3
"""Starts the servers and the client, writes the record, and ends all of it at SIGTERM or SIGINT. See README.md."""
import argparse, collections, ctypes, json, os, random, shutil, signal, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

# Name: what is built, what it is started with behind the program, whether it speaks TLS, and the file of its planted trap, if it
# has one. {0} is the folder of the run.
SERVERS = {
    "chat": ("examples/room.wave", [], False, None),
    "http": ("experiments/stays-up/site/main.wave", ["{0}/site"], False, "main.wave"),
    "https": ("experiments/stays-up/site/main.wave", ["{0}/site", "{0}/cert.pem", "{0}/key.pem"], True, "main.wave"),
    "echo": ("tests/websockets/main.wave", ["secure", "{0}/cert.pem", "{0}/key.pem", "5000", "60000"], True, "main.wave"),
}
SIZES = [0, 100, 4096, 65536, 1 << 20]
COLUMNS = ["time", "up_s", "slept_s", "rss_kb", "peak_kb", "fds", "threads", "sockets", "sessions", "client_open", "requests",
           "wrong", "stale", "restarts", "cpu_s"]
# What may not be higher than after the first hour: the column, and by how much at the least.
#  rss_kb  16 MB: in 15 minutes the servers held 6 to 19 MB, and one went up and down by 8 MB, as the allocator keeps what a
#          large file took. A leak of 1 KB for each request of one server passes this within half an hour.
#  fds     12: the client has a few connections more or less at a time, and a connection that is broken off lingers for up to
#          the time for a head. A descriptor that is kept for each of some requests passes this within minutes.
#  threads  4: helpers for files start when they are first needed, and are few.
MARGINS = {"rss_kb": 16 * 1024, "fds": 12, "threads": 4}
TOTAL_RSS_KB, TOTAL_CORES, FOLDER_BYTES = 1 << 20, 2.0, 80 << 20
STATES = {"01": "ESTABLISHED", "02": "SYN_SENT", "03": "SYN_RECV", "04": "FIN_WAIT1", "05": "FIN_WAIT2", "06": "TIME_WAIT",
          "07": "CLOSE", "08": "CLOSE_WAIT", "09": "LAST_ACK", "0A": "LISTEN", "0B": "CLOSING"}
KEPT = 32 << 10


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def dies_with_us():
    ctypes.CDLL(None).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG


def start(command, **more):
    # A session of its own, so that Ctrl-C reaches only us and we end them in order.
    return subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
                            preexec_fn=dies_with_us, **more)


class Ring:
    """The first and the last of what a program writes, however much that is."""

    def __init__(self, path):
        self.path, self.head, self.tail, self.bytes, self.changed = path, b"", b"", 0, False

    def add(self, data):
        room = KEPT - len(self.head)
        self.head += data[:room]
        self.tail = (self.tail + data[room:])[-KEPT:]
        self.bytes += len(data)
        self.changed = True

    def save(self):
        if not self.changed:
            return
        self.changed = False
        left_out = self.bytes - len(self.head) - len(self.tail)
        with open(self.path, "wb") as f:
            f.write(self.head + (f"\n... {left_out} bytes left out ...\n".encode() if left_out > 0 else b"") + self.tail)


class Odd:
    """Says at once when something is wrong. Each kind of a server once an hour, and never more than 1 MB in all."""

    def __init__(self, path):
        self.file, self.said, self.count, self.lock = open(path, "a"), {}, 0, threading.Lock()

    def __call__(self, server, kind, text=""):
        with self.lock:
            self.count += 1
            if time.monotonic() - self.said.get((server, kind), -3600) < 3600 or self.file.tell() > 1 << 20:
                return
            self.said[server, kind] = time.monotonic()
            self.file.write(f"{now()} {server}: {kind}: {text.strip()[:600]}\n")
            self.file.flush()
            print(f"ODD {server}: {kind}: {text.strip()[:200]}", flush=True)


def follow(stream, ring, line_seen):
    for line in iter(lambda: stream.readline(1 << 16), b""):
        ring.add(line)
        line_seen(line.decode(errors="replace"))


def sample(pid, port):
    """What the system says of a server."""
    with open(f"/proc/{pid}/status") as f:
        status = dict(line.split(":", 1) for line in f)
    with open(f"/proc/{pid}/stat") as f:
        stat = f.read().rsplit(")", 1)[1].split()
    links = []
    for name in os.listdir(f"/proc/{pid}/fd"):
        try:
            links.append(os.readlink(f"/proc/{pid}/fd/{name}"))
        except OSError:
            pass
    held = {link[8:-1] for link in links if link.startswith("socket:[")}
    states, sessions = collections.Counter(), 0
    with open("/proc/net/tcp") as f:
        for line in list(f)[1:]:
            part = line.split()
            if int(part[1].split(":")[1], 16) == port:
                states[STATES[part[3]]] += 1
                sessions += part[3] == "01" and part[9] in held
    return {"rss_kb": int(status["VmRSS"].split()[0]), "peak_kb": int(status["VmHWM"].split()[0]), "threads": int(status["Threads"]),
            "fds": len(links), "sockets": " ".join(f"{k}:{v}" for k, v in sorted(states.items())), "sessions": sessions,
            "cpu_s": round((int(stat[11]) + int(stat[12])) / os.sysconf("SC_CLK_TCK"), 2)}


class Server:
    def __init__(self, name, command, folder, odd):
        self.name, self.odd = name, odd
        self.process = start(command, cwd=ROOT)
        first = self.process.stdout.readline()
        if not first.startswith(b"port "):
            raise SystemExit(f"{name} did not start: {first!r} {self.process.stderr.read(2000)!r}")
        self.port = int(first.split()[1])
        self.ring = Ring(os.path.join(folder, name + ".log"))
        self.said_ended, self.gone = False, False
        self.last = collections.deque()
        self.base = {}
        self.answered, self.answered_at = 0, time.monotonic()
        self.values = dict.fromkeys(COLUMNS[3:], 0)

    def listen(self):
        def line(text):
            self.said_ended = self.said_ended or text == "ended\n"
            # The planted trap is told each time. Anything else is news.
            where = SERVERS[self.name][3]
            planted = where and f"{where}:" in text and ": trap: 1 / 0 divides by zero" in text
            if text != "ended\n" and not planted:
                self.odd(self.name, "it wrote", text)
        self.threads = [threading.Thread(target=follow, args=(stream, self.ring, line), daemon=True)
                        for stream in (self.process.stdout, self.process.stderr)]
        for t in self.threads:
            t.start()

    def look(self, up, settle, window):
        if self.process.poll() is not None:
            if not self.gone:
                self.gone = True
                self.odd(self.name, "the server ended", f"exit {self.process.returncode}, after {up:.0f} s")
            self.values.update(rss_kb=0, fds=0, threads=0, sockets="", sessions=0)
            return
        try:
            self.values.update(sample(self.process.pid, self.port))
        except (OSError, KeyError):
            return  # it ends just now, which the next look says
        self.last.append((up, {k: self.values[k] for k in MARGINS}))
        while self.last[0][0] < up - window:
            self.last.popleft()
        for column, margin in MARGINS.items():
            if settle / 2 <= up <= settle:
                self.base[column] = max(self.base.get(column, 0), self.values[column])
            # The least of the last minute, so that what comes and goes is not taken for what stays.
            elif up > settle and column in self.base and up - self.last[0][0] > window / 2:
                least = min(v[column] for _, v in self.last)
                if least > self.base[column] + margin:
                    self.odd(self.name, f"{column} grew", f"{least} for {window} s, and at most {self.base[column]} up to {settle} s")


def prepare(folder, wave, seed, sources):
    """The programs, the certificate, the site, and the pages as the interpreter makes them."""
    at = lambda *p: os.path.join(folder, *p)
    for d in ("bin", "expected", "site/files"):
        os.makedirs(at(d), exist_ok=True)
    quiet = dict(check=True, cwd=ROOT, preexec_fn=dies_with_us)
    for name, source in sources.items():
        subprocess.run([wave, "build", source, "-o", at("bin", name)], **quiet)
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-keyout", at("key.pem"),
                    "-out", at("cert.pem"), "-days", "365", "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1",
                    "-addext", "basicConstraints=critical,CA:FALSE"], stderr=subprocess.DEVNULL, **quiet)
    shutil.copytree(os.path.join(ROOT, "examples/pages/templates"), at("site", "templates"), dirs_exist_ok=True)
    shutil.copy(os.path.join(ROOT, "examples/pages/values.json"), at("site"))
    rng = random.Random(f"{seed} files")
    for i, size in enumerate(SIZES):
        with open(at("site", "files", f"f{i}"), "wb") as f:
            f.write(rng.randbytes(size))
    for name, page, asked in (("post", "post", None), ("visits", "visits", None), ("search", "search", "MARK"), ("search_empty", "search", "")):
        values = at("site", "values.json")
        if asked is not None:
            values = at("expected", name + ".json")
            with open(values, "w") as f:
                json.dump({"asked": asked, "found": []}, f)
        made = subprocess.run([wave, "run", "examples/pages/pages.wave", at("site", "templates"), page, values], capture_output=True, **quiet)
        with open(at("expected", name), "wb") as f:
            f.write(made.stdout.removesuffix(b"\n"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", help="the folder of the run, a new one below runs/ if not given")
    p.add_argument("--wave", default=os.environ.get("WAVE", os.path.join(ROOT, "target/release/wave")))
    p.add_argument("--seed", type=int, default=random.randrange(1 << 32))
    p.add_argument("--settle", type=float, default=3600, help="seconds after which nothing may grow any more")
    p.add_argument("--window", type=float, default=60, help="seconds for which something has to be higher to count")
    p.add_argument("--silent", type=float, default=900, help="seconds without any answer after which a server is taken to hang")
    p.add_argument("--source", action="append", default=[], metavar="SERVER=FILE", help="builds one server from another file, see plants.py")
    a = p.parse_args()
    folder = os.path.abspath(a.out or os.path.join(HERE, "runs", time.strftime("%Y%m%d-%H%M%S")))
    os.makedirs(folder, exist_ok=True)
    if os.listdir(folder):
        raise SystemExit(f"{folder} is not empty")

    stop = threading.Event()
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, lambda *_: stop.set())

    others = dict(x.split("=", 1) for x in a.source)
    prepare(folder, a.wave, a.seed, {name: others.get(name, source) for name, (source, *_) in SERVERS.items()})
    at = lambda name: os.path.join(folder, name)
    odd = Odd(at("odd.txt"))
    head = f"{now()} seed {a.seed} settle {a.settle:.0f} window {a.window:.0f} other sources {a.source}\n"
    with open(at("run.txt"), "w") as f:
        f.write(head)
    print(f"{folder}\n{head}", end="", flush=True)

    servers = []
    for name, (_, args, _, _) in SERVERS.items():
        servers.append(Server(name, [at("bin/" + name), *(x.format(folder) for x in args)], folder, odd))
    with open(at("servers.json"), "w") as f:
        json.dump({s.name: {"port": s.port, "tls": SERVERS[s.name][2]} for s in servers}, f)
    client = start([sys.executable, os.path.join(HERE, "client.py"), folder, str(a.seed)])

    said = {}
    wrong_file = open(at("wrong.txt"), "a")
    client_ring = Ring(at("client.log"))

    def client_says(line):
        try:
            what = json.loads(line)
        except ValueError:
            client_ring.add(line.encode())
            return
        if "wrong" in what:
            odd(what["wrong"], "a wrong answer", what["text"])
            if wrong_file.tell() < 1 << 20:
                wrong_file.write(f"{now()} {what['wrong']}: {what['text']}\n")
                wrong_file.flush()
        else:
            said.update(what)

    def client_fails(line):
        client_ring.add(line.encode())
        odd("client", "it wrote", line)

    for s in servers:
        s.listen()
    for stream, seen in ((client.stdout, client_says), (client.stderr, lambda line: client_fails(line))):
        threading.Thread(target=lambda stream=stream, seen=seen: [seen(l.decode(errors="replace")) for l in stream], daemon=True).start()

    records = {}
    for s in servers:
        records[s.name] = open(at(f"record-{s.name}.csv"), "w")
        print(",".join(COLUMNS), file=records[s.name], flush=True)
    began = time.monotonic()
    boot_began = time.clock_gettime(time.CLOCK_BOOTTIME)
    cpu = collections.deque()

    def write_rows(up):
        slept = time.clock_gettime(time.CLOCK_BOOTTIME) - boot_began - up
        for s in servers:
            row = dict(s.values, time=now(), up_s=round(up), slept_s=round(max(slept, 0)), restarts=0,
                       client_open=said.get("open", {}).get(s.name, 0), requests=said.get("done", {}).get(s.name, 0),
                       wrong=said.get("wrong_count", {}).get(s.name, 0), stale=said.get("stale", {}).get(s.name, 0))
            print(",".join(str(row[c]) for c in COLUMNS), file=records[s.name], flush=True)

    row_at = 60
    while not stop.wait(2):
        up = time.monotonic() - began
        for s in servers:
            s.look(up, a.settle, a.window)
            s.ring.save()
            answered = said.get("done", {}).get(s.name, 0)
            if answered > s.answered:
                s.answered, s.answered_at = answered, time.monotonic()
            elif time.monotonic() - s.answered_at > a.silent:
                odd(s.name, "no longer answers", f"nothing for {a.silent:.0f} s")
        client_ring.save()
        if client.poll() is not None:
            odd("client", "it ended", f"exit {client.returncode}")
        total = sum(s.values["rss_kb"] for s in servers)
        if total > TOTAL_RSS_KB:
            odd("all", "more than 1 GB", f"{total} KB")
        mine = os.times()
        try:
            with open(f"/proc/{client.pid}/stat") as f:
                stat = f.read().rsplit(")", 1)[1].split()
            theirs = (int(stat[11]) + int(stat[12])) / os.sysconf("SC_CLK_TCK")
        except OSError:
            theirs = 0
        cpu.append((up, sum(s.values["cpu_s"] for s in servers) + theirs + mine.user + mine.system))
        while cpu[0][0] < up - a.window:
            cpu.popleft()
        if up - cpu[0][0] > a.window / 2 and (cpu[-1][1] - cpu[0][1]) / (up - cpu[0][0]) > TOTAL_CORES:
            odd("all", "more than two cores", f"{(cpu[-1][1] - cpu[0][1]) / (up - cpu[0][0]):.1f} over {a.window:.0f} s")
        if up >= row_at:
            write_rows(up)
            row_at = row_at + 60 if row_at < 3600 else row_at + 3600
            size = sum(os.path.getsize(os.path.join(d, n)) for d, _, names in os.walk(folder) for n in names)
            if size > FOLDER_BYTES:
                odd("all", "the folder of the run is large", f"{size} bytes")

    # The end. The client says nothing more about what it sees, and stays, so that the servers have somebody to say goodbye to.
    up = time.monotonic() - began
    for s in servers:
        s.look(up, a.settle, a.window)
    write_rows(up)
    try:
        client.stdin.write(b"end\n")
        client.stdin.flush()
    except OSError:
        pass
    time.sleep(0.5)
    ends = []
    for s in servers:
        if s.process.poll() is not None:
            ends.append(f"{s.name}: had ended before, exit {s.process.returncode}")
            continue
        start_at = time.monotonic()
        s.process.send_signal(signal.SIGTERM)
        try:
            s.process.wait(30)
        except subprocess.TimeoutExpired:
            s.process.kill()
            s.process.wait()
        took = time.monotonic() - start_at
        for t in s.threads:
            t.join(5)
        ends.append(f"{s.name}: exit {s.process.returncode} after {took:.2f} s{', said ended' if s.said_ended else ''}")
        if s.process.returncode != 0:
            odd(s.name, "did not end in order", ends[-1])
    client.stdin.close()
    try:
        client.wait(10)
    except subprocess.TimeoutExpired:
        client.kill()
        client.wait()
    for s in servers:
        s.ring.save()
    client_ring.save()
    with open(at("end.txt"), "w") as f:
        tried = " ".join(f"[{k}: {v}]" for k, v in sorted(said.get("tried", {}).items()))
        load = f"processor: {cpu[-1][1] if cpu else 0:.0f} s in {up:.0f} s for the servers, the client and run.py"
        f.write("\n".join([f"{now()} after {up:.0f} s, {odd.count} odd", *ends, load, f"odd clients: {tried}"]) + "\n")
    print(open(at("end.txt")).read(), end="")
    sys.exit(1 if odd.count else 0)


if __name__ == "__main__":
    main()
