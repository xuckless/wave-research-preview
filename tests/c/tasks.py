"""Random programs of tasks, run by tasks.c on src/tasks.h in both lowerings, against a model written from SPEC.md.

  python3 tests/c/tasks.py [COUNT [SEED]]   COUNT random programs and the rows of ALONE, under Clang's checks
  python3 tests/c/tasks.py all [COUNT]      the same, then under the thread sanitizer, then with each of MISTAKES put in
  python3 tests/c/tasks.py cost             what a spawn, a switch and a message take

The model shares no code with the runtime and is as plain as it can be: it finds out by search what the runtime keeps in
heaps, chains and flags. A program is a tree of statements `op id a b { … }`:

  S sleep a ms     W wait for signal a     N notify it          E fail
  T reserve in channel a, run the block, then put an item if b                O offer     R recv     D drain     X drop the sender
  Y nursery, within a ms unless a is -1; the lowest bit of b says that its failure goes on, and the rest how many places it has,
    0 if it grows                                                             F defer the block      L repeat the block a times
  P spawn the block in the a-th nursery from inside; b says which senders are copied (lower bits) and moved (upper bits)
"""
import os, random, re, signal, subprocess, sys, tempfile, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, "..", "..", "src")
sys.path.append(os.path.join(HERE, "..", "..", "tools"))
import alarm

CHANNELS, SIGNALS, MOST_TASKS, MOST_NOTES, MS = 3, 2, 200, 4000, 10**6
FLAGS = ["-std=gnu11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-Wno-unused-parameter", "-Wno-infinite-recursion", "-fno-strict-aliasing", "-pthread"]
CHECKED = ["-O1", "-g", "-DWAVE_CHECKED", "-fno-sanitize-recover=all"]
# One row touches all of a stack, so it is a small one where that row runs.
SMALL = "-DWAVE_STACK=((size_t)32<<20)"
BUILDS = {
    "address,undefined": [*CHECKED, "-fsanitize=address,undefined"],
    "thread": [*CHECKED, "-fsanitize=thread"],
    "plain": ["-O3", SMALL, "-DWAVE_CHECKED"],
    "fast": ["-O3", SMALL],
}

# ---- making programs up


class Maker:
    def __init__(self, r):
        self.r, self.ids = r, 0

    def node(self, op, a=0, b=0, body=()):
        self.ids += 1
        return (op, self.ids, a, b, list(body))

    def program(self):
        r = self.r
        self.loops = 0
        seed = r.randrange(1, 2**63) if r.random() < 0.5 else 0
        body = [self.nursery(5, ())]
        for _ in range(r.randrange(3)):
            body.insert(r.randrange(len(body) + 1), r.choice([lambda: self.nursery(4, ()), self.simple])())
        return seed, [r.choice([1, 1, 2, 3, 8]) for _ in range(CHANNELS)], body

    def nursery(self, size, around, deferred=False):
        """`around` has what a task may be spawned into, the innermost last: "grows" for any task, "mine" for one of a fixed
        size whose block this is, and "theirs" for one that only its block spawns into, and this is a task in it."""
        r = self.r
        places = r.choice([0, 0, 0, 1, 2, 3])
        inside = (*around, "mine" if places else "grows")
        body = self.block(size, inside, deferred)
        for _ in range(r.randrange(1, 4)):
            body.insert(r.randrange(len(body) + 1) if r.random() < 0.4 else 0, self.spawn(inside))
        return self.node("Y", r.choice([-1, -1, -1, 0, 1, 3, 5, 8, 12, 5000]), (0 if deferred else r.randrange(2)) + 2 * places, body)

    def spawn(self, around):
        r = self.r
        may = [a for a in range(len(around)) if around[-1 - a] != "theirs"]
        if not may: return self.simple()
        a = r.choice(may) if r.random() < 0.3 else may[0]
        senders = 0
        for i in range(CHANNELS):
            senders |= r.choice([0, 1, 1, 1 << CHANNELS]) << i
        return self.node("P", a, senders, self.block(4, tuple("grows" if n == "grows" else "theirs" for n in around[:len(around) - a])))

    def simple(self, around=()):
        r, c = self.r, self.r.randrange(CHANNELS)
        op = r.choices("SWNRTODX", [6, 1.5, 3, 5, 6, 3, 1.5, 0.7])[0]
        if op == "S": return self.node("S", r.choice([0, 1, 1, 2, 3, 4, 5, 5, 8]))
        if op in "WN": return self.node(op, r.randrange(SIGNALS))
        if op == "T": return self.node("T", c, r.random() < 0.8, [self.node("S", r.choice([1, 2, 5])), *self.block(1, around)] if r.random() < 0.4 else ())
        return self.node(op, c)

    def block(self, size, around, deferred=False):
        """`around` is as in `nursery`, and empty inside a deferred statement."""
        r, out = self.r, []
        for _ in range(r.randrange(size + 1)):
            kind = r.random()
            small = max(1, size - 2)
            if kind < 0.62 or size < 2: out.append(self.simple(around) if not deferred else self.quiet())
            elif kind < 0.70 and around and not deferred: out.append(self.spawn(around))
            elif kind < 0.78 and len(around) < 4: out.append(self.nursery(small, around, deferred))
            elif kind < 0.88 and sum(s[0] == "F" for s in out) < 5: out.append(self.node("F", body=self.block(2, (), True)))
            elif kind < 0.93 and self.loops < 2:
                self.loops += 1
                if r.random() < 0.5:
                    g = r.randrange(SIGNALS)
                    out.append(self.node("L", r.choice([20, 31, 32, 33, 64, 70]), body=r.choice([
                        [self.node("N", g), self.node("W", g)], [self.node("S")], [self.node("O", 0), self.node("R", 0)], [self.node("S" if deferred else "T")]])))
                else: out.append(self.node("L", r.randrange(1, 4), body=self.block(small, around, deferred)))
            elif kind < 0.97 and not deferred: out.append(self.node("E"))
        return out

    def quiet(self):
        """A statement of a cleanup, which may take long but does not fail."""
        r = self.r
        if r.random() < 0.6: return self.node("S", r.choice([1, 2, 5, 5, 2500, 4999, 5000, 5001]) if r.random() < 0.6 else 1)
        return self.node(r.choice("NNWROD"), r.randrange(SIGNALS))


def written(program):
    seed, caps, body = program
    def go(b): return " ".join(f"{op} {i} {a} {int(m)} {{ {go(inner)} }}" for op, i, a, m, inner in b)
    return f"{seed} {' '.join(map(str, caps))} {{ {go(body)} }}"


# ---- the model


class Trap(Exception):
    pass


class Cut(Exception):
    pass


class Fails(Exception):
    pass


NAMES = {"P": "`spawn` for a place in a nursery", "S": "`clock.sleep`", "W": "`wait`", "R": "`recv`", "T": "`reserve`", "D": "`drain`", "Y": "a nursery for its tasks"}


class Scope:
    """A nursery, a shield or the program. `free` is how many places it has left, if it has so many, `ended` is why a nursery was cancelled itself, and `limit` how it stands with the time for its cleanup."""
    def __init__(self, up, owner, at=0, shield=False):
        self.up, self.owner, self.at, self.shield = up, owner, at, shield
        self.tasks, self.ended, self.deadline, self.limit, self.joining, self.free = [], None, None, None, None, None

    def around(self):
        while self:
            yield self
            self = self.up


class Task:
    def __init__(self, scope, number, at, senders):
        self.scope, self.home, self.number, self.at, self.senders = scope, scope, number, at, senders
        # What it waits for: the statement, where that is queued, and what to do about it.
        self.wait, self.result, self.life = None, None, None

    def name(self): return f"task {self.number}" if self.number else "the main task"


class Channel:
    def __init__(self, cap):
        self.cap, self.items, self.slots, self.takers, self.askers = cap, [], 0, [], []
        self.senders, self.open, self.drained, self.receiving, self.gone = [], True, False, 0, False


class Model:
    def __init__(self, program):
        self.seed, caps, self.body = program
        self.now, self.turns, self.ages, self.count, self.notes = 0, 0, 0, 0, 0
        self.queue, self.timers, self.out, self.spawned = [], [], [], 0
        self.channels = [Channel(c) for c in caps]
        self.signals = [[0, []] for _ in range(SIGNALS)]
        self.top = Scope(None, None)

    # ---- the schedule

    def run(self):
        main = self.main = Task(self.top, 0, 0, [[0] for _ in self.channels])
        self.top.owner = main
        for c, s in zip(self.channels, main.senders): c.senders.append(s)
        main.life = self.task(main, self.body)
        self.queue.append(main)
        try:
            while True:
                if self.turns >= 64: self.look()
                while not self.queue:
                    if not self.timers: raise Trap(f"t:{main.wait[1]}:1: trap: deadlock: no task can go on, and nothing is left that could wake one")
                    self.now = min(self.timers)[0]
                    self.look()
                self.turns += 1
                k = 0
                if self.seed and len(self.queue) > 1:
                    self.seed = (self.seed * 6364136223846793005 + 1442695040888963407) % 2**64
                    k = (self.seed >> 33) % len(self.queue)
                task = self.queue.pop(k)
                try: next(task.life)
                except StopIteration:
                    if task is main: break
                    task.home.tasks.remove(task)
                    self.give_back(task.home)
            for c in self.channels:
                if not c.drained: self.out += [f"~{i}" for i in c.items]
            return " ".join(self.out + ["end"])
        except Trap as e:
            return " ".join(self.out + [str(e), *self.listed()])

    def look(self):
        self.turns = 0
        while self.timers and min(self.timers)[0] <= self.now:
            timer = min(self.timers)
            self.timers.remove(timer)
            _, _, kind, what = timer
            if kind == "sleep": self.end_wait(what, "happened")
            elif kind == "within": self.cancel(what, "late")
            elif any(self.cleaning(t, what) for t in self.under(what)): self.overrun(what)
            else: what.limit = "late"

    def timer(self, due, kind, what):
        self.ages += 1
        self.timers.append((due, self.ages, kind, what))

    def end_wait(self, task, result):
        task.result, task.wait = result, None
        self.queue.append(task)

    # ---- scopes

    def chain(self, task):
        """The task's own scopes, the outermost first."""
        return [s for s in reversed(list(task.scope.around())) if s.owner is task]

    def under(self, scope):
        """Every task in a scope, also behind shields: its owner, then the tasks of each nursery."""
        def of(task, scopes):
            yield task
            for s in scopes:
                for t in list(s.tasks): yield from of(t, self.chain(t))
        chain = self.chain(scope.owner)
        yield from of(scope.owner, chain[chain.index(scope):])

    def cancelled(self, task):
        for s in task.scope.around():
            if s.shield: return False
            if s.ended: return True
        return False

    def cleaning(self, task, scope):
        """Whether it stands behind a shield inside this scope."""
        for s in task.scope.around():
            if s is scope: return False
            if s.shield: return True

    def cancel(self, nursery, why):
        nursery.ended = why
        self.timers = [t for t in self.timers if not (t[2] == "within" and t[3] is nursery)]
        for t in list(self.under(nursery)):
            if not t.wait: continue
            if self.cleaning(t, nursery): self.limit(t)
            else:
                op, _, place = t.wait
                # Every spawned task starts, so its `spawn` waits for a place under any cancel.
                if op in "YP": continue
                if op == "S": self.timers = [x for x in self.timers if x[3] is not t]
                else: place.remove(t)
                self.end_wait(t, "gone")

    def limit(self, task):
        """It waits, so for each cancelled scope in which it cleans up the five seconds have begun."""
        for s in task.scope.around():
            if s.ended and self.cleaning(task, s):
                # What was cancelled along with a scope around it has no time of its own.
                along = any(o.ended for o in self.until_shield(s.up))
                if along or s.limit == "timed": continue
                # Once the time ran out, the next look finds this.
                self.timer(self.now if s.limit == "late" else self.now + 5000 * MS + 1, "cleanup", s)
                s.limit = "timed"

    def until_shield(self, scope):
        for s in scope.around():
            if s.shield: return
            yield s

    def overrun(self, nursery):
        raise Trap(f"t:{nursery.at}:1: trap: this nursery was cancelled, and its cleanup took more than five seconds")

    def give_back(self, home):
        """A task of it has ended. Its place passes on to the `spawn` that waits for one."""
        owner = home.owner
        if owner.wait and owner.wait[0] == "P" and owner.wait[2] is home: return self.end_wait(owner, "happened")
        if home.free is not None: home.free += 1
        self.maybe_over(home)

    def maybe_over(self, nursery):
        if nursery.tasks or not nursery.joining: return
        self.timers = [t for t in self.timers if t[3] is not nursery]
        owner = nursery.joining
        gone = not nursery.ended and self.cancelled(owner)
        owner.scope = nursery.up
        self.end_wait(owner, "gone" if gone else "happened")

    def listed(self):
        for t in self.under(self.top):
            text = t.name() + (f", spawned at {t.at}:1" if t.number else "")
            if not t.wait: text += ", can go on"
            else:
                op, at, _ = t.wait
                text += f", waits in {NAMES[op]} at {at}:1"
                if op == "R":
                    held = sorted({s[0] for s in t.receiving_from.senders})
                    text += "; senders are held by " + ", ".join(f"task {n}" if n else "the main task" for n in held)
            yield text

    # ---- operations

    def pause(self, task, op, at, place=None):
        task.wait = (op, at, place)
        if place is not None: place.append(task)
        self.limit(task)
        yield
        if task.result == "gone": raise Cut

    def begins(self, task):
        if self.cancelled(task): raise Cut

    def turn(self, task):
        """Something that did not have to wait."""
        self.turns += 1
        if self.turns >= 64:
            self.look()
            self.queue.append(task)
            yield

    def room(self, c):
        if not c.open:
            if not c.slots and c.takers: self.end_wait(c.takers.pop(0), "happened")
        elif c.askers and len(c.items) + c.slots < c.cap:
            c.slots += 1
            self.end_wait(c.askers.pop(0), "happened")

    def put(self, c, item):
        if c.gone: self.out.append(f"~{item}")
        elif c.open and c.takers:
            taker = c.takers.pop(0)
            taker.item = item
            self.end_wait(taker, "happened")
        else: c.items.append(item)

    def drop_sender(self, task, i):
        c, s = self.channels[i], task.senders[i]
        if s is None: return
        task.senders[i] = None
        c.senders = [o for o in c.senders if o is not s]
        if not c.senders and c.open:
            while c.takers:
                c.takers[0].item = None
                self.end_wait(c.takers.pop(0), "happened")

    # ---- statements

    def note(self, task, i, what=""):
        self.notes += 1
        if self.notes <= MOST_NOTES: self.out.append(f"{task.number}.{i}{what}@{self.now // MS}")

    def task(self, task, body):
        how = "fine"
        try: yield from self.block(task, body, self.top_nurseries(task))
        except Cut: how = "cut"
        except Fails: how = "fails"
        for i in range(CHANNELS): self.drop_sender(task, i)
        self.note(task, 0, how)
        if how == "fails" and task.number and not task.home.ended: self.cancel(task.home, "failed")

    def top_nurseries(self, task): return getattr(task, "nurseries", [])

    def block(self, task, body, nurseries):
        later, left = [], None
        try:
            for s in body:
                if s[0] == "F": later.append(s[4])
                else: yield from self.statement(task, s, nurseries)
        except (Cut, Fails) as e: left = e
        for d in reversed(later):
            shield = task.scope = Scope(task.scope, task, shield=True)
            yield from self.block(task, d, nurseries)
            task.scope = shield.up
        if left: raise left

    def statement(self, task, s, nurseries):
        op, i, a, b, body = s
        c = self.channels[a] if op in "TORDX" else None
        if op == "S":
            self.begins(task)
            if a:
                self.timer(self.now + a * MS, "sleep", task)
                yield from self.pause(task, op, i)
            else: yield from self.turn(task)
            self.note(task, i)
        elif op == "W":
            self.begins(task)
            if self.signals[a][0]:
                self.signals[a][0] = 0
                yield from self.turn(task)
            else: yield from self.pause(task, op, i, self.signals[a][1])
            self.note(task, i)
        elif op == "N":
            if self.signals[a][1]: self.end_wait(self.signals[a][1].pop(0), "happened")
            else: self.signals[a][0] = 1
        elif op == "R":
            if c.drained: return
            self.begins(task)
            c.receiving += 1
            try:
                item = None
                if c.items:
                    item = c.items.pop(0)
                    self.room(c)
                    yield from self.turn(task)
                elif not c.senders: yield from self.turn(task)
                else:
                    task.receiving_from = c
                    yield from self.pause(task, op, i, c.takers)
                    item = task.item
            finally: c.receiving -= 1
            self.note(task, i, "none" if item is None else f"<{item}")
        elif op == "T":
            if task.senders[a] is None: return
            self.begins(task)
            closed = not c.open
            if closed: yield from self.turn(task)
            elif len(c.items) + c.slots < c.cap:
                c.slots += 1
                yield from self.turn(task)
            else:
                task.closed = False
                yield from self.pause(task, op, i, c.askers)
                closed = task.closed
            if closed:
                self.note(task, i, "closed")
                raise Fails
            self.note(task, i, "room")
            try: yield from self.block(task, body, nurseries)
            except (Cut, Fails):
                c.slots -= 1
                self.room(c)
                raise
            if b: self.put(c, i)
            c.slots -= 1
            self.room(c)
        elif op == "O":
            if task.senders[a] is None: return
            may = c.open and len(c.items) + c.slots < c.cap
            if may: self.put(c, i)
            else: self.out.append(f"~{i}")
            self.note(task, i, "+" if may else "-")
        elif op == "X": self.drop_sender(task, a)
        elif op == "D":
            if c.drained or c.receiving: return
            c.drained, c.open = True, False
            shield = task.scope = Scope(task.scope, task, shield=True)
            while c.askers:
                c.askers[0].closed = True
                self.end_wait(c.askers.pop(0), "happened")
            if c.slots: yield from self.pause(task, op, i, c.takers)
            else: yield from self.turn(task)
            for item in c.items: self.note(task, i, f"<{item}")
            c.items, c.gone = [], True
            task.scope = shield.up
            self.note(task, i, "drained")
        elif op == "L":
            for _ in range(a): yield from self.block(task, body, nurseries)
        elif op == "E": raise Fails
        elif op == "P":
            self.count += 1
            if self.count > MOST_TASKS: return
            home = nurseries[-1 - a]
            sized = home.free is not None
            if sized:
                if not home.free:
                    # Not through `pause`, which lists what it waits for in a line: no cancel takes it out of this one.
                    task.wait = (op, i, home)
                    self.limit(task)
                    yield
                else:
                    home.free -= 1
                    yield from self.turn(task)
            self.spawned += 1
            child = Task(home, self.spawned, i, [None] * CHANNELS)
            child.nurseries = nurseries[:len(nurseries) - a]
            for k, chan in enumerate(self.channels):
                if task.senders[k] is None: continue
                if b >> k & 1:
                    child.senders[k] = [child.number]
                    chan.senders.append(child.senders[k])
                elif b >> (k + CHANNELS) & 1:
                    child.senders[k], task.senders[k] = task.senders[k], None
                    child.senders[k][0] = child.number
            child.life = self.task(child, body)
            home.tasks.append(child)
            self.queue.append(child)
            if sized and self.cancelled(task): raise Cut
        elif op == "Y":
            n = task.scope = Scope(task.scope, task, i)
            n.free = (b >> 1) or None
            if a >= 0: self.timer(self.now + a * MS, "within", n)
            try: yield from self.block(task, body, nurseries + [n])
            except Fails:
                if not n.ended: self.cancel(n, "failed")
            except Cut: pass
            if n.tasks:
                n.joining = task
                yield from self.pause(task, op, i)
            else:
                gone = not n.ended and self.cancelled(task)
                self.timers = [t for t in self.timers if t[3] is not n]
                task.scope = n.up
                if gone: raise Cut
                yield from self.turn(task)
            self.note(task, i, n.ended or "over")
            if n.ended and b & 1: raise Fails


# ---- comparing

# Programs that must show up among the random ones, or they test too little.
SEEN = {"deadlock": "trap: deadlock", "cleanup too long": "more than five seconds", "in time": "over@", "timed out": "late@", "failed": "failed@", "cancelled": "cut@",
        "no sender left": "none@", "no receiver left": "closed@", "offer refused": "-@", "item dropped": "~", "drained": "drained@", "a sender's holder": "held by task"}


# These only end what hangs for ever. The programs play on simulated time and a thousand of them take seconds, so a machine
# forty times busier stays far below. A mistake that hangs is noticed when its time is up, which is shorter, since it is
# waited for in full.
HANGS, MISTAKE_HANGS = 900, 180


def run(command, text=None, limit=HANGS):
    """Ends whatever it started when that takes too long."""
    # Without the option each program that traps would sleep a second under the thread sanitizer.
    p = subprocess.Popen(["nice", *command], env={**os.environ, "TSAN_OPTIONS": "atexit_sleep_ms=0"}, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=alarm.after(limit + 30))
    try: out = p.communicate(timeout=limit)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out = p.communicate()[0] + b"\ntook too long\n"
    return p.returncode, out.decode(errors="replace")


def build(room, name, runtime=None):
    out = os.path.join(room, "tasks-" + re.sub(r"\W", "-", name))
    include = SOURCE
    if runtime is not None:
        include = tempfile.mkdtemp(dir=room)
        with open(os.path.join(include, "tasks.h"), "w") as f: f.write(runtime)
    code, said = run(["clang", *FLAGS, *BUILDS[name], *(["-w"] if runtime else []), "-I", include, "-I", SOURCE, os.path.join(HERE, "tasks.c"), "-lm", "-o", out])
    if code: sys.exit(said)
    return out


# A slot that is given back unused goes to the task that waits for room. Then what random programs hardly ever hit: a slot is held for eight seconds while a task drains its channel. No cancel cuts that
# short, and it counts as cleanup, so the nursery that ended after one second has it for five more.
FIXED = [(0, [1, 1, 1], [("Y", 1, -1, 0, [("P", 2, 0, 1, [("T", 3, 0, False, [("S", 4, 2, 0, [])])]), ("P", 5, 0, 1, [("T", 6, 0, True, [])])])]),
         (1, [1, 1, 1], [("Y", 1, -1, 0, [
    ("P", 2, 0, 1, [("T", 3, 0, False, [("S", 4, 8000, 0, [])])]),
    ("S", 5, 10, 0, []),
    ("Y", 6, 1000, 0, [("P", 7, 0, 0, [("F", 8, 0, 0, [("S", 9, 10, 0, [])]), ("W", 10, 0, 0, [])]),
                       ("P", 11, 0, 0, [("F", 12, 0, 0, [("S", 13, 10, 0, [])]), ("D", 14, 0, 0, [])])])])])]


def programs(count, seed):
    made = FIXED + [Maker(random.Random(seed * 1000003 + i)).program() for i in range(count - len(FIXED))]
    return made, [Model(p).run() for p in made]


def compare(room, program, made, expected, limit=HANGS):
    """The first program that ran otherwise than the model says, or None."""
    path = os.path.join(room, "programs")
    with open(path, "w") as f:
        f.write(f"{len(made)}\n" + "\n".join(map(written, made)) + "\n")
    _, said = run([program, "programs", path], limit=limit)
    ran = [" ".join(part.split()) for part in re.split(r"^(?=(?:thread|machine)\b)", said, flags=re.M)][1:]
    for i, want in enumerate(expected):
        for k, how in enumerate(("thread", "machine")):
            got = ran[2 * i + k] if 2 * i + k < len(ran) else "nothing"
            if got != f"{how} {want}": return f"program {i}: {written(made[i])}\n  model:   {want}\n  {got[:3000]}"
    return None if len(ran) == 2 * len(made) else said[-2000:]


# What tasks.c runs besides: its name, what it exits with, and how what it says begins.
ALONE = [("many", 0, ""), ("threads", 101, "t:21:1: trap: too many tasks wait at once"), ("grows", 0, ""), ("clock", 0, ""), ("late", 0, ""), ("overdue", 101, "t:7:1: trap: this nursery was cancelled, and its cleanup took more than five seconds"), ("nested", 0, ""),
         ("room", 101, "t:4:2: trap: a channel has room for at least one item, not for 0"), ("stack", 101, "t: trap: the stack is full")]


def alone(program, checked, limit=HANGS):
    for name, code, says in ALONE:
        if name == "stack" and checked: continue  # The sanitizers have their own answer to that.
        got, said = run([program, "alone", name], limit=limit)
        if got != code or not said.startswith(says): return f"{name}: exit {got}, {said[:2000]}"


# Each must be noticed: what it is, what tasks.h says, what it says with the mistake, and the build that notices if it is not
# the first one.
MISTAKES = [
    ("cleanup is not shielded", "wave_enter(t, s, SHIELD);", "wave_enter(t, s, NURSERY);"),
    ("timers of one moment fire in the wrong order", "a->age < b->age", "a->age > b->age"),
    ("the heap of timers is not kept", "if (last != t) wave_timer_settle(x, t->place, last);", "if (last != t) wave_timer_put(x, t->place, last);"),
    ("a slot that is not used stays taken", "  WAVE_LOCK(c);\n  c->reserved--;\n", ""),
    ("room that comes free wakes nobody", "case TAKES: if (wave_serve(&c->reservers, HAPPENED)) c->reserved++; break;", "case TAKES: break;"),
    ("a notify that nobody waits for is lost", "s->notified = true;", "{}"),
    ("a receiver does not hear that the last sender went", "while (wave_serve(&c->receivers, REFUSED));", ";"),
    ("a task gives its captures back before it ends", "      t->run(t, t->frame);\n", "      nursery *n = t->in; t->next = n->free; n->free = t; WAVE_HIDE(t + 1, n->room);\n      t->run(t, t->frame);\n"),
    ("a new nursery does not know that it is cancelled", ".cancelled = !shield && t->scope->cancelled", ".cancelled = false"),
    ("a cancelled wait stays in its queue", "case LEAVES_QUEUE: wave_dequeue(w); break;", "case LEAVES_QUEUE: break;"),
    ("a cancel stops at the first level", "    if (s && s->kind != SHIELD) return s->first;\n    if (t == top->owner)", "    if (s && s->kind != SHIELD && t == top->owner) return s->first;\n    if (t == top->owner)"),
    ("a later failure counts", "  if (n->end != OPEN) return false;\n", ""),
    ("the deadline outlives the nursery", "static int wave_nursery_over(nursery *n) {\n  wave_timer_unset(n->s.owner->x, &n->timer);\n", "static int wave_nursery_over(nursery *n) {\n"),
    ("a cancelled nursery ends as if it had not been", "return n->end == OPEN && n->s.cancelled ? CALLED_OFF : HAPPENED;", "return HAPPENED;"),
    ("what need not wait is no turn", "if (++x->turns < TURNS) return DONE;", "if (true) return DONE;"),
    ("cleanup has no limit", "  if (w->who->scope->shielded) wave_clean_up(w->who);\n", ""),
    ("cleanup that was waiting already has no limit", "if (cleans) { wave_clean_up(t); continue; }", "if (cleans) continue;"),
    ("cleanup that begins after its time is up has no limit", "    else if (!n->timer.place) wave_timer_set(t->x, &n->timer, CLEANUP, wave_later(t->x, 0));\n", ""),
    ("exactly five seconds are too long", "WAVE_CLEANUP_TIME + 1", "WAVE_CLEANUP_TIME"),
    ("a place that comes free is not kept", "  t->next = n->free, n->free = t;\n", ""),
    ("a `spawn` that waits for a place is not woken", "    wave_over(w, HAPPENED);\n    return;", "    return;"),
    ("a place that passed on is free as well", "    n->block = NULL, w->into = t;\n", "    n->block = NULL, w->into = t, t->next = n->free, n->free = t;\n"),
    ("a task of a cancelled nursery keeps its place", "  wave_wait *w = n->block;\n", "  wave_wait *w = n->block;\n  if (n->s.cancelled && w && w->kind == IN_PLACE) return;\n"),
    ("a cancel calls off the wait for a place", "  [IN_PLACE] = {\"`spawn` for a place in a nursery\", STAYS},", "  [IN_PLACE] = {\"`spawn` for a place in a nursery\", LEAVES_HEAP},"),
    ("a slot counts twice once it holds an item", "  c->reserved--;\n  if (w ||", "  if (w ||"),
    ("drain does not wait for reserved slots", "  bool waits = c->reserved;", "  bool waits = false;"),
    ("a sender that moves keeps its old holder", "{ WAVE_SHARED; if (s) s->holder = holder; }", "{ (void)s, (void)holder; }"),
    ("no thread left goes unnoticed", "      pthread_create(&b->thread, &how, wave_baton_main, b))", "      (pthread_create(&b->thread, &how, wave_baton_main, b), false))"),
    ("a channel is freed as if it had no room", "wave_free(c, 1, sizeof *c + (size_t)c->cap * c->size);", "wave_free(c, 1, sizeof *c);"),
    ("the baton is passed on before the thread waits for it", "    me->state = WAITS;\n    wave_resume(next);\n", "    wave_resume(next), usleep(200);\n    me->state = WAITS;\n", "thread"),
]


def main():
    args = sys.argv[1:]
    everything = args[:1] == ["all"]
    with tempfile.TemporaryDirectory() as room:
        if args == ["cost"]:
            print(run([build(room, "fast"), "cost"], limit=300)[1], end="")
            return
        numbers = [int(a) for a in args[everything:]] + [None, None]
        count, seed = numbers[0] or 300, numbers[1] or 1
        made, expected = programs(count, seed)
        for name in ["address,undefined", "thread", "plain"][:3 if everything else 1]:
            before, program = time.time(), build(room, name)
            wrong = None
            for i in range(0, count, 1000):
                wrong = wrong or compare(room, program, made[i:i + 1000], expected[i:i + 1000])
            wrong = wrong or alone(program, name != "plain")
            if wrong: sys.exit(f"{name}: {wrong}")
            print(f"{name}: {count} programs ran as the model says in both lowerings, {time.time() - before:.0f} s", flush=True)
        seen = Counter(what for text in expected for what, mark in SEEN.items() if mark in text)
        print(f"{sum(len(text.split()) for text in expected)} events; programs with: " + ", ".join(f"{what} {seen[what]}" for what in SEEN))
        if count >= 300 and any(not seen[what] for what in SEEN): sys.exit("the programs show too little")
        if not everything: return
        with open(os.path.join(SOURCE, "tasks.h")) as f: text = f.read()
        missed = 0
        for what, right, wrong, *how in MISTAKES:
            if text.count(right) != 1: sys.exit(f"{what}: tasks.h has {text.count(right)} places for it")
            program = build(room, *(how or ["address,undefined"]), text.replace(right, wrong))
            found = compare(room, program, made[:500], expected[:500], MISTAKE_HANGS) or alone(program, True, MISTAKE_HANGS)
            missed += not found
            how = re.search(r"\w+Sanitizer: \S+(?: race)?|runtime error: [^\n]*|took too long|LEAK", found or "")
            print(f"{'noticed' if found else 'MISSED '}: {what} ({how.group() if how else 'ran otherwise'})", flush=True)
        if missed: sys.exit(f"{missed} of {len(MISTAKES)} mistakes were missed")


if __name__ == "__main__": main()
