#!/usr/bin/env python3
"""What tasks of two threads do to each other, in every order that is possible: a wait in a channel or signal that is served,
called off and closed, a thread that goes to sleep while another wakes it, and the end of an `await par for`.

  python3 tests/c/across.py            every row, then each of MISTAKES put in, which some row has to notice

This is a model and not the C of src/tasks.h. A thread is a generator that runs alone from one `yield` to the next, and every
way to take turns is tried. What `yield` hands over says what comes next: a lock, a bell, or a look at what others write
without a lock. That last kind may be seen late: a store stays with its thread until something forces it out, as on real
processors. `sc` says that a store is `seq_cst`, so that it is out before the thread reads on.
"""
import sys


class Wrong(Exception):
    pass


def need(true, what):
    if not true:
        raise Wrong(what)


class World:
    """Everything that threads share. `late` has the store of each thread that others do not see yet."""

    def __init__(self, count, mistake):
        self.mistake, self.locks, self.late = mistake, {}, [None] * count
        self.inbox, self.asleep, self.bell = [[] for _ in range(count)], [0] * count, [False] * count
        self.awake, self.over, self.notes, self.got, self.dropped, self.made = count, False, [], [], [], []

    def out(self, me):
        if self.late[me]:
            kind, to, what = self.late[me]
            self.late[me] = None
            if kind == "push":
                self.inbox[to].append(what)
            else:
                self.asleep[to] = what


# ---- how threads wake each other

AWAKE, SLEEPS, RESTS = 0, 1, 2


def store(w, me, what):
    """The two stores that a load of the same thread must not overtake."""
    yield "step"
    w.out(me)
    w.late[me] = what
    if w.mistake != "release instead of seq_cst":
        w.out(me)


def push(w, me, to, message):
    yield from store(w, me, ("push", to, message))
    yield "step"
    asleep = w.asleep[to] if not (w.late[to] and w.late[to][0] == "asleep" and to == me) else w.late[to][2]
    if asleep == RESTS:
        yield "lock", "rest"
        if w.asleep[to] == RESTS:
            w.asleep[to], w.awake = AWAKE, w.awake + 1
        yield "unlock", "rest"
    if asleep:
        yield "step"
        w.bell[to] = True


def idle(w, me, timer):
    """No task of this thread is ready. Whoever has a timer does not rest, since that wakes it."""
    if timer:
        yield from store(w, me, ("asleep", me, SLEEPS))
        yield "step"
        if w.mistake != "the inbox is not looked at again" and w.inbox[me]:
            w.out(me)
            w.asleep[me] = AWAKE
            return
        yield "bell or timer", me
        w.out(me)
        w.bell[me], w.asleep[me] = False, AWAKE
        return
    yield "lock", "rest"
    yield from store(w, me, ("asleep", me, RESTS))
    yield "step"
    if w.mistake != "the inbox is not looked at again" and w.inbox[me]:
        w.out(me)
        w.asleep[me] = AWAKE
        yield "unlock", "rest"
        return
    w.awake -= 1
    if not w.awake:
        need(not any(w.inbox), "a deadlock is told, and a message is on its way")
        w.over = True
        yield "unlock", "rest"
        return
    yield "unlock", "rest"
    yield "bell", me
    w.bell[me] = False
    yield "lock", "rest"
    if w.asleep[me] == RESTS:
        w.asleep[me], w.awake = AWAKE, w.awake + 1
    yield "unlock", "rest"


def turn(w, me, timer=False):
    """Empties the inbox, or waits for what comes."""
    yield "step"
    took, w.inbox[me] = w.inbox[me], []
    if not took:
        yield from idle(w, me, timer)
    return took


# ---- channels and signals

class Channel:
    def __init__(self, name, cap, senders):
        self.name, self.cap, self.senders, self.items, self.reserved = name, cap, senders, [], 0
        self.takers, self.givers, self.shut, self.freed = [], [], False, False


class Wait:
    """One of these lies in the frame of the task that waits. `gone` is set once the frame may be."""

    def __init__(self, owner):
        self.owner, self.state, self.queue, self.item, self.gone = owner, "NEW", None, None, False


def serve(w, me, queue, state, item=None):
    """Under the lock. Gives back what is to be told to whom."""
    if not queue:
        return None
    wait = queue.pop(0)
    need(wait.state == "QUEUED", f"a wait is served that is {wait.state}")
    wait.state, wait.queue, wait.item = state, None, item
    return wait


def tell(w, me, wait):
    """The task goes on, on the thread that it belongs to."""
    if not wait:
        return
    owner = wait.owner
    if w.mistake == "the owner is read after the push":
        yield from push(w, me, owner, wait)
        yield "step"
        need(not wait.gone, "a wait is read after its frame has gone")
        return
    yield from push(w, me, owner, wait)


def leave(w, me, wait, timer, cancel):
    """Waits until it is served, or cancelled if a timer says so."""
    while True:
        messages = yield from turn(w, me, timer)
        need(all(m is wait for m in messages) and len(messages) < 2, "a wait ends twice")
        if messages:
            wait.gone = True
            return wait.state
        if w.over:
            return "DEADLOCK"
        if not timer:
            continue
        # The timer: a cancel, which this thread does itself.
        timer = False
        yield "lock", cancel
        if wait.state == "QUEUED" or w.mistake == "a cancel does not look":
            if wait.queue and wait in wait.queue:
                wait.queue.remove(wait)
            wait.state, wait.queue = "CALLED OFF", None
            yield "unlock", cancel
            wait.gone = True
            return "CALLED OFF"
        yield "unlock", cancel


def queue_up(w, wait, queue, lock):
    if w.mistake == "a wait is queued before it says so":
        queue.append(wait)
        wait.queue = queue
        yield "unlock", lock
        yield "step"
        wait.state = "QUEUED"
        return
    wait.state, wait.queue = "QUEUED", queue
    queue.append(wait)
    yield "unlock", lock


def alive(c):
    need(not c.freed, "a channel is used after it is freed")


def ends(c):
    if c.shut and not c.senders:
        need(not c.freed, "a channel is freed twice")
        c.freed = True


def room(c):
    """Under the lock, when room came free."""
    if c.givers and not c.shut:
        c.reserved += 1
        return True


def put(w, me, c, item, timer=False):
    """`reserve`, then `put`."""
    yield "lock", c.name
    alive(c)
    if c.shut:
        yield "unlock", c.name
        w.dropped.append(item)
        return "REFUSED"
    if len(c.items) + c.reserved == c.cap:
        wait = Wait(me)
        yield from queue_up(w, wait, c.givers, c.name)
        how = yield from leave(w, me, wait, timer, c.name)
        if how != "HAPPENED":
            w.dropped.append(item)
            return how
    else:
        c.reserved += 1
        yield "unlock", c.name
    yield "lock", c.name
    alive(c)
    c.reserved -= 1
    taker, lost = None, False
    if c.shut:
        lost = True
    elif c.takers:
        taker = serve(w, me, c.takers, "HAPPENED", item)
    else:
        c.items.append(item)
    giver = serve(w, me, c.givers, "HAPPENED") if taker and room(c) else None
    yield "unlock", c.name
    if lost:
        w.dropped.append(item)
    yield from tell(w, me, taker)
    yield from tell(w, me, giver)
    return "HAPPENED"


def recv(w, me, c, timer=False):
    yield "lock", c.name
    alive(c)
    if c.items:
        w.got.append(c.items.pop(0))
        giver = serve(w, me, c.givers, "HAPPENED") if room(c) else None
        yield "unlock", c.name
        yield from tell(w, me, giver)
        return "HAPPENED"
    if not c.senders:
        yield "unlock", c.name
        return "REFUSED"
    wait = Wait(me)
    yield from queue_up(w, wait, c.takers, c.name)
    how = yield from leave(w, me, wait, timer, c.name)
    # Served before the cancel: it happened, and the task that goes on has the item and drops it.
    if how == "HAPPENED":
        w.got.append(wait.item)
    return how


def offer(w, me, c, item):
    """Never waits."""
    yield "lock", c.name
    alive(c)
    taker, lost = None, c.shut or len(c.items) + c.reserved == c.cap
    if not lost:
        taker = serve(w, me, c.takers, "HAPPENED", item)
        if not taker:
            c.items.append(item)
    yield "unlock", c.name
    if lost:
        w.dropped.append(item)
    yield from tell(w, me, taker)


class Signal:
    def __init__(self):
        self.waiting, self.notified = [], False


def notify(w, me, s):
    yield "lock", "signal"
    first = serve(w, me, s.waiting, "HAPPENED")
    if not first and w.mistake != "a notify is not remembered":
        s.notified = True
    yield "unlock", "signal"
    yield from tell(w, me, first)


def wait_for(w, me, s, timer=False):
    yield "lock", "signal"
    if s.notified:
        s.notified = False
        yield "unlock", "signal"
        return "HAPPENED"
    wait = Wait(me)
    yield from queue_up(w, wait, s.waiting, "signal")
    return (yield from leave(w, me, wait, timer, "signal"))


def drop_sender(w, me, c):
    yield "lock", c.name
    alive(c)
    c.senders -= 1
    refused = [serve(w, me, c.takers, "REFUSED") for _ in list(c.takers)] if not c.senders else []
    ends(c)
    yield "unlock", c.name
    for wait in refused:
        yield from tell(w, me, wait)


def drop_receiver(w, me, c):
    yield "lock", c.name
    alive(c)
    c.shut = True
    left, c.items = c.items, []
    refused = [serve(w, me, c.givers, "REFUSED") for _ in list(c.givers)]
    if w.mistake == "items are dropped under the lock":
        yield from drop_items(w, me, left)
        left = []
    ends(c)
    yield "unlock", c.name
    for wait in refused:
        yield from tell(w, me, wait)
    yield from drop_items(w, me, left)


def drop_items(w, me, items):
    for item in items:
        w.dropped.append(item)
        if isinstance(item, Channel):
            yield from drop_sender(w, me, item)


# ---- the end of a loop

class Part:
    """What a thread has of a loop. The thread that called has made it, and frees it."""

    def __init__(self):
        self.done, self.asked, self.answered, self.freed = False, False, False, False


def use(p):
    need(not p.freed, "a part is used after it is freed")


def caller(w, me, p, loop, cancelled):
    """Its own items are done. It is cancelled at any time, if it is at all."""
    yield from push(w, me, 1, ("BEGIN", p))
    timer = cancelled
    while True:
        messages = yield from turn(w, me, timer)
        stop = False
        for what, p in messages:
            if what == "FAILED":
                stop = True
            elif what == "DONE":
                p.done = True
            else:
                p.answered = True
        if not messages and timer:
            timer, stop = False, True
            if loop["state"] == "OPEN":
                loop["state"] = "CANCELLED"
        if stop and not p.done and not p.asked:
            p.asked = True
            yield from push(w, me, 1, ("CANCEL", p))
        if p.done and (p.answered or not p.asked or w.mistake == "a part is freed too soon"):
            break
    need(not p.freed, "a part is freed twice")
    p.freed = True
    loop["ended"] = True
    yield from push(w, me, 1, ("STOP", None))


def part(w, me, loop, fails):
    """Runs one item, which waits once. Every CANCEL is answered, also when the part has ended."""
    begun = waits = False
    while True:
        messages = yield from turn(w, me, begun and waits)
        ready = begun and waits and not messages
        for what, p in messages:
            if what == "STOP":
                return
            use(p)
            if what == "BEGIN":
                need(not loop.get("ended"), "an item begins after the loop has ended")
                begun = waits = True
                mine = p
            else:
                ready |= waits
                yield from push(w, me, 0, ("ANSWER", p))
        if ready:
            waits = False
            yield "step"
            use(mine)
            if fails and loop["state"] == "OPEN":
                loop["state"] = "FAILED"
                yield from push(w, me, 0, ("FAILED", mine))
            yield from push(w, me, 0, ("DONE", mine))


# ---- rows

def then(*parts):
    def run():
        for p in parts:
            yield from p()
    return run()


def row_items(w, taker_timer, giver_timer, cap):
    """Three items, of which any may be cut off."""
    c = Channel("c", cap, 1)
    w.made += [1, 2]

    def gives():
        for item in (1, 2):
            yield from put(w, 0, c, item, giver_timer and item == 2)
        yield from drop_sender(w, 0, c)

    def takes():
        for i in range(3):
            how = yield from recv(w, 1, c, taker_timer and i == 1)
            if how == "REFUSED":
                break
        yield from drop_receiver(w, 1, c)

    def check():
        need(sorted(w.got + w.dropped) == w.made, f"items are lost or doubled: got {w.got}, dropped {w.dropped}")
        need(w.got == sorted(w.got), "items come in another order")
        need(c.freed and not c.reserved, "the channel is left, or room in it")
    return [then(gives), then(takes)], check


def row_offers(w, taker_timer):
    """Two offers to a taker that may be cut off. One that finds no room is dropped, and so are those that nobody takes."""
    c = Channel("c", 1, 1)
    w.made += [1, 2]

    def gives():
        for item in (1, 2):
            yield from offer(w, 0, c, item)
        yield from drop_sender(w, 0, c)

    def takes():
        while (yield from recv(w, 1, c, taker_timer)) == "HAPPENED":
            pass
        yield from drop_receiver(w, 1, c)

    def check():
        need(sorted(w.got + w.dropped) == w.made, f"items are lost or doubled: got {w.got}, dropped {w.dropped}")
        need(c.freed and not c.reserved, "the channel is left, or room in it")
    return [gives(), takes()], check


def row_signal(w, timer):
    """One `notify` ends one `wait`, or is remembered for the next. A wait that is called off uses none up."""
    s, ways = Signal(), []

    def waits():
        how = yield from wait_for(w, 1, s, timer)
        ways.append(how)
        if how == "CALLED OFF":
            ways.append((yield from wait_for(w, 1, s)))

    def check():
        need(ways[-1] == "HAPPENED" and not s.notified, f"a notify is lost: {ways}")
    return [notify(w, 0, s), waits()], check


def row_crossed(w):
    """Two channels, each with a sender of the other inside, both let go at once."""
    a, b = Channel("a", 1, 1), Channel("b", 1, 1)
    a.items, b.items = [b], [a]

    def check():
        need(a.freed and b.freed, "a channel is left")
    return [drop_receiver(w, 0, a), drop_receiver(w, 1, b)], check


def row_deadlock(w):
    """Each waits for the other, and nothing else can come."""
    a, b = Channel("a", 1, 1), Channel("b", 1, 1)
    ways = []

    def one(me, mine):
        how = yield from recv(w, me, mine)
        ways.append(how)

    def check():
        need(ways and all(how == "DEADLOCK" for how in ways), f"no deadlock is told: {ways}")
    return [one(0, a), one(1, b)], check


def row_answer(w):
    """There and back, so each sleeps while the other wakes it."""
    a, b = Channel("a", 1, 1), Channel("b", 1, 1)
    w.made += [1, 2]

    def asks():
        yield from put(w, 0, a, 1)
        how = yield from recv(w, 0, b)
        need(how == "HAPPENED", f"the answer is {how}")

    def answers():
        how = yield from recv(w, 1, a)
        need(how == "HAPPENED", f"the question is {how}")
        yield from put(w, 1, b, 2)
    return [asks(), answers()], lambda: need(sorted(w.got) == w.made, "an item is lost")


def row_loop(w, fails, cancelled):
    p, loop = Part(), {"state": "OPEN"}

    def check():
        need(p.freed, "the part is left")
        need(loop["state"] == "FAILED" if fails and not cancelled else True, "the failure is lost")
    return [caller(w, 0, p, loop, cancelled), part(w, 1, loop, fails)], check


ROWS = {
    **{f"items, room for {cap}{', a cancelled taker' * a}{', a cancelled giver' * b}": (lambda w, a=a, b=b, cap=cap: row_items(w, a, b, cap)) for cap in (1, 2) for a in (0, 1) for b in (0, 1)},
    "offers": lambda w: row_offers(w, False),
    "offers, a cancelled taker": lambda w: row_offers(w, True),
    "a signal": lambda w: row_signal(w, False),
    "a signal, a cancelled wait": lambda w: row_signal(w, True),
    "channels in each other": row_crossed,
    "a deadlock": row_deadlock,
    "there and back": row_answer,
    **{f"a loop{', an item fails' * a}{', cancelled' * b}": (lambda w, a=a, b=b: row_loop(w, a, b)) for a in (0, 1) for b in (0, 1)},
}
MISTAKES = ["release instead of seq_cst", "the inbox is not looked at again", "the owner is read after the push", "a cancel does not look",
            "a wait is queued before it says so", "items are dropped under the lock", "a part is freed too soon", "a notify is not remembered"]


# ---- every order

def replay(make, mistake, choices):
    """The world after these turns, and what each thread may do next."""
    w = World(2, mistake)
    threads, check = make(w)
    asks = [next(t, None) for t in threads]
    for kind, me in choices:
        if kind == "out":
            w.out(me)
            continue
        ask = asks[me]
        if ask[0] == "lock":
            need(ask[1] not in w.locks, "a lock is taken twice")
            w.locks[ask[1]] = me
        elif ask[0] == "unlock":
            # What was stored before a lock is let go is seen by whoever takes it next.
            w.out(me)
            del w.locks[ask[1]]
        asks[me] = next(threads[me], None)
    return w, asks, check, threads


def may(w, ask, me):
    if ask is None:
        return False
    if w.over and ask[0] == "bell":
        return True
    return {"step": True, "unlock": True, "lock": ask[-1] not in w.locks, "bell": w.bell[me], "bell or timer": True}[ask if isinstance(ask, str) else ask[0]]


def picture(w, asks, threads):
    """All that decides what can still happen: what is shared, and where each thread stands with its own variables."""
    names = {}

    def flat(v):
        if isinstance(v, (int, str, bool, type(None))):
            return v
        if isinstance(v, (list, tuple)):
            return tuple(map(flat, v))
        if isinstance(v, dict):
            return tuple((k, flat(x)) for k, x in sorted(v.items(), key=lambda kv: str(kv[0])))
        if isinstance(v, (Channel, Signal, Wait, Part)):
            if id(v) in names:
                return names[id(v)]
            names[id(v)] = f"#{len(names)}"
            return (names[id(v)], type(v).__name__, flat(vars(v)))
        if hasattr(v, "gi_frame"):
            return stack(v)
        if isinstance(v, World):
            return "world"
        if hasattr(v, "__closure__") and v.__closure__:
            return tuple(flat(c.cell_contents) for c in v.__closure__ if not callable(c.cell_contents))
        return type(v).__name__

    def stack(g):
        out = []
        while g is not None and getattr(g, "gi_frame", None):
            out.append((g.gi_code.co_name, g.gi_frame.f_lasti, flat(dict(g.gi_frame.f_locals))))
            g = g.gi_yieldfrom
        return tuple(out)
    return (flat({k: v for k, v in vars(w).items() if k != "mistake"}), flat(asks), tuple(map(stack, threads)))


def every(make, mistake=None, limit=400000):
    seen, todo = set(), [()]
    while todo:
        choices = todo.pop()
        try:
            w, asks, check, threads = replay(make, mistake, choices)
            key = picture(w, asks, threads)
            if key in seen:
                continue
            seen.add(key)
            need(len(seen) < limit, "too many states")
            next_ones = [("run", me) for me in (0, 1) if may(w, asks[me], me)] + [("out", me) for me in (0, 1) if w.late[me]]
            if not next_ones:
                need(asks == [None, None], f"nothing goes on: {asks}")
                check()
        except Wrong as e:
            return len(seen), f"{e}, after {len(choices)} steps"
        todo += [(*choices, c) for c in next_ones]
    return len(seen), None


def main():
    bad = 0
    for name, make in ROWS.items():
        count, wrong = every(make)
        print(f"{name}: {count} states{', WRONG: ' + wrong if wrong else ''}", flush=True)
        bad += bool(wrong)
    for mistake in MISTAKES:
        by = next(((name, wrong) for name, make in ROWS.items() if (wrong := every(make, mistake)[1])), None)
        print(f"{mistake}: {': '.join(by) if by else 'NOT NOTICED'}", flush=True)
        bad += not by
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
