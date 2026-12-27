"""Random programs that say what they do and when, and a model of whose turn it is, for `holes.py`.

The model says exactly what `wave run --seed N` must print: it takes turns, wakes, cancels and cleans up by the rules of
`SPEC.md`. It was written from those and shares nothing with the interpreter but the numbers that a seed stands for.
"""
import random

HEAD = """import channel
import clock
import net
import signal
import term

type oops = enum { one, two, three } derives eq, show
type holder = enum { left(string), right(i64, string), nobody }

fn send(name: str, tx: channel.sender[i64], d: i64, uses: bool) fails channel.closed needs { suspend, io, par, alloc } {
    with slot = try await reserve(tx) {
        term.print("{name} has room")
        if d != 0 { await clock.sleep(ms(d)) }
        with_slot(move slot, uses)
        term.print("{name} sent")
    }
}

fn with_slot(slot: move channel.slot[i64], uses: bool) needs { par } { if uses { put(move slot, 7) } else { _ = move slot } }

fn seen(found: channel.next[i64]) -> string needs { alloc } { match found { item(x) => "some({x})", empty => "empty", over => "over" } }

fn told(name: str, data: slice[u8]) needs { io.term, alloc } {
    var sum = 0
    for b in data { sum = (sum * 31 + i64(b)) % 1_000_003 }
    term.print("{name} {len(data)} {sum}")
}

fn read[t: any + net.reads](name: str, c: mut t, most: i64) needs { suspend, io, alloc } {
    match catch await net.read(mut c, most) {
        ok(data) => { told(name, data) },
        err(e) => { term.print("{name} {e}") },
    }
}

fn read_all[t: any + net.reads](name: str, c: mut t, limit: i64) needs { suspend, io, alloc } {
    match catch await net.read_all(mut c, limit) {
        ok(text) => { told(name, bytes(text)) },
        err(e) => { term.print("{name} {e}") },
    }
}

fn write[t: any + net.writes](name: str, c: mut t, times: i64) needs { suspend, io, alloc } {
    await net.write(mut c, bytes(repeat("0123456789abc", times))) catch e {
        term.print("{name} {e}")
        return
    }
    term.print("{name} wrote")
}

fn finish[t: any + net.writes](name: str, c: mut t) needs { suspend, io, alloc } {
    await net.finish(mut c) catch e {
        term.print("{name} {e}")
        return
    }
    term.print("{name} finished")
}

"""
ERRORS = ["one", "two", "three"]
TIMES = [-1, 0, 1, 1, 2, 2, 3, 5]
# What only one task has at a time.
HALVES = ("reading", "writing")
LENT = ("conn", "listener", *HALVES)
# How many places a nursery has: most grow, and some have so few that `spawn` waits.
PLACES = [None, None, None, 1, 2, 3]
LEAVES = ("fail", "return", "break", "continue")
# How often 13 bytes are sent at once, and how many are asked for. One direction has room for 65,536.
SENT = [0, 1, 1, 2, 3, 20, 5000, 6000]
ASKED = [1, 7, 30, 100, 100_000]
# Two that several want, one that nobody has, and the first two that a port 0 is given.
PORTS = [0, 0, 1, 1, 2]
CALLED = [1, 1, 2, 3, 49152, 49152, 49153]


class Sized(str):
    """The name of a nursery, with how many places it has, if it has so many."""
    def __new__(cls, name, size):
        sized = super().__new__(cls, name)
        sized.size = size
        return sized


def opens(name):
    """How a nursery with this name is opened, and how a task is started in it."""
    return f"nursery{f'[{name.size}]' if name.size else ''} {name}", f"{'await ' if name.size else ''}spawn({name}, "


def inside(s):
    """The blocks directly inside a statement."""
    return {"loop": s[2:], "each": s[3:], "either": s[4:], "defer": s[2:], "nursery": [b for b in s[3:] if b is not None], "spawn": s[3:4], "listen": s[4:], "connect": s[4:], "accept": s[4:], "serve": s[5:], "halves": s[4:], "gives": s[4:]}.get(s[0], ())


def ends(s):
    """Whether nothing can follow this statement, so that the checker would refuse what does."""
    if s[0] in LEAVES: return True
    if s[0] == "gives": return stops(s[4]) and stops(s[5])
    if s[0] == "halves": return stops(s[4])
    return s[0] == "nursery" and stops(s[3]) and (s[4] is None or stops(s[4]))


def stops(block):
    return any(ends(s) for s in block)


def fails(block, name=None):
    """Whether this may end in a failure, or with `name`, whether it starts a task of that nursery that may."""
    for s in block:
        if name is None and (s[0] == "fail" or s[0] == "send" and s[5]): return True
        if s[0] == "nursery" and name is None:
            if fails(s[4]) if s[4] is not None else can_fail(s): return True
        elif s[0] == "spawn":
            if name == s[1] and fails(s[3]) or name and fails(s[3], name): return True
        elif s[0] == "serve":
            if name == s[4] and fails(s[5]) or name and fails(s[5], name): return True
        elif any(fails(b, name) for b in inside(s)): return True
    return False


def can_fail(s):
    _, name, within, body, _ = s
    return within is not None or fails(body) or fails(body, name)


class Program:
    def __init__(self, seed):
        self.r, self.count = random.Random(seed), 0
        self.net = self.r.random() < 0.5
        self.body = self.channels(self.r.randrange(1, 4))
        seen = [v for s in self.body for v in ([("tx", s[1]), ("rx", s[2])] if s[0] == "chan" else [s])]
        rest = self.block(seen, 6, [], {"fail", "return"}, 0)
        if self.net: rest = self.network(seen) + rest
        # Most of them get stuck somewhere, which a deadline turns into a cancellation.
        self.body += [("nursery", Sized(self.name("n"), None), 40, rest, [])] if self.r.random() < 0.7 else rest
        self.lines = []
        self.write(self.body, 1)
        fallible = fails(self.body)
        ends = "    await go() catch e { term.print(\"failed {e}\") }" if fallible else "    await go()"
        self.text = HEAD + f"fn go(){' fails oops | channel.closed | timed_out' * fallible} needs {{ suspend, io, par, alloc }} {{\n" + "\n".join(self.lines) + "\n}\n\nfn main() needs { suspend, io, par, alloc } {\n" + ends + "\n    term.print(\"end\")\n}\n"

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def places(self):
        return Sized(self.name("n"), self.r.choice(PLACES))

    # ---- making one up

    def channels(self, n):
        return [self.r.choice([("chan", self.name("tx"), self.name("rx"), self.r.randrange(1, 4)), ("signal", self.name("s"))]) for _ in range(n)]

    def network(self, seen):
        """Some who listen and some who call them."""
        n, outer, tasks = Sized(self.name("n"), None), list(seen), []
        for _ in range(self.r.randrange(1, 3)):
            l, inner = self.name("l"), self.places()
            rounds = [self.serve(l, inner, seen) for _ in range(self.r.randrange(1, 3))]
            some = self.block([*seen, ("listener", l)], 2, [(inner, list(seen))], {"break", "continue"}, 2) if self.r.random() < 0.3 else []
            serving = ("nursery", inner, None, [("loop", self.r.randrange(1, 4), some if stops(some) else some + rounds)], None)
            if can_fail(serving): serving = (*serving[:4], [])
            tasks.append(("spawn", n, [], [("listen", self.name("listen "), l, self.r.choice(PORTS), [serving])], ()))
        for _ in range(self.r.randrange(1, 5)):
            wait = [("sleep", self.r.choice(TIMES))] if self.r.random() < 0.5 else []
            tasks.append(("spawn", n, [], wait + [self.connect(seen, 1)], ()))
        s = ("nursery", n, self.r.choice([None, 3, 8, 20]), self.r.sample(tasks, len(tasks)) if self.r.random() < 0.3 else tasks, None)
        return [(*s[:4], self.block(outer, 1, [], {"fail"}, 2)) if can_fail(s) else s]

    def connect(self, seen, depth):
        c = self.name("c")
        return ("connect", self.name("connect "), c, self.r.choice(CALLED), self.talk(c, seen, depth))

    def serve(self, l, n, seen):
        c = self.name("c")
        return ("serve", self.name("serve "), l, c, n, self.talk(c, seen, 2))

    def talk(self, c, seen, depth):
        """A block in which `c` is a connection. A task inside cannot have it too."""
        return self.block([*(v for v in seen if v[0] not in LENT), ("conn", c)], 6, [], {"return"}, depth + 1)

    def halves(self, c, seen, size, depth, deferred):
        """Two tasks, each with a half of `c`, which nobody else has until both have ended."""
        n, r, w = self.places(), self.name("r"), self.name("w")
        rest = [v for v in seen if v[0] not in LENT]
        tasks = [self.spawn(n, [], [], size + 2, depth, [(kind, x)], rest) for kind, x in zip(HALVES, (r, w))]
        s = ("nursery", n, self.r.choice(TIMES) if self.r.random() < 0.4 else None, self.r.sample(tasks, 2) + self.block(rest, 1, [], (), depth + 2, deferred), None)
        return ("halves", c, r, w, [(*s[:4], self.block(rest, 1, [], (), depth + 2, deferred)) if can_fail(s) else s])

    def block(self, seen, size, open, ways, depth, deferred=False):
        """`seen` is what may be used, by kind, `open` the nurseries, and `ways` those in which it may be left early."""
        seen, out, last, own = list(seen), [], [], []  # `own` is what may be moved from here
        def any_of(kind, at):
            found = [v[at] for v in seen if v[0] == kind]
            return self.r.choice(found) if found else None
        for _ in range(self.r.randrange(1, size + 2)):
            if stops(out): break
            reads, writes = (any_of("conn", 1) or any_of(half, 1) for half in HALVES)
            kind = self.r.choices(["say", "sleep", "chan", "signal", "copy", "drop", "send", "offer", "recv", "poll", "each", "notify", "wait", "loop", "spin", "defer", "nursery", "spawn", "leave", "halves", "read", "read_all", "write", "finish", "listen", "connect", "accept", "serve", "either", "gives"],
                                  [3, 6, 3, 1, 2, 3, 5, 2, 5, 3, 4, 3, 2, 2, 1, 3 * (not deferred), 5 * (depth < 5), 8 * bool(open), 1 * (depth > 1 and bool(ways)),
                                   25 * bool(any_of("conn", 1) and depth < 5), *([30, 2] if reads else [0] * 2), *([30, 5] if writes else [0] * 2), *([self.net * (depth < 4)] * 2), *([3, 3 * bool(open)] if any_of("listener", 1) else [0] * 2), 3 * (depth < 5), 5 * bool(own and depth < 5)])[0]
            tx, rx, sig, c, l = any_of("tx", 1), any_of("rx", 1), any_of("signal", 1), any_of("conn", 1), any_of("listener", 1)
            small = (size + 1) // 2
            if kind == "say": out.append(("say", self.name("say ")))
            elif kind == "sleep":
                # Now and then one that cleanup has no time for.
                out.append(("sleep", self.r.choice(TIMES) if self.r.random() < (0.9 if deferred else 0.99) else self.r.choice([4999, 5000, 5001])))
            elif kind == "chan":
                s = ("chan", self.name("tx"), self.name("rx"), self.r.randrange(1, 4))
                out.append(s)
                seen += [("tx", s[1]), ("rx", s[2])]
                if self.r.random() < 0.5:
                    drain = ("drain", self.name("drain "), s[2], self.r.choice([None, 0, 1, 2]))
                    if deferred or self.r.random() < 0.5: last.append(drain)
                    else: out.append(("defer", False, [drain]))
                else: own.append(("rx", s[2]))
                own.append(("tx", s[1]))
            elif kind == "signal":
                out.append(("signal", self.name("s")))
                seen.append(out[-1])
            elif kind == "copy" and tx:
                out.append(("copy", self.name("tx"), tx))
                own.append(("tx", out[-1][1]))
                seen.append(own[-1])
            elif kind == "drop" and own:
                x = own.pop(self.r.randrange(len(own)))
                seen.remove(x)
                out.append(("drop", *x))
            elif kind == "send" and tx: out.append(("send", self.name("send "), tx, self.r.choice([0, 0, 0, 1, 2]), self.r.random() < 0.85, "fail" in ways and self.r.random() < 0.3))
            elif kind == "offer" and tx: out.append(("offer", self.name("offer "), tx))
            elif kind == "recv" and rx: out.append(("recv", self.name("recv "), rx))
            elif kind == "poll" and rx: out.append(("poll", self.name("poll "), rx))
            elif kind == "each" and rx and depth < 4:
                # Who puts in a new item for each one that comes would never end.
                takers = lambda some: [v for v in some if v[0] != "tx"]
                body = self.block(takers(seen), small, [(n, takers(theirs)) for n, theirs in open], {*ways, "break", "continue"}, depth + 1, deferred)
                # Most end before the senders do.
                if not stops(body) and self.r.random() < 0.5: body.append(("break", None))
                out.append(("each", self.name("each "), rx, body))
            elif kind == "notify" and sig: out.append(("notify", sig))
            elif kind == "wait" and sig: out.append(("wait", sig))
            elif kind == "loop" and depth < 4: out.append(("loop", self.r.randrange(1, 4), self.block(seen, small, open, {*ways, "break", "continue"}, depth + 1, deferred)))
            elif kind == "either": out.append(("either", self.name("either "), self.r.random() < 0.5, self.r.random() < 0.5, self.block(seen, small, open, (), depth + 1, deferred)))
            elif kind == "gives":
                # One arm gives away an end of a channel, and so the other drops it when it is over. A task there may not have it.
                x = own.pop(self.r.randrange(len(own)))
                rest = [v for v in seen if v != x]
                away = ("drop", *x) if deferred or not open or self.r.random() < 0.5 else self.spawn(open[-1][0], [v for v in open[-1][1] if v != x], rest, small, depth + 1, [x])
                some = lambda seen, ways: self.block(seen, small, [(n, [v for v in theirs if v != x]) for n, theirs in open], ways, depth + 1, deferred)
                out.append(("gives", self.r.choice(["if", "else", "match"]), self.r.random() < 0.5, x, [away, *some(rest, ())], some(seen, ways) if self.r.random() < 0.8 else []))
                seen = rest
            elif kind == "spin": out.append(("spin", self.r.choice([3, 30, 64, 70])))
            elif kind == "defer":
                out.append(("defer", self.r.random() < 0.3, self.block(seen, 2, [], (), depth + 2, True)))
                # What it uses is still there when the block ends.
                own = [x for x in own if repr(x[1]) not in repr(out[-1])]
            elif kind == "nursery" and open and not deferred and self.r.random() < 0.3:
                out.append(self.cut_off(seen, open, ways, depth))
            elif kind == "nursery":
                n = self.places()
                # Its tasks refer only to what is declared outside of it.
                body = self.block(seen, small + 2, [*open, (n, list(seen))], {*ways, "fail"}, depth + 1, deferred)
                for _ in range(self.r.randrange(1, 4)): body.insert(self.r.randrange(len(body) + 1 - stops(body)) if self.r.random() < 0.3 else 0, self.spawn(n, seen, seen, small + 1, depth))
                within = self.r.choice(TIMES) if self.r.random() < 0.3 else None
                s = ("nursery", n, within, body, None)
                if can_fail(s) and ("fail" not in ways or self.r.random() < 0.7): s = (*s[:4], self.block(seen, 1, open, ways, depth + 2, deferred))
                out.append(s)
            elif kind == "spawn":
                # A deferred statement may not start one outside.
                n, theirs = self.r.choice(open[-1:] if deferred else open)
                gives = [x for x in own if self.r.random() < 0.3]
                own, seen = [x for x in own if x not in gives], [x for x in seen if x not in gives]
                out.append(self.spawn(n, [x for x in theirs if x not in gives], seen, small + 1, depth, gives))
            elif kind == "read": out.append(("read", self.name("read "), reads, self.r.choice(ASKED)))
            elif kind == "read_all": out.append(("read_all", self.name("read_all "), reads, self.r.choice(ASKED)))
            elif kind == "write": out.append(("write", self.name("write "), writes, self.r.choice(SENT)))
            elif kind == "finish": out.append(("finish", self.name("finish "), writes))
            elif kind == "halves": out.append(self.halves(c, seen, small, depth, deferred))
            elif kind == "listen":
                l = self.name("l")
                out.append(("listen", self.name("listen "), l, self.r.choice(PORTS), self.block([*seen, ("listener", l)], small, open, ways, depth + 1, deferred)))
            elif kind == "connect": out.append(self.connect(seen, depth))
            elif kind == "accept":
                c = self.name("c")
                out.append(("accept", self.name("accept "), l, c, self.talk(c, seen, depth)))
            elif kind == "serve": out.append(self.serve(l, open[-1][0], open[-1][1]))
            elif kind == "leave":
                out.append((self.r.choice(sorted(ways)), self.r.choice(ERRORS)))
                return out if not last else out[:-1] + last
        return out if stops(out) else out + last

    def cut_off(self, seen, open, ways, depth):
        """A nursery whose time is up while it has room in a channel and ends of others, and tasks outside wait for those."""
        time, ends, tasks = self.r.choice([0, 1, 2]), [], []
        for i in range(self.r.randrange(1, 4)):
            tx, rx, outside = self.name("tx"), self.name("rx"), self.r.choice(open)[0]
            ends.append(("chan", tx, rx, 1))
            if i and self.r.random() < 0.4:
                tasks.append(("spawn", outside, [], [("recv", self.name("recv "), rx)], [("rx", rx)]))
                continue
            for _ in range(self.r.randrange(1, 3)):
                x = self.name("tx")
                tasks.append(("spawn", outside, [(x, tx)], [("send", self.name("send "), x, 0, self.r.random() < 0.5, False)], ()))
            if self.r.random() < 0.3: ends.append(("defer", False, [("drain", self.name("drain "), rx, None)]))
        holds = ("send", self.name("send "), ends[0][1], time + 1, True, False)
        return ("nursery", Sized(self.name("n"), None), time, [*ends, *self.r.sample(tasks, len(tasks)), holds], self.block(seen, 1, open, ways, depth + 2))

    def spawn(self, n, theirs, seen, size, depth, gives=(), also=()):
        """A task, which sometimes gets a sender of its own, and all that its parent `gives` away."""
        theirs, seen = ([v for v in some if v[0] not in LENT] for some in (theirs, seen))
        takes = [(self.name("tx"), v[1]) for v in seen if v[0] == "tx" and self.r.random() < 0.2]
        return ("spawn", n, takes, self.block([*theirs, *(("tx", x) for x, _ in takes), *gives, *also], size, [], {"fail", "return"}, depth + 2), gives)

    # ---- writing it down

    def write(self, block, depth):
        pad = "    " * depth
        put = lambda text: self.lines.append(pad + text)
        def braces(head, body, end="}"):
            put(head + " {"); self.write(body, depth + 1); put(end)
        for s in block:
            kind = s[0]
            if kind == "say": put(f'term.print("{s[1]}")')
            elif kind == "sleep": put(f"await clock.sleep(ms({s[1]}))")
            elif kind == "chan": put(f"let channel({s[1]}, {s[2]}) = channel.new[i64]({s[3]})")
            elif kind == "signal": put(f"let {s[1]} = signal.new()")
            elif kind == "copy": put(f"let {s[1]} = copy {s[2]}")
            elif kind == "drop": put(f"_ = move {s[2]}")
            elif kind == "send":
                call = f'await send("{s[1]}", {s[2]}, {s[3]}, {str(s[4]).lower()})'
                put(f"try {call}" if s[5] else f'{call} catch {self.name("e")} {{ term.print("{s[1]} closed") }}')
            elif kind == "offer": put(f'term.print("{s[1]} {{offer({s[2]}, 8)}}")')
            elif kind == "recv": put(f'term.print("{s[1]} {{await recv({s[2]})}}")')
            elif kind == "poll": put(f'term.print("{s[1]} {{seen(poll({s[2]}))}}")')
            elif kind == "notify": put(f"notify({s[1]})")
            elif kind == "wait": put(f"await wait({s[1]})")
            elif kind == "drain":
                pause = "" if s[3] is None else f"await clock.sleep(ms({s[3]}))\n{pad}    "
                x = self.name("x")
                put(f"await drain(move {s[2]}, fn({x}: move i64) {{\n{pad}    {pause}term.print(\"{s[1]} {{{x}}}\")\n{pad}}})")
                put(f'term.print("{s[1]} done")')
            elif kind == "read": put(f'await read("{s[1]}", mut {s[2]}, {s[3]})')
            elif kind == "read_all": put(f'await read_all("{s[1]}", mut {s[2]}, {s[3]})')
            elif kind == "finish": put(f'await finish("{s[1]}", mut {s[2]})')
            elif kind == "halves": braces(f"with mut {s[2]} = {s[1]}.incoming {{ with mut {s[3]} = {s[1]}.outgoing", s[4], "} }")
            elif kind == "write": put(f'await write("{s[1]}", mut {s[2]}, {s[3]})')
            elif kind in ("listen", "connect", "accept", "serve"):
                call = f'accept(mut {s[2]})' if kind in ("accept", "serve") else f'{kind}("localhost:{s[3]}")'
                x, new, e = s[2] if kind in ("listen", "connect") else s[3], self.name("new"), self.name("e")
                put(f"match catch await net.{call} {{")
                put(f"    ok({new}) => {{")
                put(f'        term.print("{s[1]} done")')
                at = depth + 2
                if kind == "serve": self.lines.append("    " * at + f"{opens(s[4])[1]}fn[move {new}]() {{"); at += 1
                self.lines += ["    " * at + f"var {x} = move {new}", "    " * at + f"defer await net.close(move {x})"]
                self.write(s[-1], at)
                if kind == "serve": self.lines.append("    " * (at - 1) + "})")
                put("    },")
                put(f'    err({e}) => {{ term.print("{s[1]} {{{e}}}") }},')
                put("}")
            elif kind == "fail": put(f"fail {s[1]}")
            elif kind in LEAVES: put(kind)
            elif kind == "each":
                x = self.name("x")
                braces(f"for await {x} in {s[2]}", [("say", f"{s[1]} {{{x}}}"), *s[3]])
            elif kind == "loop": braces(f"for {self.name('_i')} in 0..{s[1]}", s[2])
            elif kind == "either":
                # Two patterns bind the name, and it outlasts the waits of the arm.
                x, y = self.name("x"), self.name("y")
                put(f'let {x} = {"left(" if s[2] else "right(3, "}"{s[1]}")')
                braces(f"match {'move ' if s[3] else ''}{x} {{ left({y}) | right(_, {y}) =>", s[4], "" if stops(s[4]) else f"    term.print({y})")
                put("}, nobody => { } }")
            elif kind == "gives":
                _, how, first, _, away, kept = s
                if how == "match":
                    put(f"match {'nobody' if first else 'left("")'} {{"); self.write([("arm", "nobody", away), ("arm", "left(_) | right(_, _)", kept)], depth + 1); put("}")
                else:
                    sides = (away, kept) if how == "if" else (kept, away)
                    braces(f"if {'1 < 2' if first == (how == 'if') else '2 < 1'}", sides[0], "} else {" if sides[1] else "}")
                    if sides[1]: self.write(sides[1], depth + 1); put("}")
            elif kind == "arm": braces(f"{s[1]} =>", s[2], "},")
            elif kind == "spin": 
                i = self.name("i")
                put(f'for {i} in 0..{s[1]} {{'); put("    await clock.sleep(ms(0))"); put(f'    if {i} > 55 {{ term.print("spin {{{i}}}") }}'); put("}")
            elif kind == "defer": braces("errdefer" if s[1] else "defer", s[2])
            elif kind == "spawn":
                for x, of in s[2]: put(f"let {x} = copy {of}")
                takes = ", ".join([f"move {x}" for x, _ in s[2]] + [f"{'mut' if what in HALVES else 'move'} {x}" for what, x in s[4]])
                braces(f"{opens(s[1])[1]}fn{f'[{takes}]' if takes else ''}()", s[3], "})")
            elif kind == "nursery":
                _, name, within, body, handler = s
                head = f"{'try ' if can_fail(s) and handler is None else ''}await {opens(name)[0]}{'' if within is None else f' within ms({within})'}"
                if handler is None: braces(head, body)
                else:
                    e = self.name("e")
                    braces(head, body, f"}} catch {e} {{")
                    put(f'    term.print("{name} {{{e}}}")'); self.write(handler, depth + 1); put("}")


# ---- the model

class Leave(Exception):
    """`kind` is one of the ways out, or `cancel`."""
    def __init__(self, kind, error=None):
        self.kind, self.error = kind, error


class Trap(Exception):
    pass


class Draw:
    """The numbers of a seed."""
    def __init__(self, seed): self.state = seed

    def below(self, n):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2**64
        return (self.state >> 33) % n


class Task:
    def __init__(self, nursery, around):
        # `around` lists the nurseries that may cancel it, and None where a shield begins.
        self.nursery, self.around, self.line, self.given, self.ended, self.own = nursery, around, None, None, False, len(around)


class Nursery:
    def __init__(self, owner, size=None): self.owner, self.live, self.error, self.timed, self.joining, self.free = owner, 0, None, False, False, size or float("inf")


class Channel:
    def __init__(self, room): self.room, self.items, self.senders, self.slots, self.shut, self.gone, self.getting, self.asking, self.draining = room, [], 1, 0, False, False, [], [], None


class End:
    """One end of a connection, and what is on its way there."""
    def __init__(self): self.other, self.unread, self.closed, self.cut, self.sends = None, b"", False, False, "more"

    def close(self):
        self.closed = True
        if self.unread: self.other.cut, self.other.unread = True, b""


class Run:
    def __init__(self, body, seed):
        self.body, self.draw = body, Draw(seed) if seed else None
        self.asked, self.listening, self.port = [], {}, 49151
        self.said, self.tasks, self.ready, self.clock, self.alarms, self.age, self.turns = [], [], [], 0, [], 0, 0

    def all(self):
        """What is printed, and how it ends."""
        first = Task(None, [])
        def main():
            try: yield from self.block(self.body, {}, first, [])
            except Leave as e:
                if e.kind == "fail": self.said.append(f"failed {e.error}")
            self.said.append("end")
        first.steps = main()
        self.tasks.append(first)
        self.ready.append(first)
        try:
            while True:
                if self.turns >= 64: self.look()
                while not self.ready:
                    if self.goes_on():
                        self.ring()
                        continue
                    if not self.alarms: raise Trap("deadlock: no task can go on, and nothing is left that could wake one")
                    self.clock = max(self.clock, min(self.alarms, key=lambda a: a[:2])[0])
                    self.ring()
                task = self.ready.pop(self.draw.below(len(self.ready)) if self.draw and self.ready[1:] else 0)
                self.turns += 1
                try: next(task.steps)
                except StopIteration:
                    if task is first: return self.said, ""
        except Trap as e:
            return self.said, str(e)

    # ---- time, and being called back

    def look(self):
        self.goes_on()
        self.ring()

    def ring(self):
        self.turns = 0
        while due := [a for a in self.alarms if a[0] <= self.clock]:
            alarm = min(due, key=lambda a: a[:2])
            self.alarms.remove(alarm)
            alarm[3]()

    def alarm(self, at, of, do):
        self.age += 1
        self.alarms.append((at, self.age, of, do))

    def called_back(self, task): return self.reached(task.around)

    def reached(self, around):
        for n in reversed(around):
            if n is None: return False
            if n.error: return True
        return False

    def in_cleanup(self, task):
        """Five seconds, for each cancelled nursery outside of the shield in which it waits."""
        inmost = max((i for i, n in enumerate(task.around) if n is None), default=0)
        for i, n in reversed(list(enumerate(task.around[:inmost]))):
            # What was cancelled from further out has no time of its own.
            if n and n.error and not n.timed and not self.reached(task.around[:i]):
                n.timed = True
                def over(): raise Trap("this nursery was cancelled, and its cleanup took more than five seconds")
                self.alarm(self.clock + 5000.5, n, over)

    def cancel(self, n, error):
        if n.error: return
        n.error = error
        for task in [n.owner, *self.under(n.owner, n.owner.around.index(n))]:
            if task.line is None: continue
            self.in_cleanup(task)
            # Who waits for a place in a nursery, this one or another, goes on waiting.
            if task.line != "tasks" and not isinstance(task.line, Nursery) and self.called_back(task):
                if isinstance(task.line, list): task.line.remove(task)
                self.alarms = [a for a in self.alarms if a[2] is not task]
                self.wake(task, "cancel")

    def under(self, task, start):
        """Who stands in the nurseries of a task, each before those in its own, and nobody behind a shield."""
        for n in list(task.around[start:]):
            if n is None: return
            for t in [t for t in self.tasks if t.nursery is n and not t.ended]:
                yield t
                yield from self.under(t, t.own)

    def wake(self, task, given=None):
        task.line, task.given = None, given
        self.ready.append(task)

    def wait(self, me, line):
        """`line` is the list in which it stands, if it does in one."""
        if isinstance(line, list): line.append(me)
        me.line = line
        self.in_cleanup(me)
        yield
        if me.given == "cancel": raise Leave("cancel")
        return me.given

    def begins(self, me):
        if self.called_back(me): raise Leave("cancel")

    def happened(self, me):
        self.turns += 1
        if self.turns >= 64:
            self.look()
            self.wake(me)
            yield

    # ---- the network

    def goes_on(self):
        """Tries each operation once. It gives nothing if it cannot go on, a part of what it did, or its result."""
        any = False
        for task in list(self.asked):
            got = task.op()
            any = any or got is not None
            if isinstance(got, tuple):
                self.asked.remove(task)
                self.wake(task, got[0])
        return any

    def ask(self, me, op):
        self.begins(me)
        me.op = op
        return (yield from self.wait(me, self.asked))

    def part(self, n): return n - self.draw.below(n) if self.draw and n > 1 else n

    def listen(self, port):
        def op():
            nonlocal port
            if port == 0:
                port = self.port = self.port + 1
            if port in self.listening: return "in_use",
            self.listening[port] = []
            return port,
        return op

    def connect(self, port):
        def op():
            if port not in self.listening: return "refused",
            near, far = End(), End()
            near.other, far.other = far, near
            self.listening[port].append(far)
            return near,
        return op

    def read(self, c, most):
        def op():
            if c.cut: return "disconnected",
            if c.unread:
                n = self.part(min(len(c.unread), most))
                got, c.unread = c.unread[:n], c.unread[n:]
                return got,
            if c.other.closed or c.other.sends == "nothing": return b"",
        return op

    def read_all(self, c, limit):
        got = b""
        def op():
            nonlocal got
            new = self.read(c, min(65536, limit - len(got) + 1))()
            if new in (None, ("disconnected",)): return new
            got += new[0]
            if len(got) > limit: return "too_much",
            return "more" if new[0] else (got,)
        return op

    def finish(self, c):
        def op():
            if c.sends == "nothing": return "finished",
            if c.sends == "cut off" or c.cut: return "disconnected",
            c.sends = "nothing"
            return "finished",
        return op

    def write(self, c, data):
        whole = len(data)
        def op():
            nonlocal data
            if len(data) == whole and c.sends != "more": return "disconnected",
            if data:
                if c.cut or c.other.closed: return "disconnected",
                n = self.part(min(len(data), 65536 - len(c.other.unread)))
                if not n: return None
                c.other.unread, data = c.other.unread + data[:n], data[n:]
                # Unless the rest follows, whatever comes next would be read as that.
                c.sends = "cut off" if data else "more"
            return "more" if data else ("wrote",)
        return op

    # ---- channels

    def moves(self, c):
        """Lets whoever can go on, once something changed in a channel."""
        while True:
            if c.getting and (c.items or not c.senders):
                self.wake(c.getting.pop(0), f"some({c.items.pop(0)})" if c.items else "none")
            elif c.asking and (c.shut or len(c.items) + c.slots < c.room):
                c.slots += not c.shut
                self.wake(c.asking.pop(0), "closed" if c.shut else "room")
            elif c.draining and not c.slots:
                self.wake(c.draining)
                c.draining = None
            else: return

    def takes(self, c, me):
        self.begins(me)
        if c.items or not c.senders:
            got = f"some({c.items.pop(0)})" if c.items else "none"
            self.moves(c)
            yield from self.happened(me)
            return got
        return (yield from self.wait(me, c.getting))

    def lose(self, what, c):
        if what == "tx": c.senders -= 1
        else: c.shut, c.gone, c.items = True, True, []
        self.moves(c)

    # ---- running a program

    def block(self, stmts, env, me, own):
        """`own` are the senders and channels that end with it, in the order in which they were made."""
        env, own, later, left = dict(env), list(own), [], None
        try:
            for s in stmts: yield from self.stmt(s, env, own, later, me)
        except Leave as e: left = e
        for on_error, body in reversed(later):
            if on_error and (left is None or left.kind not in ("fail", "cancel")): continue
            me.around.append(None)
            yield from self.block(body, env, me, [])
            me.around.pop()
        for what, x in reversed(own):
            if env[x] is not None: self.lose(what, env[x])
        if left: raise left

    def stmt(self, s, env, own, later, me):
        kind = s[0]
        if kind == "say": self.said.append(s[1])
        elif kind == "sleep": yield from self.sleep(s[1], me)
        elif kind == "spin":
            for i in range(s[1]):
                yield from self.sleep(0, me)
                if i > 55: self.said.append(f"spin {i}")
        elif kind == "chan":
            env[s[1]] = env[s[2]] = c = Channel(s[3])
            own += [("rx", s[2]), ("tx", s[1])]
        elif kind == "signal": env[s[1]] = {"set": False, "line": []}
        elif kind == "copy":
            env[s[1]] = env[s[2]]
            env[s[1]].senders += 1
            own.append(("tx", s[1]))
        elif kind == "drop":
            c, env[s[2]] = env[s[2]], None
            self.lose(s[1], c)
        elif kind == "send":
            _, name, tx, d, uses, hands_on = s
            c = env[tx]
            self.begins(me)
            if c.shut or len(c.items) + c.slots < c.room:
                got = "closed" if c.shut else "room"
                c.slots += not c.shut
                yield from self.happened(me)
            else: got = yield from self.wait(me, c.asking)
            if got == "closed":
                if hands_on: raise Leave("fail", "closed")
                self.said.append(f"{name} closed")
                return
            self.said.append(f"{name} has room")
            held = True
            try:
                if d: yield from self.sleep(d, me)
                c.slots, held = c.slots - 1, False
                if uses and not c.gone: c.items.append(7)
                self.moves(c)
                self.said.append(f"{name} sent")
            finally:
                if held:
                    c.slots -= 1
                    self.moves(c)
        elif kind == "offer":
            c = env[s[2]]
            fits = not c.shut and len(c.items) + c.slots < c.room
            if fits:
                c.items.append(8)
                self.moves(c)
            self.said.append(f"{s[1]} {str(fits).lower()}")
        elif kind == "recv":
            got = yield from self.takes(env[s[2]], me)
            self.said.append(f"{s[1]} {got}")
        elif kind == "each":
            while (got := (yield from self.takes(env[s[2]], me))) != "none":
                self.said.append(f"{s[1]} {got[5:-1]}")
                try: yield from self.block(s[3], env, me, [])
                except Leave as e:
                    if e.kind == "break": break
                    if e.kind != "continue": raise
        elif kind == "poll":
            c = env[s[2]]
            self.said.append(f"{s[1]} " + (f"some({c.items.pop(0)})" if c.items else "empty" if c.senders else "over"))
            self.moves(c)
        elif kind == "notify":
            signal = env[s[1]]
            if signal["line"]: self.wake(signal["line"].pop(0))
            else: signal["set"] = True
        elif kind == "wait":
            signal = env[s[1]]
            self.begins(me)
            if signal["set"]:
                signal["set"] = False
                yield from self.happened(me)
            else: yield from self.wait(me, signal["line"])
        elif kind == "drain":
            _, name, rx, d = s
            c = env[rx]
            me.around.append(None)
            c.shut = True
            self.moves(c)
            if c.slots:
                c.draining = me
                yield from self.wait(me, "drain")
            else: yield from self.happened(me)
            while c.items:
                item = c.items.pop(0)
                if d is not None: yield from self.sleep(d, me)
                self.said.append(f"{name} {item}")
            me.around.pop()
            self.said.append(f"{name} done")
        elif kind in LEAVES: raise Leave(*s[:2])
        elif kind == "loop":
            for _ in range(s[1]):
                try: yield from self.block(s[2], env, me, [])
                except Leave as e:
                    if e.kind == "break": break
                    if e.kind != "continue": raise
        elif kind == "either":
            # The name is printed before what the block has at its end, such as a `defer`.
            yield from self.block([*s[4], ("say", s[1])], env, me, [])
        elif kind == "gives":
            _, _, first, (what, x), away, kept = s
            if first:
                yield from self.stmt(away[0], env, own, later, me)
                yield from self.block(away[1:], env, me, [])
            else:
                yield from self.block(kept, env, me, [])
                c, env[x] = env[x], None
                self.lose(what, c)
        elif kind == "defer": later.append(s[1:])
        elif kind == "spawn": yield from self.spawn(s, env, me)
        elif kind == "halves":
            env[s[2]] = env[s[3]] = env[s[1]]
            yield from self.block(s[4], env, me, [])
        elif kind in ("read", "read_all", "write", "finish"):
            got = yield from self.ask(me, {"read": self.read, "read_all": self.read_all, "write": self.write, "finish": self.finish}[kind](env[s[2]], *({"read": s[3:], "read_all": s[3:], "write": [b"0123456789abc" * s[3]] if s[3:] else []}.get(kind, []))))
            if isinstance(got, bytes):
                sum = 0
                for b in got: sum = (sum * 31 + b) % 1_000_003
                got = f"{len(got)} {sum}"
            self.said.append(f"{s[1]} {got}")
        elif kind in ("listen", "connect", "accept", "serve"):
            if kind in ("listen", "connect"): op, x = getattr(self, kind)(s[3]), s[2]
            else: op, x = (lambda waiting=self.listening[env[s[2]]]: (waiting.pop(0),) if waiting else None), s[3]
            new = yield from self.ask(me, op)
            self.said.append(f"{s[1]} {new if isinstance(new, str) else 'done'}")
            if isinstance(new, str): return
            # It is closed as by a `defer` at the start of the block.
            body = [("close", x), *s[-1]]
            if kind == "serve": yield from self.spawn(("spawn", s[4], [], body, []), {**env, x: new}, me)
            else: yield from self.block(body, {**env, x: new}, me, [])
        elif kind == "close": later.append((False, [("closes", s[1])]))
        elif kind == "closes":
            it = env[s[1]]
            if isinstance(it, End): it.close()
            else:
                for c in self.listening.pop(it): c.other.cut, c.other.unread, c.closed = True, b"", True
            yield from self.happened(me)
        elif kind == "nursery": yield from self.nursery(s, env, me)

    def sleep(self, d, me):
        self.begins(me)
        if d <= 0: yield from self.happened(me)
        else:
            self.alarm(self.clock + d, me, lambda: self.wake(me))
            yield from self.wait(me, "timer")

    def spawn(self, s, env, me):
        _, name, takes, body, gives = s
        n, outside = env[name], env
        task, env = Task(n, n.around + [n]), dict(env)
        gives = [x for x in gives if x[0] not in HALVES]
        for _, x in gives: outside[x] = None
        for x, of in takes:
            env[x] = env[of]
            env[x].senders += 1
        sized = n.free != float("inf")
        if not n.free:
            # No cancel ends this wait, since every task starts.
            yield from self.wait(me, n)
        else:
            n.free -= 1
            if sized: yield from self.happened(me)
        n.live += 1
        def life():
            error = None
            try: yield from self.block(body, env, task, [("tx", x) for x, _ in takes] + list(gives))
            except Leave as e: error = e.error if e.kind == "fail" else None
            if error: self.cancel(n, error)
            n.live -= 1
            task.ended = True
            # The place passes on to the `spawn` that waits for it.
            if n.owner.line is n: return self.wake(n.owner)
            n.free += 1
            if not n.live and n.joining: self.wake(n.owner, self.joined(n))
        task.steps = life()
        self.tasks.append(task)
        self.ready.append(task)
        if sized and self.called_back(me): raise Leave("cancel")

    def joined(self, n):
        """All has ended, and here it is settled how: a failure of its own goes before a cancel from outside."""
        self.alarms = [a for a in self.alarms if a[2] is not n]
        n.owner.around.pop()
        return "cancel" if not n.error and self.called_back(n.owner) else None

    def nursery(self, s, env, me):
        _, name, within, body, handler = s
        n, left = Nursery(me, name.size), None
        n.around = list(me.around)
        if within is not None: self.alarm(self.clock + max(within, 0), n, lambda: self.cancel(n, "timed_out"))
        me.around.append(n)
        try: yield from self.block(body, {**env, name: n}, me, [])
        except Leave as e:
            left = e
            if e.kind == "fail":
                self.cancel(n, e.error)
                left = None
        if n.live:
            n.joining = True
            yield from self.wait(me, "tasks")
        elif self.joined(n): raise Leave("cancel")
        else: yield from self.happened(me)
        if n.error:
            if handler is None: raise Leave("fail", n.error)
            self.said.append(f"{name} {n.error}")
            yield from self.block(handler, env, me, [])
        elif left: raise left
