"""Random programs with nurseries, and a small model of how they run, for `holes.py`.

The interpreter notices only what goes wrong in the turns it takes, so this says by itself what may go wrong. It knows the rules of `SPEC.md` for turns, cancellation
and cleanup, and none of the rules by which the checker refuses a program. It runs a program many times, with other turns
and cancelled at other places, and stops at the first of these:

- a variable is used after it was moved or after its block has ended, or its block ends while a task still refers to it
- it is changed while something else refers to it, or used while something else may change it
- a value that must be used up is still there when its variable ends
- an `errdefer` uses up a variable that was moved before it
"""
import random

from turns import PLACES, Sized, opens

LIBRARY = """import clock

type tok = linear struct { n: i64 }
type bad = enum { bad }

fn eat(x: move string) needs {} { }
fn look(x: string) needs {} { _ = len(x) }
fn hold(x: string) -> string from x needs {} { x }
fn hold_mut(x: mut string) -> mut string from x needs {} { mut x }
fn end(t: move tok) needs {} {
    let tok(n) = move t
    _ = n
}
fn look_tok(t: tok) needs {} { _ = t.n }
fn poke(t: mut tok) needs {} { t.n += 1 }

"""
# What is done to a variable, and how it is written for each kind of variable.
USES = {
    "read": {"text": "look({x})", "tok": "look_tok({x})"},
    "mut": {"text": 'append(mut {x}, "+")', "tok": "poke(mut {x})"},
    "move": {"text": "eat(move {x})", "tok": "end(move {x})"},
}
# How a function or a task may be left.
ALWAYS = ("fail", "return")
MAKES = {"text": 'copy "ab"', "tok": "tok(n: 1)"}


def children(s):
    """The blocks directly inside a statement."""
    return {"if": s[1:], "loop": s[1:], "defer": s[2:], "with": s[4:], "nursery": [b for b in s[3:] if b is not None], "spawn": s[3:]}.get(s[0], ())


def used(block):
    """The variables from outside that a block uses, each with the most that it does to them."""
    order, out, own = ["read", "mut", "move"], {}, set()
    def note(x, how):
        out[x] = max(out.get(x, "read"), how, key=order.index)
    for s in block:
        if s[0] == "use": note(s[2], s[1])
        if s[0] == "new": own.add(s[1])
        if s[0] == "with":
            own.add(s[2]); note(s[3], "mut" if s[1] else "read")
        inner = {}
        for b in children(s):
            for x, how in used(b).items():
                inner[x] = max(inner.get(x, "read"), how, key=order.index)
        for x, how in inner.items():
            # A task that takes something along leaves nothing here, whatever it does with it.
            note(x, s[2].get(x, "read") if s[0] == "spawn" else how)
    return {x: how for x, how in out.items() if x not in own}


def taken(block):
    """The variables from outside that a block uses up."""
    return [x for x, how in used(block).items() if how == "move"]


def fails(block, name=None):
    """Whether this may end in a failure, or with `name`, whether it starts a task of that nursery that may."""
    for s in block:
        if s[0] == "fail" and name is None: return True
        if s[0] == "nursery":
            if name is None and s[4] is None and can_fail(s): return True
            if name is None and s[4] is not None and fails(s[4]): return True
            if name and any(fails(b, name) for b in s[3:] if b is not None): return True
        elif s[0] == "spawn":
            if name == s[1] and fails(s[3]): return True
        elif any(fails(b, name) for b in children(s)): return True
    return False


def can_fail(s):
    _, name, within, body, _ = s
    return within or fails(body) or fails(body, name)


class Program:
    def __init__(self, seed):
        self.r, self.count = random.Random(seed), 0
        self.params = [(self.name("p"), kind, mode) for kind, mode in self.r.sample([("text", "mut "), ("text", "move "), ("tok", "move "), ("tok", "mut ")], self.r.randrange(1, 3))]
        seen = [(x, kind, mode == "move ") for x, kind, mode in self.params]
        shielded = self.r.random() < 0.25
        body = self.nursery(seen, 5, () if shielded else ALWAYS, 0)
        if shielded:
            # Only the nursery itself cancels anything in there.
            body = ("defer", False, [body if body[4] is not None or not can_fail(body) else (*body[:4], [])])
        around = self.block(seen, 2, [], ALWAYS, 1)
        self.body = around + [body] + self.block(seen, 2, [], ALWAYS, 1) + self.ends([(x, k, o) for x, k, o in seen if o])
        self.lines = []
        self.write(self.body, 1)
        written = ", ".join(f"{x}: {mode}{'string' if kind == 'text' else 'tok'}" for x, kind, mode in self.params)
        self.text = LIBRARY + f"fn go({written}{', ' if written else ''}b: bool) fails bad | timed_out needs {{ suspend, io.clock, alloc }} {{\n" + "\n".join(self.lines) + "\n}\n" + self.main()

    def main(self):
        """Calls it on both its paths, with values that are fresh."""
        makes = [f"        var {x} = {MAKES[kind]}" for x, kind, _ in self.params]
        args = ", ".join([f"{mode}{x}" for x, _, mode in self.params] + ["i == 0"])
        ends = [f"        end(move {x})" for x, kind, mode in self.params if kind == "tok" and mode == "mut "]
        return "\n".join(["\nfn main() needs { suspend, io, alloc } {", "    for i in 0..2 {", *makes, f"        await go({args}) catch _ {{ }}", *ends, "    }", "}\n"])

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    # ---- making one up

    def ends(self, own):
        """Uses up what must be used up, unless a deferred statement did."""
        return [("use", "move", x) for x, kind, _ in own if kind == "tok" and self.r.random() < 0.9]

    def nursery(self, seen, size, ways, depth):
        name = Sized(self.name("n"), self.r.choice(PLACES))
        body = self.block(seen, size, [name], {*ways, "fail"}, depth + 1)
        for _ in range(self.r.randrange(1, 3)):
            body.insert(self.r.randrange(len(body) + 1) if self.r.random() < 0.3 else 0, self.spawn(seen, name, depth))
        s = ("nursery", name, self.r.random() < 0.25, body, None)
        if can_fail(s) and self.r.random() < 0.6:
            s = (*s[:4], self.block(seen, 1, [], ways, depth + 2))
        return s

    def spawn(self, seen, name, depth):
        body = self.block(seen, 3, [], ALWAYS, depth + 2)
        takes = {}
        for x, how in used(body).items():
            kind, owned = next((k, o) for y, k, o in seen if y == x)
            may = {"read": ["read", "read", "move"], "mut": ["mut", "mut", "move"], "move": ["move"]}[how]
            takes[x] = self.r.choice(may) if owned or how == "move" else how
            if takes[x] == "move" and kind == "tok" and how != "move":
                body = body + [("use", "move", x)]
        return ("spawn", name, takes, body)

    def block(self, seen, size, open, ways, depth, deferred=False):
        """`ways` are those in which it may be left early, and `deferred` is for a deferred statement."""
        seen, own, out = list(seen), [], []
        for _ in range(self.r.randrange(size + 1)):
            kind = self.r.choices(["use", "new", "pause", "if", "loop", "with", "defer", "nursery", "spawn", "leave"], [8, 3, 5, 2, 3, 2, 2 * (not deferred), (4 if deferred else 2) * (depth < 4), 4 * bool(open), 1 * (depth > 1 and bool(ways))])[0]
            small = (size + 1) // 2
            if kind == "use" and seen:
                # What was made last is the most likely to be gone too early.
                x, what, owned = self.r.choice(self.r.choice([seen, seen[-2:]]))
                how = self.r.choices(["read", "mut", "move"], [5, 4, 2 * owned])[0]
                if how == "move":
                    seen = [v for v in seen if v[0] != x]
                    own = [v for v in own if v[0] != x]
                out.append(("use", how, x))
            elif kind == "new":
                v = (self.name("x"), self.r.choice(["text", "text", "tok"]), True)
                out.append(("new", v[0], v[1]))
                if v[1] == "tok" and self.r.random() < 0.6 and not deferred:
                    out.append(("defer", False, [("use", "move", v[0])]))
                    v = (v[0], v[1], False)
                else:
                    own.append(v)
                seen.append(v)
            elif kind == "pause":
                out.append(("pause",))
            elif kind == "if":
                out.append(("if", self.block(seen, small, open, ways, depth, deferred), self.block(seen, small, open, ways, depth, deferred)))
            elif kind == "loop" and depth < 4:
                out.append(("loop", self.block(seen, small + 1, open, {*ways, "break", "continue"}, depth, deferred)))
            elif kind == "with" and (of := [v for v in seen if v[1] == "text"]):
                mutable, r = self.r.random() < 0.5, self.name("r")
                out.append(("with", mutable, r, self.r.choice(of)[0], self.block(seen + [(r, "text", False)], small, open, ways, depth, deferred)))
            elif kind == "defer":
                out.append(("defer", self.r.random() < 0.3, self.block(seen, 3, [], (), 3, True)))
            elif kind == "nursery":
                s = self.nursery(seen, small + 1, ways, depth)
                # A deferred statement may not fail.
                out.append(s if not deferred or s[4] is not None or not can_fail(s) else (*s[:4], []))
            elif kind == "spawn":
                out.append(self.spawn(seen, self.r.choice(open), depth))
            elif kind == "leave":
                out.append((self.r.choice(sorted(ways)),))
                return out
        return out + self.ends(own)

    # ---- writing it down

    def write(self, block, depth):
        pad = "    " * depth
        put = lambda text: self.lines.append(pad + text)
        if not hasattr(self, "kinds"):
            self.kinds = {x: kind for x, kind, _ in self.params}
        for s in block:
            if s[0] == "use": put(USES[s[1]][self.kinds[s[2]]].format(x=s[2]))
            elif s[0] == "new":
                self.kinds[s[1]] = s[2]
                put(f"var {s[1]} = {MAKES[s[2]]}")
            elif s[0] == "pause": put("await clock.sleep(ms(1))")
            elif s[0] in ("return", "break", "continue"): put(s[0])
            elif s[0] == "fail": put("fail bad")
            elif s[0] == "if":
                put("if b {"); self.write(s[1], depth + 1); put("} else {"); self.write(s[2], depth + 1); put("}")
            elif s[0] == "loop":
                put(f"for {self.name('i')} in 0..2 {{"); self.write(s[1], depth + 1); put("}")
            elif s[0] == "with":
                self.kinds[s[2]] = "text"
                put(f"with mut {s[2]} = hold_mut(mut {s[3]}) {{" if s[1] else f"with {s[2]} = hold({s[3]}) {{"); self.write(s[4], depth + 1); put("}")
            elif s[0] == "defer":
                put(f"{'errdefer' if s[1] else 'defer'} {{"); self.write(s[2], depth + 1); put("}")
            elif s[0] == "spawn":
                takes = ", ".join(f"{how} {x}" for x, how in s[2].items() if how != "read")
                put(f"{opens(s[1])[1]}fn{f'[{takes}]' if takes else ''}() {{"); self.write(s[3], depth + 1); put("})")
            elif s[0] == "nursery":
                _, name, within, body, handler = s
                put(f"{'try ' if can_fail(s) and handler is None else ''}await {opens(name)[0]}{' within ms(1)' if within else ''} {{")
                self.write(body, depth + 1)
                if handler is None: put("}")
                else:
                    put(f"}} catch {self.name('e') if handler else '_'} {{"); self.write(handler, depth + 1); put("}")

    def broken(self, runs):
        """What goes wrong in one of so many runs, if anything does."""
        for seed in range(runs):
            try:
                Run(self, random.Random(seed)).all()
            except Wrong as e:
                return f"run {seed}: {e}"


# ---- the model

class Wrong(Exception):
    pass


class Leave(Exception):
    """A block is left early: `kind` says how, and `by` which nursery cancelled it."""
    def __init__(self, kind, by=None):
        self.kind, self.by = kind, by


class Cell:
    def __init__(self, name, kind):
        self.name, self.kind, self.state = name, kind, "live"
        # Who refers to it, and whether to change it.
        self.held = []


class Nursery:
    """Also stands for the whole program, which can only be cancelled."""
    def __init__(self, can_fail=False, within=False, size=None):
        self.live, self.can_fail, self.within, self.cancelled, self.size = 0, can_fail, within, False, size


class Task:
    def __init__(self, parent):
        self.parent = parent

    def within(self, other):
        return self is other or self.parent is not None and self.parent.within(other)


class Run:
    def __init__(self, program, r):
        self.p, self.r = program, r
        self.ready, self.timed, self.root = [], [], Nursery()

    def all(self):
        me = Task(None)
        env = {x: (Cell(x, kind), True) for x, kind, _ in self.p.params}
        own = [env[x][0] for x, _, mode in self.p.params if mode == "move "]
        def main():
            try:
                yield from self.block(self.p.body, env, me, [self.root], own)
            except Leave:
                pass
        self.ready.append(main())
        stop = self.r.random() < 0.4
        for _ in range(400):
            if not self.ready: return
            if stop and self.r.random() < 0.1: self.root.cancelled = True
            for n in self.timed:
                if self.r.random() < 0.1: n.cancelled = True
            turn = self.r.choice(self.ready)
            if next(turn, self) is self: self.ready.remove(turn)

    def pause(self, scopes):
        yield
        self.look(scopes)

    def look(self, scopes):
        for n in scopes:
            if n.cancelled: raise Leave("cancel", n)

    def touch(self, env, x, how, me):
        cell, may = env[x]
        if cell.state != "live": raise Wrong(f"`{x}` is used after it was {cell.state}")
        if how != "read" and not may: raise Wrong(f"`{x}` is changed by what may only read it")
        for holder, changes in cell.held:
            if not (isinstance(holder, Task) and me.within(holder)) and (changes or how != "read"):
                raise Wrong(f"`{x}` is used while something else refers to it")
        if how == "move": cell.state = "moved"
        return cell

    def block(self, stmts, env, me, scopes, own=()):
        env, own, later, left = dict(env), list(own), [], None
        try:
            for s in stmts: yield from self.stmt(s, env, own, later, me, scopes)
        except Leave as e:
            left = e
        for on_error, body in reversed(later):
            if on_error:
                if left is None or left.kind not in ("fail", "cancel") or any(env[x][0].state == "moved" for x in taken(body)): continue
            # Nothing outside cancels it.
            yield from self.block(body, env, me, [])
        for cell in own:
            if cell.state == "live" and cell.kind == "tok": raise Wrong(f"`{cell.name}` was never used up")
            if cell.state == "live" and cell.held: raise Wrong(f"`{cell.name}` ends while a task refers to it")
            if cell.state == "live": cell.state = "over"
        if left: raise left

    def stmt(self, s, env, own, later, me, scopes):
        kind = s[0]
        if kind == "use": self.touch(env, s[2], s[1], me)
        elif kind == "new":
            env[s[1]] = (Cell(s[1], s[2]), True)
            own.append(env[s[1]][0])
        elif kind == "pause": yield from self.pause(scopes)
        elif kind in ("return", "fail", "break", "continue"): raise Leave(kind)
        elif kind == "if": yield from self.block(self.r.choice(s[1:]), env, me, scopes)
        elif kind == "loop":
            for _ in range(2):
                try:
                    yield from self.block(s[1], env, me, scopes)
                except Leave as e:
                    if e.kind == "break": break
                    if e.kind != "continue": raise
        elif kind == "with":
            _, mutable, r, x, body = s
            cell, view = self.touch(env, x, "mut" if mutable else "read", me), Cell(r, "text")
            held = (view, mutable)
            cell.held.append(held)
            try:
                yield from self.block(body, {**env, r: (view, mutable)}, me, scopes, [view])
            finally:
                cell.held.remove(held)
        elif kind == "defer":
            for x in taken(s[2]) if s[1] else ():
                # Only a move that comes later switches it off.
                if env[x][0].state != "live": raise Wrong(f"an `errdefer` uses up `{x}`, which was {env[x][0].state} before it")
            later.append(s[1:])
        elif kind == "spawn": yield from self.spawn(s, env, me)
        elif kind == "nursery": yield from self.nursery(s, env, me, scopes)

    def spawn(self, s, env, me):
        _, name, takes, body = s
        nursery, scopes = env[name]
        task, mine, own = Task(me), {n: v for n, v in env.items() if isinstance(v[0], Nursery)}, []
        for x, how in takes.items():
            cell = self.touch(env, x, how, me)
            if how == "move":
                cell = Cell(x, cell.kind)
                own.append(cell)
            else:
                cell.held.append((task, how == "mut"))
            mine[x] = (cell, how != "read")
        # It waits for a place whether or not it is cancelled, and only then notices a cancel.
        while nursery.size and nursery.live >= nursery.size: yield
        nursery.live += 1
        def life():
            try:
                yield from self.block(body, mine, task, scopes, own)
            except Leave as e:
                if e.kind == "fail": nursery.cancelled = True
            for x, how in takes.items():
                if how != "move": env[x][0].held.remove((task, how == "mut"))
            nursery.live -= 1
        self.ready.append(life())
        if nursery.size: yield from self.pause(env[name][1])

    def nursery(self, s, env, me, scopes):
        _, name, within, body, handler = s
        n = Nursery(can_fail(s), within, name.size)
        if within: self.timed.append(n)
        left = None
        try:
            yield from self.block(body, {**env, name: (n, scopes + [n])}, me, scopes + [n])
        except Leave as e:
            left = e
            if e.kind == "fail": n.cancelled = True
        while n.live: yield
        if within: self.timed.remove(n)
        # When several things happened, any of them may count.
        ends = [Leave("cancel", o) for o in scopes if o.cancelled] + [Leave("fail")] * n.cancelled
        if left and (left.kind not in ("cancel", "fail") or left.by not in (n, None)): ends.append(left)
        if not ends: return
        end = self.r.choice(ends)
        if end.kind != "fail" or handler is None: raise end
        yield from self.block(handler, env, me, scopes)
