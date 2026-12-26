//! Room for all that a loop pushes, asked for once in front of it.
//!
//! In front of a loop whose number of rounds is known, a list gets room for what every round is certain to push. If each
//! round pushes the same number, a flag says for the whole loop that no push has to look for room, and Clang makes a loop
//! without the look of it. The list is right after each push, so a trap or a caller finds what it always did.
//!
//! - **No more than before.** Every round pushes that many, so a list that grows as it goes ends up with at least as much
//!   room. Hence nothing here may end the loop early, and what is only pushed under a condition is not counted.
//! - **No trap.** Where there is no such room, the loop runs as it would have without asking, and traps where it always did.
//! - **Not in an isolate**, which has a limit. What early rounds need for a while may fit beside a list that has yet to
//!   grow, and not beside one that has all its room already.

use super::*;

/// How many times a round pushes to one list.
#[derive(Clone, Copy, Default)]
struct Count {
    least: usize,
    most: usize,
    /// The places in the program that this knows of.
    places: usize,
}

struct Pushes<'a> {
    list: &'a Ex,
    each: usize,
    /// Whether it is never more than that.
    exact: bool,
}

/// The local that a list is, or is a field of.
fn root(e: &Ex) -> Option<usize> {
    match &e.kind {
        ExKind::Local(i) => Some(*i),
        ExKind::Field(b, _) => root(b),
        _ => None,
    }
}

/// Whether both are plainly the same, with nothing done in between.
pub(super) fn same(a: &Ex, b: &Ex) -> bool {
    match (&a.kind, &b.kind) {
        (ExKind::Int(n), ExKind::Int(m)) => n == m,
        (ExKind::Convert(x), ExKind::Convert(y)) => a.ty == b.ty && same(x, y),
        (ExKind::Binary(op, a, b), ExKind::Binary(other, x, y)) => op == other && same(a, x) && same(b, y),
        (ExKind::Local(i), ExKind::Local(j)) => i == j,
        (ExKind::Field(a, i), ExKind::Field(b, j)) => i == j && same(a, b),
        _ => false,
    }
}

/// The list of a `push`.
fn pushed(e: &Ex) -> Option<&Ex> {
    match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if module == "vec" && name == "push" => Some(&args[0].1),
        _ => None,
    }
}

fn both(a: Count, b: Count) -> Count {
    Count { least: a.least + b.least, most: a.most + b.most, places: a.places + b.places }
}

fn either(a: Count, b: Count) -> Count {
    Count { least: a.least.min(b.least), most: a.most.max(b.most), places: a.places + b.places }
}

/// What running the block pushes to `list`, one statement after the other.
fn in_block(b: &Block, list: &Ex) -> Count {
    let done = b.stmts.iter().filter_map(|s| if let StKind::Do(e) = &s.kind { Some(e) } else { None });
    done.chain(b.value.as_deref()).map(|e| count(e, list)).fold(Count::default(), both)
}

fn count(e: &Ex, list: &Ex) -> Count {
    match &e.kind {
        ExKind::Block(b) => in_block(b, list),
        ExKind::If(_, then, other) => either(in_block(then, list), other.as_ref().map_or(Count::default(), |o| count(o, list))),
        ExKind::Match { arms, .. } => arms.iter().map(|a| count(&a.body, list)).reduce(either).unwrap_or_default(),
        _ if pushed(e).is_some_and(|l| same(l, list)) => Count { least: 1, most: 1, places: 1 },
        // One that hides further inside makes `places` too few.
        _ => Count::default(),
    }
}

/// Whether a round may be the last one, or not get to its end.
fn may_leave(body: &Block) -> bool {
    body.waits()
        || body.exprs().iter().any(|e| matches!(e.kind, ExKind::Break | ExKind::Continue | ExKind::Return(_) | ExKind::Fail(_) | ExKind::Try(_)))
        || body.statements().iter().any(|s| matches!(s.kind, StKind::Yield(_) | StKind::Defer { .. }))
}

/// The lists that `body` does nothing with but push to them. Locals have rising numbers, so those from `first` on are its own.
fn lists(body: &Block, first: usize) -> Vec<Pushes<'_>> {
    let all = body.exprs();
    let calls: Vec<&Ex> = all.iter().filter_map(|e| pushed(e)).collect();
    if calls.is_empty() || may_leave(body) {
        return vec![];
    }
    let mut found: Vec<Pushes> = vec![];
    for list in calls.iter().copied() {
        let Some(of) = root(list).filter(|i| *i < first) else { continue };
        let named = all.iter().filter(|e| matches!(e.kind, ExKind::Local(i) if i == of)).count();
        let captured = all.iter().any(|e| matches!(&e.kind, ExKind::Closure { captures, .. } if captures.iter().any(|c| c.1 == of)));
        if captured || found.iter().any(|p| same(p.list, list)) || named != calls.iter().filter(|l| root(l) == Some(of)).count() {
            continue;
        }
        let Count { least, most, places } = in_block(body, list);
        if least > 0 {
            found.push(Pushes { list, each: least, exact: least == most && places == calls.iter().filter(|l| same(l, list)).count() });
        }
    }
    found
}

impl<'a> Emit<'a> {
    /// Asks for the room, and lets each push know the flag. `rounds` is how many there will be, as C.
    pub(super) fn make_room(&mut self, body: &'a Block, first: usize, rounds: &str) {
        for Pushes { list, each, exact } in lists(body, first) {
            let ty = self.real(&list.ty);
            let (to, c) = (self.lent_whole(list, &ty), self.c(&ty));
            let ask = format!("{c}_ask({to}, {rounds}, {each})");
            if !exact {
                self.line(format!("{ask};"));
                continue;
            }
            let name = self.name("sure");
            let declared = self.declare("bool", &name);
            self.line(format!("{declared} = {ask};"));
            for e in body.exprs().into_iter().filter(|e| pushed(e).is_some_and(|l| same(l, list))) {
                self.sure.insert(e.at.start, name.clone());
            }
        }
    }
}
