//! A first try at a simple loop, with its checks in front of it or gathered, so that Clang can make vector code of it.
//!
//! It holds the same loop twice. The quick one comes first and may only do what is listed here: read and write numbers in
//! lists and variables, and choose between them. When it cannot show that a run of iterations traps nowhere, that run
//! has not happened as far as the program can tell, and the loop with every check goes on from its start. So a trap is
//! the same one, at the same place.
//!
//! - **Indexes** are sums and products of the loop's number and of things the loop leaves alone, with the number in one
//!   factor of a product at most. Such a value only rises or only falls, and so does each part of it. What neither
//!   overflows nor leaves the list in the first and in the last iteration does so in none between them.
//! - **`while i < end { …; i += step }`** is such a loop as well, over every `step`th number, if `step` is above zero when it
//!   begins and the last number has room for one more step.
//! - **Counters** are `i64` and only have small numbers added. Within 2^62 of zero before a block of 1,024 iterations,
//!   they cannot overflow in it. Where nobody knows whether a number is small, the flag says for the whole block whether
//!   all were. A counter that has something else added may be wrong until then, like any sum below.
//! - **Other sums** wrap, and one flag says for the whole block whether any did. Then the block runs again. That finds
//!   what the first run found, because the variables are written back only after a good block, and a list that is read as
//!   well as written gets its old elements back. `mut` overlaps nothing, so lists of two names are two lists. A wrapped value
//!   never chooses an address, nor a branch, as SPEC.md has it; no test can tell the latter, since the block runs again.
//! - **Old elements** are copied in front of a block, where the only such list is written at one index, which goes up by one.
//!   Then those of a block lie side by side, and are no more than it has iterations.
//! - **Lists that are apart** may come out of one, as the halves of `split` do, and Clang cannot see that. It believes
//!   `restrict` at the parameters of a function alone, so a loop that writes lists and nothing else is one of its own.
//!   Two texts in C are never one list there, if the loop writes it. Each list is a variable from outside of the loop, or a
//!   field of one. In one variable they differ by a field, and fields are disjoint. A second variable would have to refer
//!   into the first, or both into a third. The hold rule then refuses the write, or to name the other one (`E0312`).
//!   Only one receiver gives several places of one list to change: `split`, whose halves do not meet, and `pair`, which
//!   traps for one element twice. Lists that are only read may overlap, and have no `restrict`.

use super::expr::{fraction, literal};
use super::*;

/// How many iterations go between two looks at the flag.
const BLOCK: i128 = 1024;
/// Fewer iterations than this are not worth a copy of what they change.
const FEW: i128 = 16;
/// What is small, where only the program can tell: four of these in each iteration still leave a counter room.
const SMALL: i128 = 1 << 50;

/// What becomes of a variable from outside of the loop.
#[derive(Clone, Copy, PartialEq)]
enum Fate {
    /// At most so much is added in an iteration, one way or the other, or the flag is raised if it is not `sure`.
    Counter { by: i128, sure: bool },
    /// Something else is put into it.
    Set,
}

/// A loop, as far as it matters here.
#[derive(Clone, Copy)]
pub(super) struct Turn<'a, 'c> {
    pub at: Span,
    /// The local that is the element or the number.
    pub bind: usize,
    /// The one that is the number of an element.
    pub place: Option<usize>,
    /// The list that it goes over, and where its elements are.
    pub list: Option<(&'a Ex, &'c str)>,
    /// The list whose length its numbers stay under, from 0 on.
    pub under: Option<&'a Ex>,
    pub numbers: Numbers<'a, 'c>,
    pub body: &'a Block,
}

#[derive(Clone, Copy)]
pub(super) enum Numbers<'a, 'c> {
    /// One after the other, in the new variable `i`.
    All { i: &'c str, from: &'c str, end: &'c str },
    /// While the local is below `end`, or `with` it, and the last statement of the body adds `step` to it.
    While { end: &'a Ex, with: bool, step: &'a Ex },
}

/// Elements that a loop writes.
#[derive(Clone, PartialEq)]
struct Write {
    /// The local that holds the list, or is what it is in.
    root: usize,
    data: String,
    /// The index, as `quick_ends` has it, and whether it goes up by one from one iteration to the next.
    index: String,
    next: bool,
}

struct Quick<'a> {
    /// The loop's number, when it has one, and the list whose length it stays under.
    index: Option<usize>,
    under: Option<&'a Ex>,
    /// What the names inside stand for in C.
    names: HashMap<usize, String>,
    /// Those that never change, by what they were made of.
    lets: HashMap<usize, &'a Ex>,
    outside: Vec<(usize, Fate)>,
    /// What the loop leaves alone, read once in front of it: each with its name and its type, where the elements of a list
    /// are behind a `*`.
    kept: Vec<(String, String, String)>,
    /// What must hold in the first iteration and in the last one, with `NUMBER` for the loop's number.
    ends: Vec<String>,
    /// Locals that hold, or are in, a list that is read.
    read: HashSet<usize>,
    writes: Vec<Write>,
    /// Locals inside that may hold a wrapped value.
    wrapped: HashSet<usize>,
    /// Whether what was written last may have wrapped.
    wraps: bool,
    flag: bool,
}

const NUMBER: &str = "@";

/// The most that adding `e` changes a number by, when that is easy to see.
fn reach_of(e: &Ex) -> Option<i128> {
    match &e.kind {
        ExKind::Int(n) => Some(n.abs()),
        ExKind::Convert(a) => int_range(&a.ty).map(|(lo, hi)| hi.max(-lo)),
        _ => None,
    }
}

/// The local that a place without an index starts at.
fn root(e: &Ex) -> Option<usize> {
    match &e.kind {
        ExKind::Local(i) => Some(*i),
        ExKind::Field(b, _) => root(b),
        _ => None,
    }
}

impl Quick<'_> {
    /// Whether `e` is a place that the loop has not made itself.
    fn around(&self, e: &Ex) -> Option<()> {
        root(e).filter(|i| !self.names.contains_key(i)).map(|_| ())
    }

    /// Whether an index goes up by one when the loop's number does.
    fn next(&self, k: &Ex) -> bool {
        match &k.kind {
            ExKind::Local(i) => self.index == Some(*i) || self.lets.get(i).is_some_and(|e| self.next(e)),
            ExKind::Binary(BinOp::Add, a, b) => self.next(a) != self.next(b) && (self.next(a) || self.still(a)) && (self.next(b) || self.still(b)),
            ExKind::Binary(BinOp::Sub, a, b) => self.next(a) && self.still(b),
            _ => false,
        }
    }

    /// Whether the loop's number is not in it.
    fn still(&self, k: &Ex) -> bool {
        match &k.kind {
            ExKind::Local(i) => self.index != Some(*i) && self.lets.get(i).is_none_or(|e| self.still(e)),
            ExKind::Binary(_, a, b) => self.still(a) && self.still(b),
            _ => true,
        }
    }

    fn need(&mut self, end: String) {
        if !self.ends.contains(&end) {
            self.ends.push(end);
        }
    }
}

impl<'a> Emit<'a> {
    /// The quick version of a loop, and the name of what its numbers stay under. They go on where the loop with every check
    /// has to. `None` when there is none or it would gain nothing.
    pub(super) fn quick(&mut self, turn: Turn<'a, '_>) -> Option<(String, String)> {
        let Turn { bind, list, .. } = turn;
        let (step, stmts) = match (turn.numbers, turn.body.stmts.split_last()) {
            (Numbers::While { .. }, Some((step, stmts))) => (Some(step), stmts),
            (Numbers::While { .. }, None) | (Numbers::All { .. }, _) => (None, &turn.body.stmts[..]),
        };
        if self.clause || self.state.dead || !self.is_simple(&self.local_type(bind)) || self.locals[bind].origin == (Origin::Ref { mutable: true }) {
            return None;
        }
        let mut q = Quick {
            index: if list.is_none() { Some(bind) } else { turn.place }, under: turn.under, names: HashMap::new(), lets: HashMap::new(), outside: self.fates(turn.body, step)?, kept: vec![],
            ends: vec![], read: HashSet::new(), writes: vec![], wrapped: HashSet::new(), wraps: false, flag: false,
        };
        if q.outside.iter().any(|o| o.0 == bind) {
            return None;
        }
        let number = self.name("n");
        let element = self.c(&self.local_type(bind));
        let of = list.map(|(_, data)| self.keep_one(data, "data", format!("{element} *"), &mut q));
        q.names.insert(bind, of.map_or(number.clone(), |data| format!("{data}[{number}]")));
        q.names.extend(turn.place.map(|i| (i, number.clone())));
        q.read.extend(list.and_then(|l| root(l.0)));
        for (local, _) in &q.outside {
            let name = self.name(&self.locals[*local].name);
            q.names.insert(*local, name);
        }
        q.wrapped.extend(q.outside.iter().filter(|o| matches!(o.1, Fate::Counter { sure: false, .. })).map(|o| o.0));
        let (done, code) = self.nested(|cx| cx.quick_all(stmts, turn.body.value.as_deref(), &mut q));
        done?;
        let counts = q.outside.iter().any(|o| matches!(o.1, Fate::Counter { .. }));
        if q.ends.is_empty() && !q.flag && !counts {
            return None;
        }
        // What a block that runs again would find changed.
        let undo = match q.writes.iter().find(|w| q.flag && q.read.contains(&w.root)) {
            Some(w) => {
                let one_by_one = match turn.numbers {
                    Numbers::All { .. } => true,
                    Numbers::While { step, .. } => matches!(step.kind, ExKind::Int(1)),
                };
                if !w.next || !one_by_one || q.writes.iter().any(|v| v != w && q.read.contains(&v.root)) {
                    return None;
                }
                Some(w.clone())
            }
            None => None,
        };
        // Each way to begin declares `sure`, the last number of all, and what comes after it.
        let (mut out, i, last, stop_all, next, after) = match turn.numbers {
            Numbers::All { i, from, end } => {
                let last = self.name("end");
                let out = format!("int64_t {i} = {from}, {last} = {end};\nif ({i} < {last}) {{\nbool sure = true;\n");
                (out, i.to_string(), format!("({last} - 1)"), last.clone(), format!("{number}++"), "}\n".to_string())
            }
            Numbers::While { end, with, step } => {
                let (end, by) = (self.quick_ends(end, &q)?, self.quick_ends(step, &q)?);
                if end.contains(NUMBER) || by.contains(NUMBER) {
                    return None;
                }
                let end = if with { format!("sure_add({end}, 1, &sure)") } else { end };
                let (i, last, place) = (self.name("i"), self.name("last"), self.local(bind));
                // What the loop would add after its last iteration has to fit as well.
                let out = format!(
                    "{{\nbool sure = true;\nconst int64_t end = {end}, by = {by};\nint64_t {i} = {place};\nif (sure && by > 0 && {i} < end) {{\n\
                     const int64_t {last} = (int64_t)((uint64_t){i} + ((uint64_t)end - 1 - (uint64_t){i}) / (uint64_t)by * (uint64_t)by), stop_all = sure_add({last}, by, &sure);\n"
                );
                (out, i.clone(), last, "stop_all".into(), format!("{number} += by"), format!("{place} = {i};\n}}\n}}\n"))
            }
        };
        for at in [&i, &last] {
            out.extend(q.ends.iter().map(|e| format!("{};\n", e.replace(NUMBER, at))));
        }
        out.extend(q.kept.iter().map(|(value, name, _)| format!("__typeof__({value}) {name} = {value};\n")));
        // Without anything to look at in between, all of it is one block.
        let stop = match turn.numbers {
            _ if !q.flag && !counts && !self.writer.looks => stop_all.clone(),
            Numbers::All { .. } => format!("(uint64_t){stop_all} - (uint64_t){i} > {BLOCK} ? {i} + {BLOCK} : {stop_all}"),
            // So many steps need not fit in `int64_t`, though where they end does.
            Numbers::While { .. } => format!("((uint64_t){last} - (uint64_t){i}) / (uint64_t)by >= {BLOCK} ? (int64_t)((uint64_t){i} + {BLOCK} * (uint64_t)by) : {stop_all}"),
        };
        let look = self.look("WAVE_LOOK", turn.at);
        if undo.is_some() {
            out += &format!("if ((uint64_t){stop_all} - (uint64_t){i} < {FEW}) sure = false;\n");
        }
        out += &format!("while (sure && {i} <= {last}) {{\nconst int64_t stop = {stop};\n{look}bool wrapped = false;\nuint64_t bits = 0;\n");
        let mut back = String::new();
        for (local, fate) in &q.outside {
            let (ty, name, place) = (self.local_type(*local), &q.names[local], self.local(*local));
            out += &format!("{} {name} = {place};\n", self.c(&ty));
            if let Fate::Counter { .. } = fate {
                out += &format!("if (!sure_room({name})) break;\n");
            }
            back += &format!("{place} = {name};\n");
        }
        let mut again = String::new();
        if let Some(Write { data, index, .. }) = undo {
            let (first, old) = (self.name("first"), self.name("old"));
            out += &format!("const int64_t {first} = {};\nvoid *const {old} = wave_old;\nmemcpy({old}, {data} + {first}, (size_t)(stop - {i}) * sizeof *{data});\n", index.replace(NUMBER, &i));
            again = format!("memcpy({data} + {first}, {old}, (size_t)(stop - {i}) * sizeof *{data});\n");
        }
        let ((), mut code) = self.nested(|cx| cx.looped(cx.marked(mark(turn.at)), &format!("for (int64_t {number} = {i}; {number} < stop; {next}) "), code));
        if !q.flag && q.outside.is_empty() && !q.writes.is_empty() && q.kept.iter().filter(|k| k.2.ends_with('*')).count() > 1 {
            code = self.apart(&q, &i, matches!(turn.numbers, Numbers::While { .. }), &code);
        }
        Some((out + &format!("{code}if (wrapped || !SURE_SMALL(bits)) {{\n{again}break;\n}}\n{back}{i} = stop;\n}}\n{after}"), stop_all))
    }

    /// The call of a function that is this loop. Whatever it writes overlaps nothing else there.
    fn apart(&mut self, q: &Quick, i: &str, by: bool, code: &str) -> String {
        let written = |name: &str| if q.writes.iter().any(|w| w.data == name) { "restrict " } else { "" };
        let mut takes: Vec<(String, &str)> = q.kept.iter().map(|(_, name, ty)| (format!("{ty} {}{name}", written(name)), &**name)).collect();
        takes.extend([i, "stop"].into_iter().chain(by.then_some("by")).map(|n| (format!("int64_t {n}"), n)));
        let (takes, gives): (Vec<_>, Vec<_>) = takes.into_iter().unzip();
        // Lists that are apart have different first elements, as far as this can be looked at.
        let lists: Vec<&str> = q.kept.iter().filter(|k| k.2.ends_with('*')).map(|k| &*k.1).collect();
        let apart: String = lists.iter().filter(|a| !written(a).is_empty()).flat_map(|a| lists.iter().filter(move |b| *b != a).map(move |b| format!("wave_apart({a}, 1, {b}, 1);\n"))).collect();
        let text = format!("({}) {{\n{apart}{code}}}\n", takes.join(", "));
        let name = known("apart", &text);
        if self.instances.insert(text.clone(), name.clone()).is_none() {
            self.item(Part::Methods, &name, format!("static INLINE inline void {name}{text}"));
        }
        format!("{name}({});\n", gives.join(", "))
    }

    /// The quick version of `while i < end { …; i += step }`, where nothing else in the loop changes any of the three.
    pub(super) fn quick_while(&mut self, cond: &'a Ex, body: &'a Block) -> Option<String> {
        let ExKind::Binary(op @ (BinOp::Lt | BinOp::Le), number, end) = &cond.kind else { return None };
        let St { kind: StKind::Assign(Some(BinOp::Add), to, step), .. } = body.stmts.last()? else { return None };
        let (ExKind::Local(bind), ExKind::Local(to)) = (&number.kind, &to.kind) else { return None };
        if bind != to || body.value.is_some() || !self.local_type(*bind).is("i64") {
            return None;
        }
        self.quick(Turn { at: cond.at, bind: *bind, place: None, list: None, under: None, numbers: Numbers::While { end, with: *op == BinOp::Le, step }, body }).map(|q| q.0)
    }

    /// What the body does to the variables around it, apart from its `step`, or `None` when that is not simple.
    fn fates(&mut self, body: &Block, step: Option<&St>) -> Option<Vec<(usize, Fate)>> {
        let mut all = body.statements();
        all.retain(|s| !step.is_some_and(|step| std::ptr::eq(*s, step)));
        let inside: HashSet<usize> = all.iter().filter_map(|s| if let StKind::Let(i, _) = s.kind { Some(i) } else { None }).collect();
        let mut out: Vec<(usize, Fate)> = vec![];
        for s in all {
            let StKind::Assign(op, Ex { kind: ExKind::Local(i), .. }, value) = &s.kind else { continue };
            if inside.contains(i) {
                continue;
            }
            let ty = self.local_type(*i);
            let fate = match op {
                Some(BinOp::Add | BinOp::Sub) if ty.is("i64") => reach_of(value).map_or(Fate::Counter { by: SMALL, sure: false }, |by| Fate::Counter { by, sure: true }),
                _ if is_float(&ty) => Fate::Set,
                Some(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) => return None,
                _ if int_range(&ty).is_some() || ty.is("bool") => Fate::Set,
                _ => return None,
            };
            match out.iter_mut().find(|o| o.0 == *i) {
                None => out.push((*i, fate)),
                Some((_, all)) => *all = match (*all, fate) {
                    (Fate::Counter { by: a, sure: x }, Fate::Counter { by: b, sure: y }) => Fate::Counter { by: a + b, sure: x && y },
                    (Fate::Set, Fate::Set) => Fate::Set,
                    (Fate::Counter { .. }, Fate::Set) | (Fate::Set, Fate::Counter { .. }) => return None,
                },
            }
        }
        out.iter().all(|o| if let Fate::Counter { by, .. } = o.1 { by * BLOCK <= 1 << 62 } else { true }).then_some(out)
    }

    fn quick_block(&mut self, b: &'a Block, q: &mut Quick<'a>) -> Option<()> {
        self.quick_all(&b.stmts, b.value.as_deref(), q)
    }

    fn quick_all(&mut self, stmts: &'a [St], value: Option<&'a Ex>, q: &mut Quick<'a>) -> Option<()> {
        for s in stmts {
            match &s.kind {
                StKind::Let(i, e) => {
                    let ty = self.local_type(*i);
                    if !self.is_simple(&ty) {
                        return None;
                    }
                    let (v, wraps) = self.quick_value(e, q)?;
                    let name = self.name(&self.locals[*i].name);
                    let c = self.c(&ty);
                    self.line(format!("{c} {name} = {v};"));
                    if wraps {
                        q.wrapped.insert(*i);
                    }
                    if let Origin::Owned { mutable: true } = self.locals[*i].origin {} else {
                        q.lets.insert(*i, e);
                    }
                    q.names.insert(*i, name);
                }
                StKind::Assign(op, to, value) => {
                    let ty = self.real(&to.ty);
                    if !self.is_simple(&ty) {
                        return None;
                    }
                    let (place, counts) = match &to.kind {
                        ExKind::Local(i) => (q.names[i].clone(), q.outside.iter().any(|o| o.0 == *i && o.1 != Fate::Set)),
                        ExKind::Index(list, k) => {
                            if op.is_some() {
                                q.read.insert(root(list)?);
                            }
                            let (place, data) = self.quick_element(list, k, &ty, q)?;
                            let write = Write { root: root(list)?, data, index: self.quick_ends(k, q)?, next: q.next(k) };
                            q.writes.push(write);
                            (place, false)
                        }
                        _ => return None,
                    };
                    let (v, mut wraps) = self.quick_value(value, q)?;
                    let v = match op {
                        None => v,
                        Some(op) if counts => {
                            let sign = if *op == BinOp::Add { "+" } else { "-" };
                            if reach_of(value).is_some() { format!("{place} {sign} {v}") } else {
                                (q.flag, wraps) = (true, false);
                                format!("(int64_t)((uint64_t){place} {sign} (uint64_t)sure_small({v}, &bits))")
                            }
                        }
                        Some(op) => {
                            q.wraps = false;
                            let v = self.quick_sum(*op, &place, &v, value, &ty, q)?;
                            wraps |= q.wraps;
                            v
                        }
                    };
                    if let (ExKind::Local(i), true) = (&to.kind, wraps) {
                        if q.outside.iter().any(|o| o.0 == *i) {
                            return None;
                        }
                        q.wrapped.insert(*i);
                    }
                    self.line(format!("{place} = {v};"));
                }
                StKind::Do(e) => self.quick_choice(e, q)?,
                StKind::Destructure(..) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::Yield(_) => return None,
            }
        }
        value.map_or(Some(()), |e| self.quick_choice(e, q))
    }

    /// Something that is worth nothing.
    fn quick_choice(&mut self, e: &'a Ex, q: &mut Quick<'a>) -> Option<()> {
        match &e.kind {
            ExKind::Block(b) if b.ty.is("unit") => self.quick_block(b, q),
            ExKind::If(c, then, other) if then.ty.is("unit") => {
                let (c, false) = self.quick_value(c, q)? else { return None };
                let (done, code) = self.nested(|cx| cx.quick_block(then, q));
                done?;
                self.braces(&format!("if ({c}) "), code);
                let Some(other) = other else { return Some(()) };
                let (done, code) = self.nested(|cx| cx.quick_choice(other, q));
                done?;
                self.braces("else ", code);
                Some(())
            }
            _ => None,
        }
    }

    /// A number, or a truth value: what stays in a register.
    fn is_simple(&self, ty: &Ty) -> bool {
        !varies(ty) && int_range(ty).is_some() || is_float(ty) || ty.is("bool")
    }

    /// `e` in C, and whether it may have wrapped.
    fn quick_value(&mut self, e: &'a Ex, q: &mut Quick<'a>) -> Option<(String, bool)> {
        let before = std::mem::take(&mut q.wraps);
        let v = self.quick_part(e, q)?;
        Some((v, std::mem::replace(&mut q.wraps, before)))
    }

    /// `e` as C without a check and without an effect, so nothing depends on the order.
    fn quick_part(&mut self, e: &'a Ex, q: &mut Quick<'a>) -> Option<String> {
        let ty = self.real(&e.ty);
        if !self.is_simple(&ty) {
            return None;
        }
        let c = self.c(&ty);
        Some(match &e.kind {
            ExKind::Int(n) => format!("(({c}){})", literal(*n)),
            ExKind::Float(x) => fraction(*x, ty.is("f32")),
            ExKind::Bool(b) => b.to_string(),
            ExKind::Local(i) if q.names.contains_key(i) => {
                q.wraps |= q.wrapped.contains(i);
                q.names[i].clone()
            }
            ExKind::Local(_) | ExKind::Field(..) => self.quick_kept(e, q)?,
            ExKind::Index(list, k) => {
                q.read.insert(root(list)?);
                format!("(({c}){})", self.quick_element(list, k, &ty, q)?.0)
            }
            ExKind::Neg(a) if is_float(&ty) => format!("(-{})", self.quick_part(a, q)?),
            ExKind::Not(a) => format!("(!{})", self.quick_part(a, q)?),
            ExKind::BitNot(a) => format!("(({c}){}{})", if ty.is("bool") { "!" } else { "~" }, self.quick_part(a, q)?),
            ExKind::Truncate(a) => format!("(({c}){})", self.quick_part(a, q)?),
            ExKind::Convert(a) => {
                let from = self.real(&a.ty);
                let v = self.quick_part(a, q)?;
                match (int_range(&from), int_range(&ty)) {
                    (Some((lo, hi)), Some((least, most))) if lo >= least && hi <= most => format!("(({c}){v})"),
                    (Some(_), None) => format!("(({c})(double){v})"),
                    (None, None) => format!("(({c}){v})"),
                    (_, Some(_)) => return None,
                }
            }
            ExKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                // The first chooses whether the second is looked at.
                let (a, false) = self.quick_value(a, q)? else { return None };
                format!("({a} {} {})", if *op == BinOp::And { "&&" } else { "||" }, self.quick_part(b, q)?)
            }
            ExKind::Binary(op, a, b) if compares(*op) => {
                let sign = match op {
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    _ => ">=",
                };
                format!("({} {sign} {})", self.quick_part(a, q)?, self.quick_part(b, q)?)
            }
            ExKind::Binary(op, a, b) => {
                if let (true, Some(ends)) = (ty.is("i64"), self.quick_ends(e, q)) {
                    q.need(format!("(void){ends}"));
                    let sign = match op { BinOp::Add => "+", BinOp::Sub => "-", _ => "*" };
                    return Some(format!("({} {sign} {})", self.quick_part(a, q)?, self.quick_part(b, q)?));
                }
                let (x, y) = (self.quick_part(a, q)?, self.quick_part(b, q)?);
                self.quick_sum(*op, &x, &y, b, &ty, q)?
            }
            ExKind::If(cond, then, Some(other)) if then.stmts.is_empty() => {
                let (cond, false) = self.quick_value(cond, q)? else { return None };
                let other = match &other.kind {
                    ExKind::Block(b) if b.stmts.is_empty() => b.value.as_deref()?,
                    _ => other,
                };
                format!("(({c})({cond} ? {} : {}))", self.quick_part(then.value.as_deref()?, q)?, self.quick_part(other, q)?)
            }
            ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } => match (module.as_str(), name.as_str(), &args[..]) {
                ("core", "min" | "max", [(_, a), (_, b)]) => format!("{name}_{}({}, {})", number(&ty), self.quick_part(a, q)?, self.quick_part(b, q)?),
                _ => {
                    let list = self.length_of(e)?;
                    let len = self.quick_list(list, q)?.1;
                    self.keep_one(&len, "kept", "int64_t".into(), q)
                }
            },
            _ => return None,
        })
    }

    /// `a op b`, for one that cannot trap or whose overflow the flag can tell. `right` is where `b` came from.
    fn quick_sum(&mut self, op: BinOp, a: &str, b: &str, right: &Ex, ty: &Ty, q: &mut Quick<'a>) -> Option<String> {
        let (n, c) = (number(ty).to_string(), self.c(ty));
        let sign = match op { BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", _ => "" };
        if is_float(ty) {
            return (!sign.is_empty()).then(|| format!("({a} {sign} {b})"));
        }
        let small = if let ExKind::Int(n) = right.kind { Some(n) } else { None };
        Some(match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if int_range(ty).is_some() && (op != BinOp::Mul || width(int_range(ty)?) < 64) => {
                (q.wraps, q.flag) = (true, true);
                format!("sure_{}_{n}({a}, {b}, &wrapped)", match op { BinOp::Add => "add", BinOp::Sub => "sub", _ => "mul" })
            }
            BinOp::Div | BinOp::Rem if small? > 0 => format!("(({c})({a} {} {b}))", if op == BinOp::Div { "/" } else { "%" }),
            BinOp::Shl | BinOp::Shr if (0..width(int_range(ty)?) as i128).contains(&small?) => format!("{}_{n}({a}, {b}, 0)", if op == BinOp::Shl { "shl" } else { "shr" }),
            BinOp::AddWrap => format!("add_wrap_{n}({a}, {b})"),
            BinOp::SubWrap => format!("sub_wrap_{n}({a}, {b})"),
            BinOp::MulWrap => format!("mul_wrap_{n}({a}, {b})"),
            BinOp::BitAnd => format!("(({c})({a} & {b}))"),
            BinOp::BitOr => format!("(({c})({a} | {b}))"),
            BinOp::BitXor => format!("(({c})({a} ^ {b}))"),
            _ => return None,
        })
    }

    /// A number or a truth value that the loop leaves alone: a list it writes to never holds the variable it is in.
    fn quick_kept(&mut self, e: &'a Ex, q: &mut Quick<'a>) -> Option<String> {
        q.around(e)?;
        let place = self.resolve(e, &mut vec![].into_iter()).0;
        let ty = self.c(&self.real(&e.ty));
        Some(self.keep_one(&place, "kept", ty, q))
    }

    fn keep_one(&mut self, value: &str, hint: &str, ty: String, q: &mut Quick<'a>) -> String {
        if let Some((_, name, _)) = q.kept.iter().find(|k| k.0 == value) {
            return name.clone();
        }
        let name = self.name(hint);
        q.kept.push((value.into(), name.clone(), ty));
        name
    }

    /// The list whose length `e` is.
    pub(super) fn length_of(&self, e: &'a Ex) -> Option<&'a Ex> {
        match &e.kind {
            ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if name == "len" && library::row(module, name, None, false).is_some() => root(&args[0].1).map(|_| &args[0].1),
            _ => None,
        }
    }

    /// Where the elements of a list are and how many there are.
    fn quick_list(&mut self, list: &'a Ex, q: &Quick<'a>) -> Option<(String, String)> {
        q.around(list)?;
        let (base, ty) = self.opened(list, &mut vec![].into_iter());
        match peel(&ty) {
            Ty::Named(kind, args) if kind == "array" => Some((format!("&{base}.at[0]"), args[1].to_string())),
            Ty::Named(kind, _) if matches!(kind.as_str(), "vec" | "slice" | "buf" | "str" | "string") => Some((format!("{base}.data"), format!("{base}.len"))),
            _ => None,
        }
    }

    /// An element, by an index that both ends of the loop show to be inside, and where the first of its list is.
    fn quick_element(&mut self, list: &'a Ex, k: &'a Ex, element: &Ty, q: &mut Quick<'a>) -> Option<(String, String)> {
        let (data, len) = self.quick_list(list, q)?;
        let ends = self.quick_ends(k, q)?;
        // `v[i]` with `i` in `0..len(v)` has no check that Clang keeps.
        let shown = ends == NUMBER && q.under.is_some_and(|u| self.quick_list(u, q).is_some_and(|u| u.0 == data));
        if !shown {
            q.need(format!("sure_in({ends}, {len}, &sure)"));
        }
        let element = self.c(element);
        let data = self.keep_one(&data, "data", format!("{element} *"), q);
        let before = q.ends.len();
        let k = self.quick_part(k, q)?;
        // What is needed for the parts of the index has just been said for all of it.
        q.ends.truncate(before);
        Some((format!("{data}[{k}]"), data))
    }

    /// An `i64` that only rises or only falls from one iteration to the next, with a look at whether it overflows.
    fn quick_ends(&mut self, e: &'a Ex, q: &Quick<'a>) -> Option<String> {
        if !self.real(&e.ty).is("i64") {
            return None;
        }
        match &e.kind {
            ExKind::Int(n) => Some(format!("((int64_t){})", literal(*n))),
            ExKind::Local(i) if q.index == Some(*i) => Some(NUMBER.into()),
            ExKind::Local(i) if q.lets.contains_key(i) => self.quick_ends(q.lets[i], q),
            ExKind::Local(i) if q.names.contains_key(i) => None,
            ExKind::Local(_) | ExKind::Field(..) => q.around(e).map(|_| self.resolve(e, &mut vec![].into_iter()).0),
            ExKind::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                let (a, b) = (self.quick_ends(a, q)?, self.quick_ends(b, q)?);
                if *op == BinOp::Mul && a.contains(NUMBER) && b.contains(NUMBER) {
                    return None;
                }
                Some(format!("sure_{}({a}, {b}, &sure)", match op { BinOp::Add => "add", BinOp::Sub => "sub", _ => "mul" }))
            }
            ExKind::Call { .. } => {
                let list = self.length_of(e)?;
                self.quick_list(list, q).map(|l| l.1)
            }
            _ => None,
        }
    }
}
