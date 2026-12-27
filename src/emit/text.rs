//! Text that is written where it is wanted: `append(mut s, "…{x}…")` puts its pieces into `s`, and makes no text of its own.
//! `term.print("…{x}…")` puts them into the one line that the runtime keeps.
//!
//! First every value between the braces is worked out, left to right, then the place `s` is looked at, and only then is
//! anything written. So what fails, leaves, waits or traps in a piece does so while `s` is as it was, and nobody else
//! prints while the line is put together. That the values are shown later than they would be for a text of their own
//! cannot be seen: a derived `show` does nothing but write. It is another matter what a value that is only lent looks
//! like by then, so such a text is made first
//!
//! - when a piece may lie in `s`: `append(mut s, "{s}{s}")` is allowed, since the text is an operand and `s` is not yet held
//! - when a later piece may change or take what an earlier one refers to: `"{x}{pop(mut x)}"`.
//!
//! Both are told by the names of locals. A reference with a name of its own holds what it refers into, so nothing else
//! that the statement may name leads there.
//!
//! A `show` of the program's own may trap, and then all that comes before it has to have happened and nothing after it.
//! So it writes in place only when what comes after it does nothing that could be told: the later pieces are plain, and so
//! is the place `s`. What it is lent is empty, by its interface. One that only appends cannot tell an empty text from the
//! end of `s`, and any other gets a text of its own (`own_show`). Nobody sees what a trap leaves half written, since
//! nothing runs after it; the line of the runtime outlives an isolate, so that is never written in place.

use super::*;

/// The local that a place starts at.
fn root(e: &Ex) -> Option<usize> {
    match &e.kind {
        ExKind::Local(i) => Some(*i),
        ExKind::Field(b, _) | ExKind::Index(b, _) => root(b),
        _ => None,
    }
}

/// The locals that `e` speaks of, with those that a closure in it takes along.
fn names(e: &Ex) -> HashSet<usize> {
    let mut out = HashSet::new();
    e.walk(&mut |x| match &x.kind {
        ExKind::Local(i) => _ = out.insert(*i),
        ExKind::Closure { captures, .. } => out.extend(captures.iter().map(|c| c.1)),
        _ => {}
    });
    out
}

/// Whether `e` does nothing but read.
fn plain(e: &Ex) -> bool {
    match &e.kind {
        ExKind::Str(_) | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Local(_) => true,
        ExKind::Field(b, _) => plain(b),
        _ => false,
    }
}

/// Whether the `show` that is `f` does nothing with its `out` but append to it.
pub(super) fn only_appends(f: &Func) -> bool {
    let out = |e: &Ex| matches!(e.kind, ExKind::Local(1));
    let (mut all, mut appended) = (0, 0);
    let mut see = |x: &Ex| match &x.kind {
        ExKind::Local(1) => all += 1,
        ExKind::Closure { captures, .. } => all += captures.iter().filter(|c| c.1 == 1).count(),
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if module == "string" && name == "append" => appended += usize::from(out(&args[0].1)),
        _ => {}
    };
    f.body.exprs().into_iter().for_each(&mut see);
    f.clauses().for_each(|c| c.walk(&mut see));
    all == appended
}

/// Whether evaluating `e` may change or take anything that it names. A block with a statement in it always may.
fn changes(e: &Ex) -> bool {
    let mut found = false;
    e.walk(&mut |x| found |= match &x.kind {
        ExKind::Call { args, .. } => args.iter().any(|a| a.0 == Mode::Mut),
        ExKind::Match { mode, .. } => *mode != Mode::Read,
        ExKind::If(_, b, _) | ExKind::Block(b) | ExKind::CatchBlock(_, _, b) | ExKind::Quant { body: b, .. } => !b.stmts.is_empty(),
        ExKind::Move(_) | ExKind::MutRef(_) | ExKind::SomeRef(_) | ExKind::With { .. } | ExKind::Closure { .. } | ExKind::Nursery { .. } | ExKind::Spawn { .. } => true,
        ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Join(_) | ExKind::Lock(_) | ExKind::Local(_) | ExKind::Const(_)
        | ExKind::FnName(_) | ExKind::Field(..) | ExKind::Index(..) | ExKind::Range(..) | ExKind::Struct(_) | ExKind::Variant(..) | ExKind::NoRef | ExKind::Array(_)
        | ExKind::Neg(_) | ExKind::Not(_) | ExKind::BitNot(_) | ExKind::Binary(..) | ExKind::Convert(_) | ExKind::Truncate(_) | ExKind::Box(_) | ExKind::Dyn(_)
        | ExKind::Copy(_) | ExKind::Old(_) | ExKind::Try(_) | ExKind::CatchResult(_) | ExKind::Return(_) | ExKind::Fail(_) | ExKind::Break | ExKind::Continue => false,
    });
    found
}

/// Where a text goes.
pub(super) enum Goes<'a> {
    Into(&'a Ex),
    Printed,
}

impl<'a> Emit<'a> {
    /// Where the text that `e` makes goes, and its pieces, when they can be written there.
    pub(super) fn text_goes(&self, e: &'a Ex) -> Option<(Goes<'a>, &'a [Ex])> {
        let ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } = &e.kind else { return None };
        let (goes, text) = match (module.as_str(), name.as_str(), &args[..]) {
            ("string", "append", [(_, to), (_, text)]) => (Goes::Into(to), text),
            ("term", "print", [(_, text)]) => (Goes::Printed, text),
            _ => return None,
        };
        let ExKind::Join(parts) = &text.kind else { return None };
        let target = match goes {
            Goes::Into(to) => Some(root(to)?),
            Goes::Printed => None,
        };
        if let Some(i) = parts.iter().position(|p| !self.w.shown(&self.real(&p.ty)).is_empty())
            && !(matches!(goes, Goes::Into(to) if plain(to)) && parts[i + 1..].iter().all(plain))
        {
            return None;
        }
        let lent = |p: &Ex| {
            let ty = self.real(&p.ty);
            self.is_view(&ty) || self.by_pointer(&ty, false)
        };
        let safe = |(i, p): (usize, &Ex)| {
            let known = names(p);
            target.is_none_or(|t| !known.contains(&t)) && !parts[i + 1..].iter().any(|q| changes(q) && !known.is_disjoint(&names(q)))
        };
        parts.iter().enumerate().filter(|(_, p)| !matches!(p.kind, ExKind::Str(_)) && lent(p)).all(safe).then_some((goes, parts))
    }

    pub(super) fn write_text(&mut self, goes: Goes<'a>, parts: &'a [Ex]) {
        let mut keys = vec![];
        if let Goes::Into(to) = goes {
            self.keys(to, true, &mut keys);
        }
        let values: Vec<Option<String>> = parts.iter().map(|p| self.piece(p)).collect();
        let (out, last) = match goes {
            Goes::Into(to) => {
                let (place, ty) = self.resolve(to, &mut keys.into_iter());
                (format!("(*{})", self.temp(&ty, How::Lend(true), &format!("&{place}"))), String::new())
            }
            Goes::Printed => ("wave_printed".into(), format!("term_print_line();\n{}", self.look("WAVE_LOOK_BEHIND", parts[0].at))),
        };
        for (p, v) in parts.iter().zip(values) {
            self.write_piece(&out, p, v);
        }
        self.line(last);
    }

    /// The value of a piece between braces.
    pub(super) fn piece(&mut self, p: &'a Ex) -> Option<String> {
        (!matches!(p.kind, ExKind::Str(_))).then(|| self.value(p, &self.real(&p.ty), How::Lend(false)))
    }

    pub(super) fn write_piece(&mut self, out: &str, p: &'a Ex, value: Option<String>) {
        match (&p.kind, value) {
            (ExKind::Str(s), _) => self.line(format!("string_add(&{out}, {}, {});", quoted(s), s.len())),
            (_, Some(v)) => self.show(out, &v, &self.real(&p.ty), Shown::Text { rests: self.clause || self.bare }),
            (_, None) => unreachable!("only what is written out has no value"),
        }
    }
}
