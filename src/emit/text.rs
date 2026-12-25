//! Text that is written where it is wanted: `append(mut s, "…{x}…")` puts its pieces into `s`, and makes no text of its own.
//!
//! First every value between the braces is worked out, left to right, then the place `s` is looked at, and only then is
//! anything written. So what fails, leaves, waits or traps in a piece does so while `s` is as it was. That the values are
//! shown later than they would be for a text of their own cannot be seen: `show` is always derived, and does nothing but
//! write. It is another matter what a value that is only lent looks like by then, so such a text is made first
//!
//! - when a piece may lie in `s`: `append(mut s, "{s}{s}")` is allowed, since the text is an operand and `s` is not yet held
//! - when a later piece may change or take what an earlier one refers to: `"{x}{pop(mut x)}"`.
//!
//! Both are told by the names of locals. A reference with a name of its own holds what it refers into, so nothing else
//! that the statement may name leads there.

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

/// Whether evaluating `e` may change or take anything that it names. A block with a statement in it always may.
fn changes(e: &Ex) -> bool {
    let mut found = false;
    e.walk(&mut |x| found |= match &x.kind {
        ExKind::Call { args, .. } => args.iter().any(|a| a.0 == Mode::Mut),
        ExKind::Match { mode, .. } => *mode != Mode::Read,
        ExKind::If(_, b, _) | ExKind::Block(b) | ExKind::CatchBlock(_, _, b) | ExKind::Quant { body: b, .. } => !b.stmts.is_empty(),
        ExKind::Move(_) | ExKind::MutRef(_) | ExKind::SomeRef(_) | ExKind::With { .. } | ExKind::Closure { .. } | ExKind::Nursery { .. } | ExKind::Spawn { .. } => true,
        ExKind::Bad | ExKind::Unit | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::Join(_) | ExKind::Local(_) | ExKind::Const(_)
        | ExKind::FnName(_) | ExKind::Field(..) | ExKind::Index(..) | ExKind::Range(..) | ExKind::Struct(_) | ExKind::Variant(..) | ExKind::NoRef | ExKind::Array(_)
        | ExKind::Neg(_) | ExKind::Not(_) | ExKind::BitNot(_) | ExKind::Binary(..) | ExKind::Convert(_) | ExKind::Truncate(_) | ExKind::Box(_) | ExKind::Dyn(_)
        | ExKind::Copy(_) | ExKind::Old(_) | ExKind::Try(_) | ExKind::CatchResult(_) | ExKind::Return(_) | ExKind::Fail(_) | ExKind::Break | ExKind::Continue => false,
    });
    found
}

impl<'a> Emit<'a> {
    /// The place and the pieces, when `e` adds a text to a place that can be written there.
    pub(super) fn adds_text(&self, e: &'a Ex) -> Option<(&'a Ex, &'a [Ex])> {
        let ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } = &e.kind else { return None };
        let ([(Mode::Mut, to), (Mode::Read, Ex { kind: ExKind::Join(parts), .. })], "string", "append") = (&args[..], module.as_str(), name.as_str()) else { return None };
        let target = root(to)?;
        let lent = |p: &Ex| {
            let ty = self.real(&p.ty);
            self.is_view(&ty) || self.by_pointer(&ty, false)
        };
        let safe = |(i, p): (usize, &Ex)| {
            let known = names(p);
            !known.contains(&target) && !parts[i + 1..].iter().any(|q| changes(q) && !known.is_disjoint(&names(q)))
        };
        parts.iter().enumerate().filter(|(_, p)| !matches!(p.kind, ExKind::Str(_)) && lent(p)).all(safe).then_some((to, parts))
    }

    pub(super) fn add_text(&mut self, to: &'a Ex, parts: &'a [Ex]) {
        let mut keys = vec![];
        self.keys(to, true, &mut keys);
        let values: Vec<Option<String>> = parts.iter().map(|p| self.piece(p)).collect();
        let (place, ty) = self.resolve(to, &mut keys.into_iter());
        let out = self.temp(&ty, How::Lend(true), &format!("&{place}"));
        for (p, v) in parts.iter().zip(values) {
            self.write_piece(&format!("(*{out})"), p, v);
        }
    }

    /// The value of a piece between braces.
    pub(super) fn piece(&mut self, p: &'a Ex) -> Option<String> {
        (!matches!(p.kind, ExKind::Str(_))).then(|| self.value(p, &self.real(&p.ty), How::Lend(false)))
    }

    pub(super) fn write_piece(&mut self, out: &str, p: &'a Ex, value: Option<String>) {
        match (&p.kind, value) {
            (ExKind::Str(s), _) => self.line(format!("string_add(&{out}, {}, {});", quoted(s), s.len())),
            (_, Some(v)) => self.show(out, &v, &self.real(&p.ty)),
            (_, None) => unreachable!("only what is written out has no value"),
        }
    }
}
