//! Loops that wait for another thread by reading an atomic again and again.

use crate::ast::{Mode, Span, Wait};
use crate::hir::{Block, Callee, Ex, ExKind, Func, Program, StKind};

/// What the rounds of a loop differ in, besides what they find in an atomic.
struct Round<'a> {
    p: &'a Program,
    /// The locals that the loop makes or changes.
    own: Vec<usize>,
    /// The functions being looked at.
    open: Vec<&'a Func>,
    /// Whether it uses an atomic at all.
    looks: bool,
}

impl<'a> Round<'a> {
    fn new(p: &'a Program, open: Vec<&'a Func>, body: &Block) -> Round<'a> {
        let own = body.statements().iter().flat_map(|s| match &s.kind {
            StKind::Let(i, _) | StKind::Assign(_, Ex { kind: ExKind::Local(i), .. }, _) => vec![*i],
            StKind::Destructure(all, _) | StKind::For { binds: all, .. } => all.clone(),
            StKind::Assign(..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::Yield(_) => vec![],
        }).collect();
        Round { p, own, open, looks: false }
    }

    /// Whether every round does the same with `e`.
    fn same(&self, e: &Ex) -> bool {
        let mut same = true;
        e.walk(&mut |x| same &= !matches!(&x.kind, ExKind::Local(i) if self.own.contains(i)));
        same
    }

    /// Whether another round of it only looks again.
    fn again(&mut self, body: &'a Block, cond: Option<&'a Ex>) -> bool {
        // `seen = load(a)` is a look, and `n += 1` or `n = n + 1` gets somewhere.
        let still = body.statements().iter().all(|s| match &s.kind {
            StKind::Assign(op, place, value) => op.is_none() && matches!(place.kind, ExKind::Local(_)) && self.same(value),
            StKind::Let(..) | StKind::Destructure(..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::Yield(_) => true,
        });
        let mut all = body.exprs();
        cond.iter().for_each(|c| c.walk(&mut |x| all.push(x)));
        still && all.into_iter().all(|e| self.looks_again(e))
    }

    fn looks_again(&mut self, e: &'a Ex) -> bool {
        let ExKind::Call { callee, args, wait, .. } = &e.kind else { return !matches!(e.kind, ExKind::Nursery { .. } | ExKind::Spawn { .. }) };
        let Callee::Fn(module, name, sig) = callee else { return false };
        if *wait != Wait::No || args.iter().any(|a| a.0 != Mode::Read && module != "atomic") {
            return false;
        }
        if module == "atomic" {
            // All but `add` leave the same behind when they are done twice with the same.
            self.looks |= name != "new";
            return name != "add" && args.iter().skip(1).all(|a| self.same(&a.1));
        }
        let Some(f) = self.p.fns.iter().find(|f| f.name == *name && f.module == *module) else { return sig.needs.is_empty() };
        self.within(f)
    }

    /// The same for a function that is called: whether it does nothing but look.
    fn within(&mut self, f: &'a Func) -> bool {
        if f.sig.needs.iter().any(|n| n != "par") {
            return false;
        }
        if self.open.iter().any(|o| std::ptr::eq(*o, f)) {
            return true;
        }
        let mut inner = Round::new(self.p, [&self.open[..], &[f]].concat(), &f.body);
        // Its loops end by themselves, or are reported where they are.
        let still = f.body.exprs().into_iter().all(|e| inner.looks_again(e));
        self.looks |= inner.looks;
        still
    }
}

/// Each `while` whose rounds all do the same until some other thread changes an atomic, and the body it is in: a function,
/// or a test after those.
pub fn spins(p: &Program) -> Vec<(usize, Span)> {
    super::bodies(p).enumerate().flat_map(|(i, body)| body.statements().into_iter().filter_map(move |s| {
        let StKind::While(cond, body) = &s.kind else { return None };
        let mut round = Round::new(p, vec![], body);
        (round.again(body, Some(cond)) && round.looks).then_some((i, cond.at))
    }).collect::<Vec<_>>()).collect()
}
