//! Small changes to a function's body, one at a time. A contract or example worth having notices most of them.

use crate::ast::{BinOp, Mode, Span};
use crate::hir::*;
use crate::types::{Ty, World, int_range};

pub struct Mutant {
    pub at: Span,
    pub what: String,
    pub func: Func,
}

/// Each operator, what it is replaced by, and how both are written.
const SWAPS: &[(BinOp, BinOp, &str, &str)] = &[
    (BinOp::Add, BinOp::Sub, "+", "-"), (BinOp::Sub, BinOp::Add, "-", "+"),
    (BinOp::Mul, BinOp::Add, "*", "+"), (BinOp::Div, BinOp::Mul, "/", "*"),
    (BinOp::Rem, BinOp::Div, "%", "/"),
    (BinOp::AddWrap, BinOp::SubWrap, "+%", "-%"), (BinOp::SubWrap, BinOp::AddWrap, "-%", "+%"), (BinOp::MulWrap, BinOp::AddWrap, "*%", "+%"),
    (BinOp::Lt, BinOp::Le, "<", "<="), (BinOp::Le, BinOp::Lt, "<=", "<"),
    (BinOp::Gt, BinOp::Ge, ">", ">="), (BinOp::Ge, BinOp::Gt, ">=", ">"),
    (BinOp::Eq, BinOp::Ne, "==", "!="), (BinOp::Ne, BinOp::Eq, "!=", "=="),
    (BinOp::And, BinOp::Or, "and", "or"), (BinOp::Or, BinOp::And, "or", "and"),
    (BinOp::BitAnd, BinOp::BitOr, "&", "|"), (BinOp::BitOr, BinOp::BitAnd, "|", "&"), (BinOp::BitXor, BinOp::BitOr, "^", "|"),
    (BinOp::Shl, BinOp::Shr, "<<", ">>"), (BinOp::Shr, BinOp::Shl, ">>", "<<"),
];

/// Every body that differs from `f`'s in one place.
pub fn mutants(w: &World, f: &Func) -> Vec<Mutant> {
    let made = (0..).map_while(|n| {
        let mut func = f.clone();
        let mut site = Site { left: n, made: None };
        site.block(&mut func.body);
        if site.made.is_none() && f.sig.lends.is_none() {
            site.result(&mut func.body);
        }
        if site.made.is_none() {
            site.stray(w, &mut func);
        }
        let (at, what) = site.made?;
        Some(Mutant { at, what, func })
    });
    made.collect()
}

fn calls_for_effect(e: &Ex) -> bool {
    e.ty.is("unit") && matches!(e.kind, ExKind::Call { .. } | ExKind::Try(_))
}

/// Counts places that can change, and changes the one where the count runs out.
struct Site {
    left: usize,
    made: Option<(Span, String)>,
}

impl Site {
    fn here(&mut self, at: Span, what: impl FnOnce() -> String) -> bool {
        if self.made.is_some() {
            return false;
        }
        if self.left > 0 {
            self.left -= 1;
            return false;
        }
        self.made = Some((at, what()));
        true
    }

    /// The value a function ends with, one too high.
    fn result(&mut self, b: &mut Block) {
        b.value.iter_mut().for_each(|e| self.more(e, "the result"));
    }

    fn more(&mut self, e: &mut Ex, what: &str) {
        if int_range(&e.ty).is_some() && self.here(e.at, || format!("{what} is one more")) {
            let one = Ex { at: e.at, ty: e.ty.clone(), kind: ExKind::Int(1) };
            let kind = ExKind::Binary(BinOp::Add, Box::new(e.clone()), Box::new(one));
            *e = Ex { at: e.at, ty: e.ty.clone(), kind };
        }
    }

    /// A number in a `mut` parameter that changes too. Only a clause about what stays the same notices.
    fn stray(&mut self, w: &World, f: &mut Func) {
        for (i, (name, _, ty)) in f.sig.params.iter().enumerate().filter(|(_, p)| p.1 == Mode::Mut) {
            for (k, (field, inner)) in w.fields(ty).unwrap_or_default().into_iter().enumerate() {
                if int_range(&inner).is_none() || !self.here(f.at, || format!("`{name}.{field}` is one more")) {
                    continue;
                }
                let ex = |ty: &Ty, kind| Ex { at: f.at, ty: ty.clone(), kind };
                let place = ex(&inner, ExKind::Field(Box::new(ex(ty, ExKind::Local(i))), k));
                let more = StKind::Assign(Some(BinOp::AddWrap), place, ex(&inner, ExKind::Int(1)));
                f.body.stmts.insert(0, St { at: f.at, kind: more });
                return;
            }
        }
    }

    fn block(&mut self, b: &mut Block) {
        for i in 0..b.stmts.len() {
            let removable = match &b.stmts[i].kind {
                StKind::Do(e) => calls_for_effect(e),
                StKind::Assign(Some(_), ..) => true,
                // Without this, a variable that was moved away would stay empty.
                StKind::Assign(None, place, _) => !matches!(place.kind, ExKind::Local(_)),
                StKind::Let(..) | StKind::Destructure(..) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::For { .. }
                | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::While(..) | StKind::Yield(_) => false,
            };
            if removable && self.here(b.stmts[i].at, || "this statement is gone".into()) {
                b.stmts.remove(i);
                return;
            }
            self.stmt(&mut b.stmts[i]);
        }
        if b.value.as_ref().is_some_and(|v| calls_for_effect(v)) && self.here(b.end, || "the last statement is gone".into()) {
            b.value = None;
        }
        b.value.iter_mut().for_each(|v| self.ex(v));
    }

    fn stmt(&mut self, s: &mut St) {
        match &mut s.kind {
            StKind::Let(_, e) | StKind::Destructure(_, e) | StKind::Do(e) | StKind::Discard(e) | StKind::Yield(e) => self.ex(e),
            // An assertion in the body is there to notice, like a clause.
            StKind::Assert(_) | StKind::Failed(_) => {}
            StKind::Assign(op, place, value) => {
                if let Some(swap) = SWAPS.iter().find(|s| Some(s.0) == *op) {
                    if self.here(s.at, || format!("`{}=` became `{}=`", swap.2, swap.3)) {
                        *op = Some(swap.1);
                    }
                }
                self.ex(place);
                self.ex(value);
            }
            StKind::Defer { stmt, .. } => self.stmt(stmt),
            StKind::For { seq, body, .. } => {
                self.ex(seq);
                self.block(body);
            }
            StKind::Par { seq, item } | StKind::AwaitPar { seq, run: item, .. } => {
                self.ex(seq);
                self.ex(item);
            }
            StKind::While(cond, body) => {
                self.ex(cond);
                self.block(body);
            }
        }
    }

    fn ex(&mut self, e: &mut Ex) {
        let at = e.at;
        match &mut e.kind {
            ExKind::Bad | ExKind::End | ExKind::Float(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Local(_) | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef
            | ExKind::Break | ExKind::Continue => {}
            ExKind::Int(n) => {
                let fits = int_range(&e.ty).is_some_and(|(_, hi)| *n < hi);
                if fits && self.here(at, || format!("`{n}` became `{}`", *n + 1)) {
                    *n += 1;
                }
            }
            ExKind::Bool(b) => {
                if self.here(at, || format!("`{b}` became `{}`", !*b)) {
                    *b = !*b;
                }
            }
            ExKind::Binary(op, a, b) => {
                if let Some(swap) = SWAPS.iter().find(|s| s.0 == *op) {
                    if self.here(at, || format!("`{}` became `{}`", swap.2, swap.3)) {
                        *op = swap.1;
                    }
                }
                self.ex(a);
                self.ex(b);
            }
            ExKind::Index(a, b) | ExKind::Range(a, b) => {
                self.ex(a);
                self.ex(b);
            }
            ExKind::Join(es) | ExKind::Lock(es) | ExKind::Struct(es) | ExKind::Variant(_, es) | ExKind::Array(es) => es.iter_mut().for_each(|e| self.ex(e)),
            ExKind::Call { args, .. } => {
                for (mode, a) in args {
                    // A literal or a sum changes by itself.
                    if *mode != Mode::Mut && matches!(a.kind, ExKind::Local(_)) {
                        self.more(a, "this argument");
                    }
                    self.ex(a);
                }
            }
            ExKind::Field(e, _) | ExKind::SomeRef(e) | ExKind::Neg(e) | ExKind::Not(e) | ExKind::BitNot(e) | ExKind::Convert(e) | ExKind::Truncate(e)
            | ExKind::Box(e) | ExKind::Dyn(e) | ExKind::Copy(e) | ExKind::Move(e) | ExKind::Old(e) | ExKind::MutRef(e) | ExKind::Try(e) | ExKind::CatchResult(e)
            | ExKind::Fail(e) | ExKind::Spawn { task: e, .. } => self.ex(e),
            ExKind::CatchBlock(e, _, b) => {
                self.ex(e);
                self.block(b);
            }
            ExKind::Block(b) | ExKind::Closure { body: b, .. } | ExKind::Nursery { body: b, .. } => self.block(b),
            ExKind::If(cond, then, other) => {
                if self.here(cond.at, || "this condition is turned around".into()) {
                    let whole = Ex { at: cond.at, ty: cond.ty.clone(), kind: ExKind::Not(cond.clone()) };
                    **cond = whole;
                    return;
                }
                self.ex(cond);
                self.block(then);
                other.iter_mut().for_each(|o| self.ex(o));
            }
            ExKind::With { value, body, other, .. } => {
                self.ex(value);
                self.block(body);
                other.iter_mut().for_each(|o| self.block(o));
            }
            ExKind::Match { value, arms, .. } => {
                self.ex(value);
                arms.iter_mut().for_each(|a| self.ex(&mut a.body));
            }
            ExKind::Return(e) => e.iter_mut().for_each(|e| self.ex(e)),
            // Only a clause has one, and clauses are not changed.
            ExKind::Quant { .. } => {}
        }
    }
}
