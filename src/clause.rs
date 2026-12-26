//! What a clause says by its shape alone: whether it can be false at all, and which lengths it asks for.

use crate::ast::{BinOp, FnKind};
use crate::hir::{Block, Callee, Ex, ExKind, Func, Program};
use crate::types::{Ty, int_range};

/// The library's own counts, which are never below zero.
const NATURAL: &[(&str, &str)] = &[
    ("slice", "len"), ("slice", "count"), ("buf", "len"), ("buf", "cap"), ("ringbuf", "len"), ("ringbuf", "cap"), ("map", "len"), ("store", "len"), ("pool", "len"), ("str", "len"), ("blob", "len"),
];

/// The clauses that `e` is made of: `a and b` says no more than two clauses.
pub fn parts(e: &Ex) -> Vec<&Ex> {
    match &e.kind {
        ExKind::Binary(BinOp::And, a, b) => parts(a).into_iter().chain(parts(b)).collect(),
        _ => vec![e],
    }
}

/// The program's constants, without those being looked at: one may be defined by itself.
pub struct Shapes<'a>(Vec<(&'a str, &'a Ex)>);

impl<'a> Shapes<'a> {
    pub fn new(p: &'a Program) -> Shapes<'a> {
        Shapes(p.consts.iter().map(|(name, _, value)| (name.as_str(), value)).collect())
    }

    /// What a constant is, and the others to look at it with.
    fn inside(&self, name: &str) -> Option<(Shapes<'a>, &'a Ex)> {
        let value = self.0.iter().find(|c| c.0 == name)?.1;
        Some((Shapes(self.0.iter().filter(|c| c.0 != name).copied().collect()), value))
    }

    /// The answer that every value of the types gives, if they all give the same.
    pub fn settled(&self, e: &Ex) -> Option<bool> {
        match &e.kind {
            ExKind::Bool(b) => Some(*b),
            ExKind::Const(name) => self.inside(name).and_then(|(rest, value)| rest.settled(value)),
            ExKind::Not(x) => self.settled(x).map(|b| !b),
            ExKind::Old(x) => self.settled(x),
            ExKind::If(_, then, Some(other)) => self.settled(only(then)?).filter(|b| self.settled(other) == Some(*b)),
            ExKind::Block(b) => self.settled(only(b)?),
            ExKind::Quant { all: true, body, .. } => self.settled(only(body)?).filter(|b| *b),
            ExKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                let (a, b, decides) = (self.settled(a), self.settled(b), *op == BinOp::Or);
                if a == Some(decides) || b == Some(decides) { Some(decides) } else { a.and(b) }
            }
            ExKind::Binary(op, a, b) => {
                let ((a, b), (c, d)) = (self.range(a)?, self.range(b)?);
                let one = |yes: bool, no: bool| if yes { Some(true) } else if no { Some(false) } else { None };
                match op {
                    BinOp::Lt => one(b < c, a >= d),
                    BinOp::Le => one(b <= c, a > d),
                    BinOp::Gt => one(a > d, b <= c),
                    BinOp::Ge => one(a >= d, b < c),
                    BinOp::Eq => one(a == b && c == d && a == c, b < c || d < a),
                    BinOp::Ne => one(b < c || d < a, a == b && c == d && a == c),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The least and the most that a whole number can be, or `None` where that is not known. Sums in a clause have 128 bits.
    fn range(&self, e: &Ex) -> Option<(i128, i128)> {
        let typed = int_range(&e.ty)?;
        let around = |all: &[Option<i128>]| Some((all.iter().copied().min()??, all.iter().copied().max()??));
        match &e.kind {
            ExKind::Int(n) => Some((*n, *n)),
            ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..) | ExKind::Truncate(_) => Some(typed),
            ExKind::Const(name) => self.inside(name).and_then(|(rest, value)| rest.range(value)),
            ExKind::Old(x) | ExKind::Copy(x) => self.range(x),
            ExKind::Block(b) => self.range(only(b)?),
            ExKind::If(_, then, Some(other)) => {
                let ((a, b), (c, d)) = (self.range(only(then)?)?, self.range(other)?);
                Some((a.min(c), b.max(d)))
            }
            // One that does not fit stops the program.
            ExKind::Convert(x) => Some(self.range(x).map(|(a, b)| (a.max(typed.0), b.min(typed.1))).filter(|r| r.0 <= r.1).unwrap_or(typed)),
            ExKind::Neg(x) => self.range(x).map(|(a, b)| (-b, -a)),
            ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } => match (module.as_str(), name.as_str()) {
                ("array", "len") => match &args[0].1.ty {
                    Ty::Named(_, of) => if let Ty::Int(n) = of[1] { Some((n, n)) } else { Some((0, typed.1)) },
                    _ => None,
                },
                ("core", "abs") => self.range(&args[0].1).map(|(a, b)| (a.max(-b).max(0), b.max(-a))),
                ("core", "min" | "max") => {
                    let ((a, b), (c, d)) = (self.range(&args[0].1)?, self.range(&args[1].1)?);
                    Some(if name == "min" { (a.min(c), b.min(d)) } else { (a.max(c), b.max(d)) })
                }
                row => Some(if NATURAL.contains(&row) { (0, typed.1) } else { typed }),
            },
            ExKind::Binary(op, x, y) => {
                let ((a, b), (c, d)) = (self.range(x)?, self.range(y)?);
                match op {
                    BinOp::Add => Some((a.checked_add(c)?, b.checked_add(d)?)),
                    BinOp::Sub => Some((a.checked_sub(d)?, b.checked_sub(c)?)),
                    BinOp::Mul => around(&[a.checked_mul(c), a.checked_mul(d), b.checked_mul(c), b.checked_mul(d)]),
                    BinOp::Div if c > 0 => around(&[a / c, a / d, b / c, b / d].map(Some)),
                    BinOp::Rem if c > 0 => Some((a.max(1 - d).min(0), b.min(d - 1).max(0))),
                    BinOp::BitAnd if a >= 0 && c >= 0 => Some((0, b.min(d))),
                    BinOp::Shr if a >= 0 => Some((0, b)),
                    BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap => Some(typed),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The slices that a C function takes and whose length no clause bounds from below. C is not told how long they are.
    pub fn unmeasured(&self, f: &Func) -> Vec<usize> {
        let taken = |i: &usize| f.sig.kind == FnKind::C && f.sig.params[*i].2.absent_view().unwrap_or(&f.sig.params[*i].2).is("slice");
        let clauses: Vec<&Ex> = f.requires.iter().flat_map(parts).collect();
        // One slice may be as long as another, if that one is measured.
        let mut left: Vec<usize> = (0..f.sig.params.len()).filter(taken).collect();
        while let Some(k) = left.iter().position(|i| clauses.iter().any(|c| self.measures(c, *i, &left))) {
            left.remove(k);
        }
        left
    }

    /// Whether `c` demands length of slice `i`: `len(i)` alone on the side that must be larger, and on the other a number
    /// above zero or something that grows with what C is given.
    fn measures(&self, c: &Ex, i: usize, left: &[usize]) -> bool {
        let ExKind::Binary(op, a, b) = &c.kind else { return false };
        let (long, short, more) = match op {
            BinOp::Ge => (a, b, 0),
            BinOp::Gt => (a, b, 1),
            BinOp::Le => (b, a, 0),
            BinOp::Lt => (b, a, 1),
            BinOp::Eq if length(a) == Some(i) => (a, b, 0),
            BinOp::Eq => (b, a, 0),
            _ => return false,
        };
        let demands = if constant(short) { self.range(short).is_some_and(|r| r.0 + more > 0) } else { self.grows(short, left) };
        length(long) == Some(i) && demands && self.settled(c).is_none()
    }

    /// Whether `e` grows with something C is given. Any shape not listed here does not count. Nothing but a constant is
    /// ever taken away: `n - m` asks for nothing once another clause says `n <= m`.
    fn grows(&self, e: &Ex, left: &[usize]) -> bool {
        let e = plain(e);
        let grows = |x: &Ex| self.grows(x, left);
        // A factor of zero or less would undo the other one.
        let above_zero = |x: &Ex| if constant(x) { self.range(x).is_some_and(|r| r.0 > 0) } else { grows(x) };
        match &e.kind {
            ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..) => is_given(e, left),
            ExKind::Binary(BinOp::Add, a, b) => [a, b].iter().all(|x| constant(x) || grows(x)),
            ExKind::Binary(BinOp::Sub, a, b) => grows(a) && constant(b),
            ExKind::Binary(BinOp::Mul, a, b) => above_zero(a) && above_zero(b),
            ExKind::Binary(BinOp::Div, a, b) => grows(a) && constant(b) && above_zero(b),
            ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if module == "core" => match name.as_str() {
                "min" => args.iter().all(|a| above_zero(&a.1)),
                "max" => args.iter().all(|a| constant(&a.1) || grows(&a.1)),
                "abs" => grows(&args[0].1),
                _ => false,
            },
            _ => length(e).is_some_and(|i| !left.contains(&i)),
        }
    }
}

/// The one expression that a block is, if it is no more than that.
fn only(b: &Block) -> Option<&Ex> {
    b.value.as_deref().filter(|_| b.stmts.is_empty())
}

/// The same without conversions between whole numbers, which stop the program rather than change a value.
fn plain(e: &Ex) -> &Ex {
    match &e.kind {
        ExKind::Convert(x) if int_range(&e.ty).is_some() && int_range(&x.ty).is_some() => plain(x),
        _ => e,
    }
}

/// The parameter whose length this is.
fn length(e: &Ex) -> Option<usize> {
    match &plain(e).kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if name == "len" && NATURAL.contains(&(module, name)) => match args[0].1.kind {
            ExKind::Local(i) => Some(i),
            _ => None,
        },
        _ => None,
    }
}

fn constant(e: &Ex) -> bool {
    let mut fixed = true;
    e.walk(&mut |x| fixed &= !matches!(x.kind, ExKind::Local(_)));
    fixed
}

/// A whole number that C gets, by itself, in a struct or in a slice that is measured. A `requires` sees no locals but the
/// parameters.
fn is_given(e: &Ex, left: &[usize]) -> bool {
    let mut root = e;
    while let ExKind::Field(of, _) | ExKind::Index(of, _) = &root.kind {
        root = of;
    }
    int_range(&e.ty).is_some() && matches!(root.kind, ExKind::Local(i) if !left.contains(&i))
}
