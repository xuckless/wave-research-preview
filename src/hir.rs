//! The typed tree: every name resolved, every implicit step written out. Later phases read only this.

use crate::ast::{BinOp, Mode, Span};
use crate::types::{Sig, Ty};
use std::rc::Rc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// Owns its value: `let`, `var`, a `move` parameter or a pattern of `match move`.
    Owned { mutable: bool },
    /// Refers to something owned elsewhere: other parameters, `with`, `for` and `match` bindings.
    Ref { mutable: bool },
}

#[derive(Debug, Clone)]
pub struct Local {
    pub name: String,
    pub at: Span,
    pub ty: Ty,
    pub origin: Origin,
}

#[derive(Debug)]
pub struct Func {
    /// "" for the file's own functions, `shape for square` for an implementation.
    pub module: String,
    pub name: String,
    pub at: Span,
    pub sig: Rc<Sig>,
    /// Parameters come first.
    pub locals: Vec<Local>,
    pub requires: Vec<Ex>,
    pub ensures: Vec<Ex>,
    /// The local that stands for `result` in `ensures`.
    pub result: usize,
    pub examples: Vec<Example>,
    pub body: Block,
}

#[derive(Debug)]
pub struct Example {
    pub at: Span,
    pub traps: bool,
    pub value: Ex,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub at: Span,
    pub end: Span,
    pub stmts: Vec<St>,
    /// What the block is worth, when it ends in an expression.
    pub value: Option<Box<Ex>>,
    pub ty: Ty,
}

#[derive(Debug, Clone)]
pub struct St {
    pub at: Span,
    pub kind: StKind,
}

#[derive(Debug, Clone)]
pub enum StKind {
    Let(usize, Ex),
    Destructure(Vec<usize>, Ex),
    Assign(Option<BinOp>, Ex, Ex),
    /// An expression worth nothing.
    Do(Ex),
    /// `_ = f()`.
    Discard(Ex),
    Defer { on_error: bool, stmt: Box<St> },
    Assert(Ex),
    For { binds: Vec<usize>, seq: Ex, body: Block },
    While(Ex, Block),
}

#[derive(Debug, Clone)]
pub struct Ex {
    pub at: Span,
    pub ty: Ty,
    pub kind: ExKind,
}

#[derive(Debug, Clone)]
pub enum ExKind {
    /// Already reported.
    Bad,
    Unit,
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Join(Vec<Ex>),
    Local(usize),
    Const(String),
    FnName(String),
    Field(Box<Ex>, usize),
    Index(Box<Ex>, Box<Ex>),
    Range(Box<Ex>, Box<Ex>),
    Call { callee: Callee, args: Vec<(Mode, Ex)>, fails: Vec<Ty> },
    Struct(Vec<Ex>),
    Variant(usize, Vec<Ex>),
    /// `some(place)` where a reference that may be absent is returned.
    SomeRef(Box<Ex>),
    NoRef,
    Array(Vec<Ex>),
    Neg(Box<Ex>),
    Not(Box<Ex>),
    BitNot(Box<Ex>),
    Binary(BinOp, Box<Ex>, Box<Ex>),
    Convert(Box<Ex>),
    Truncate(Box<Ex>),
    Box(Box<Ex>),
    Copy(Box<Ex>),
    Move(Box<Ex>),
    Old(Box<Ex>),
    MutRef(Box<Ex>),
    Try(Box<Ex>),
    CatchResult(Box<Ex>),
    CatchBlock(Box<Ex>, usize, Block),
    Block(Block),
    If(Box<Ex>, Block, Option<Box<Ex>>),
    With { binds: Vec<usize>, value: Box<Ex>, body: Block, other: Option<Block> },
    Match { mode: Mode, value: Box<Ex>, arms: Vec<Arm> },
    Closure { captures: Vec<(Mode, usize)>, params: Vec<usize>, body: Block },
    Return(Option<Box<Ex>>),
    Fail(Box<Ex>),
    Break,
    Continue,
}

#[derive(Debug, Clone)]
pub enum Callee {
    Fn(String, String, Rc<Sig>),
    /// An interface method on a type parameter; the first argument decides.
    Method(String, String, Rc<Sig>),
    Value(Box<Ex>),
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub patterns: Vec<Pat>,
    pub body: Ex,
}

#[derive(Debug, Clone)]
pub enum Pat {
    Any,
    Bind(usize),
    Int(i128),
    Bool(bool),
    Str(String),
    /// The type it belongs to, the variant's index, and its parts.
    Variant(String, usize, Vec<Pat>),
}

#[derive(Debug, Default)]
pub struct Program {
    pub fns: Vec<Func>,
    pub consts: Vec<(String, Ex)>,
    pub tests: Vec<(String, Span, Vec<Local>, Block)>,
    /// Checked on one value of the type, which is local 0.
    pub invariants: Vec<(String, Vec<Local>, Ex)>,
}

impl Ex {
    /// Whether this is a reference into something else, and if so whether it is `mut`.
    pub fn lends(&self, w: &crate::types::World) -> Option<bool> {
        match &self.kind {
            ExKind::Call { callee: Callee::Fn(_, _, sig) | Callee::Method(_, _, sig), .. } => sig.lends.map(|l| l.0),
            ExKind::Try(e) | ExKind::CatchBlock(e, ..) => e.lends(w),
            _ => (w.class(&self.ty) == crate::types::Class::View).then_some(false),
        }
    }

    /// The same expression with positions removed, to compare two by shape.
    pub fn bare(&self) -> Ex {
        let mut e = self.clone();
        e.at = Span::default();
        e.children_mut(&mut |c| *c = c.bare());
        e
    }

    pub fn walk(&self, f: &mut dyn FnMut(&Ex)) {
        f(self);
        // One list of children serves both walks; the clone is of a contract clause, which is small.
        self.clone().children_mut(&mut |c| c.walk(f));
    }

    /// Direct parts, as far as a contract clause can hold them.
    fn children_mut(&mut self, f: &mut dyn FnMut(&mut Ex)) {
        match &mut self.kind {
            ExKind::Bad | ExKind::Unit | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::Local(_)
            | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef | ExKind::Break | ExKind::Continue | ExKind::Closure { .. } => {}
            ExKind::Join(es) | ExKind::Struct(es) | ExKind::Variant(_, es) | ExKind::Array(es) => es.iter_mut().for_each(f),
            ExKind::Call { args, .. } => args.iter_mut().for_each(|a| f(&mut a.1)),
            ExKind::Index(a, b) | ExKind::Range(a, b) | ExKind::Binary(_, a, b) => {
                f(a);
                f(b);
            }
            ExKind::Field(e, _) | ExKind::SomeRef(e) | ExKind::Neg(e) | ExKind::Not(e) | ExKind::BitNot(e) | ExKind::Convert(e)
            | ExKind::Truncate(e) | ExKind::Box(e) | ExKind::Copy(e) | ExKind::Move(e) | ExKind::Old(e) | ExKind::MutRef(e)
            | ExKind::Try(e) | ExKind::CatchResult(e) | ExKind::Fail(e) => f(e),
            ExKind::Return(e) => e.iter_mut().for_each(|e| f(e)),
            ExKind::CatchBlock(e, _, b) => {
                f(e);
                b.value.iter_mut().for_each(|v| f(v));
            }
            ExKind::Block(b) => b.value.iter_mut().for_each(|v| f(v)),
            ExKind::If(c, t, o) => {
                f(c);
                t.value.iter_mut().for_each(|v| f(v));
                o.iter_mut().for_each(|o| f(o));
            }
            ExKind::With { value, body, other, .. } => {
                f(value);
                body.value.iter_mut().for_each(|v| f(v));
                other.iter_mut().filter_map(|o| o.value.as_mut()).for_each(|v| f(v));
            }
            ExKind::Match { value, arms, .. } => {
                f(value);
                arms.iter_mut().for_each(|a| f(&mut a.body));
            }
        }
    }
}
