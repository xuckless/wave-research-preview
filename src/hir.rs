//! The typed tree: every name resolved, every implicit step written out. Later phases read only this.

use crate::ast::{BinOp, FnKind, Mode, Span, Wait};
use crate::embed::Embedded;
use crate::source::apart;
use crate::table::Table;
use crate::types::{Sig, Ty, World};
use std::collections::HashMap;
use std::sync::Arc;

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

#[derive(Debug, Clone)]
pub struct Func {
    pub public: bool,
    /// `geo.shapes` for a function in `geo/shapes.wave`, "" for one in the first file, and `shape for square` for an
    /// implementation, with full names.
    pub module: String,
    pub name: String,
    pub at: Span,
    pub sig: Arc<Sig>,
    /// Parameters come first.
    pub locals: Vec<Local>,
    /// The plain clauses, which every build checks.
    pub requires: Vec<Ex>,
    pub ensures: Vec<Ex>,
    /// The `audit` clauses, which only `check`, tests and audit builds do.
    pub audit_requires: Vec<Ex>,
    pub audit_ensures: Vec<Ex>,
    /// The local that stands for `result` in `ensures`.
    pub result: usize,
    pub examples: Vec<Example>,
    /// The parameter and field path of everything `changes` lists, or `None` without such a clause.
    pub changes: Option<Vec<(usize, Vec<usize>)>>,
    /// What C gets of a handler that cannot have the state.
    pub fallback: Option<Ex>,
    pub body: Block,
}

impl Func {
    /// Whether the invariants of the type `name` are checked when this hands one back or had `mut` access to one. Another
    /// module cannot break them.
    pub fn guards(&self, w: &World, name: &str) -> bool {
        (self.public || self.sig.kind != FnKind::Plain) && apart(name).0 == w.source.module(self.at)
    }

    /// The types with an invariant to check here that a value of `ty` may hold, itself among them. `heap` says whether
    /// blocks on the heap are looked into, as a build with `--audit` does.
    pub fn guarded(&self, w: &World, p: &Program, ty: &Ty, heap: bool) -> Vec<Ty> {
        let (mut todo, mut seen) = (vec![ty.clone()], Vec::new());
        while let Some(ty) = todo.pop() {
            if !seen.contains(&ty) {
                todo.extend(w.contents(&ty, heap));
                seen.push(ty);
            }
        }
        seen.retain(|t| p.invariants.iter().any(|i| t.is(&i.0) && self.guards(w, &i.0)));
        seen
    }
}

#[derive(Debug, Clone)]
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
    /// Ends a `test` that failed, and says why.
    Failed(Ex),
    /// With `turns` it shares a counter with other loops over the same, and does only the items whose number it draws.
    For { binds: Vec<usize>, seq: Ex, body: Block, turns: Option<Ex> },
    While(Ex, Block),
    /// `par for`: calls the closure `item`, which captures nothing, for each item of `seq`, on any thread and in any order.
    Par { seq: Ex, item: Ex },
    /// `await par for`: `run` is a nursery of `HANDS` tasks, which share one loop with the counter `next`. That loop goes
    /// over what `over` names: the two ends of a range, or the place that `seq` lends.
    AwaitPar { seq: Ex, over: Vec<usize>, next: usize, run: Ex },
    /// Lends a place, or hands over a value, to the block of the `with` or `for` that called this function.
    Yield(Ex),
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
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    /// A file of the package, only as the whole value of a constant.
    File(Embedded),
    Join(Vec<Ex>),
    Local(usize),
    /// By full name, as in `World::items`.
    Const(String),
    FnName(String),
    Field(Box<Ex>, usize),
    Index(Box<Ex>, Box<Ex>),
    Range(Box<Ex>, Box<Ex>),
    /// `types` stand for the type parameters of the callee, in order. `heap` says that a function which is called or given
    /// here may take its frame from the heap, though there is no `box`.
    Call { callee: Callee, types: Vec<Ty>, args: Vec<(Mode, Ex)>, fails: Vec<Ty>, wait: Wait, heap: bool },
    Struct(Vec<Ex>),
    Variant(usize, Vec<Ex>),
    /// `some(place)` where a reference that may be absent is returned.
    SomeRef(Box<Ex>),
    NoRef,
    /// An `array`, or a `vec` where one is wanted.
    Array(Vec<Ex>),
    Neg(Box<Ex>),
    Not(Box<Ex>),
    BitNot(Box<Ex>),
    Binary(BinOp, Box<Ex>, Box<Ex>),
    Convert(Box<Ex>),
    Truncate(Box<Ex>),
    Box(Box<Ex>),
    /// `dyn[shape](x)`: boxes a value together with its methods.
    Dyn(Box<Ex>),
    Copy(Box<Ex>),
    Move(Box<Ex>),
    Old(Box<Ex>),
    MutRef(Box<Ex>),
    Try(Box<Ex>),
    CatchResult(Box<Ex>),
    /// The end of what is sliced, only as the second end of a range between brackets. Both engines know the length there.
    End,
    CatchBlock(Box<Ex>, usize, Block),
    Block(Block),
    If(Box<Ex>, Block, Option<Box<Ex>>),
    With { binds: Vec<usize>, value: Box<Ex>, body: Block, other: Option<Block> },
    /// What a `with` holds for its block: each of these mutexes. It stands nowhere else.
    Lock(Vec<Ex>),
    Match { mode: Mode, value: Box<Ex>, arms: Vec<Arm> },
    /// `all i in 0..n: body`, or `any`. Its block holds one condition.
    Quant { all: bool, bind: usize, range: Box<Ex>, body: Block },
    /// `name` is a local that only `Spawn` speaks of. It fails with the first of `fails` that its block or a task ends in,
    /// or with `timed_out`. `size` is how many tasks it has room for, or `None` for one that grows.
    Nursery { name: usize, size: Option<usize>, within: Option<Box<Ex>>, body: Block, fails: Vec<Ty> },
    /// Starts a closure as a task of the nursery with that name. One with a `size` may have to wait for a place.
    /// `times` is how many tasks do the same.
    Spawn { nursery: usize, task: Box<Ex>, wait: Wait, times: usize },
    /// `locals` is where the locals declared inside start and end. Parameters come first, then one for each `move`
    /// capture, in the order of `captures`; `params` lists both.
    Closure { captures: Vec<(Mode, usize)>, params: Vec<usize>, locals: (usize, usize), body: Block },
    Return(Option<Box<Ex>>),
    Fail(Box<Ex>),
    Break,
    Continue,
}

#[derive(Debug, Clone)]
pub enum Callee {
    Fn(String, String, Arc<Sig>),
    /// An interface method on a type parameter; the first argument decides.
    Method(String, String, Arc<Sig>),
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
    /// A name that refers to what it matched, or takes it.
    Bind(usize),
    /// A name that gets a copy before the arm begins, so that the arm may change what was matched.
    Copied(usize),
    Int(i128),
    Bool(bool),
    Str(String),
    /// The type it belongs to, the variant's index, and its parts.
    Variant(String, usize, Vec<Pat>),
}

#[derive(Debug, Default, Clone)]
pub struct Program {
    /// How many of the findings of `check` were made item by item, before it looks at the program as a whole.
    pub said_in_items: usize,
    pub fns: Vec<Func>,
    /// Where each of them stands, by module and name.
    places: Table<String, Table<String, usize>>,
    pub consts: Vec<(String, Vec<Local>, Ex)>,
    pub tests: Vec<(String, Span, Vec<Local>, Block)>,
    /// Checked on one value of the type, which is local 0.
    pub invariants: Vec<(String, Vec<Local>, Ex)>,
    /// Whether anything in it needs the runtime of tasks: a nursery, a channel, a signal or a timer.
    pub tasks: bool,
    /// Whether several threads may run it at the same time, in the items of a `par for`.
    pub par: bool,
    /// Whether several threads may have tasks, in an `await par for`, or wake those of another, from a handler that sends.
    pub across: bool,
    /// Whether its tasks may wait for what is outside of it: a socket, a file, or C that waits.
    pub io: bool,
    /// Whether it has functions that C may call back, from any thread.
    pub called_back: bool,
    /// Whether it calls `fs.read_at`, so that a file stays open when all of it was read.
    pub reads_at: bool,
    /// Whether it calls anything of `proc`.
    pub proc: bool,
    /// What each arm of an `if`, `match` or `with` drops when it has ended, because another arm gave it away: `_ = move x`
    /// for each, by where the whole stands and the number of the arm. An `else` that nobody wrote is an arm too.
    pub let_go: LetGo,
    /// Whether any of its tasks awaits an `isolate.run`, so that a helper thread may do the work.
    pub away: bool,
    /// Whether it calls `isolate.run`.
    pub isolates: bool,
    /// Whether any of that work waits. Then there are tasks, if only the main one.
    pub stays: bool,
    /// How the C that is written names each C function for the linker, which may know it by another name than its header.
    pub symbols: HashMap<String, String>,
}

pub type LetGo = HashMap<(Span, usize), Vec<St>>;

impl Program {
    pub fn let_go(&self, at: Span, arm: usize) -> &[St] {
        self.let_go.get(&(at, arm)).map_or(&[], |s| s)
    }

    pub fn find(&self, module: &str, name: &str) -> Option<&Func> {
        Some(&self.fns[*self.places.get(module)?.get(name)?])
    }

    /// Leaves out the functions that `which` does not name, and notes where the others stand.
    pub fn keep(&mut self, which: impl FnMut(&Func) -> bool) {
        self.fns.retain(which);
        self.places.clear();
        for (i, f) in self.fns.iter().enumerate() {
            self.places.entry(f.module.clone()).or_default().insert(f.name.clone(), i);
        }
    }
}

impl Pat {
    /// The locals it binds.
    pub fn names<'a>(&'a self, out: &mut Vec<&'a usize>) {
        match self {
            Pat::Bind(i) | Pat::Copied(i) => out.push(i),
            Pat::Variant(_, _, parts) => parts.iter().for_each(|p| p.names(out)),
            Pat::Any | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => {}
        }
    }

    /// Whether some name in it refers to what it matched.
    pub fn refers(&self) -> bool {
        match self {
            Pat::Bind(_) => true,
            Pat::Variant(_, _, parts) => parts.iter().any(Pat::refers),
            Pat::Any | Pat::Copied(_) | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => false,
        }
    }
}

impl Func {
    pub fn all_requires(&self) -> impl Iterator<Item = &Ex> {
        self.requires.iter().chain(&self.audit_requires)
    }

    pub fn clauses(&self) -> impl Iterator<Item = &Ex> {
        self.all_requires().chain(self.all_ensures())
    }

    pub fn all_ensures(&self) -> impl Iterator<Item = &Ex> {
        self.ensures.iter().chain(&self.audit_ensures)
    }
}

impl Ex {
    /// Whether this is a reference into something else, and if so whether it is `mut`.
    pub fn lends(&self, w: &crate::types::World) -> Option<bool> {
        match &self.kind {
            ExKind::Call { callee: Callee::Fn(_, _, sig) | Callee::Method(_, _, sig), .. } => sig.lends.map(|l| l.0),
            ExKind::Try(e) | ExKind::CatchBlock(e, ..) => e.lends(w),
            _ if self.ty.changes_hands() => None,
            _ => (w.class(&self.ty) == crate::types::Class::View).then_some(false),
        }
    }

    /// Whether nobody else has this value: no variable or constant holds it, and it refers to nothing.
    pub fn fresh(&self, w: &crate::types::World) -> bool {
        self.tails().iter().all(|e| match &e.kind {
            ExKind::Bad | ExKind::Local(_) | ExKind::Const(_) | ExKind::Field(..) | ExKind::Index(..) => false,
            ExKind::CatchBlock(call, _, body) => call.fresh(w) && body.value.iter().all(|v| v.fresh(w)),
            _ => e.lends(w).is_none(),
        })
    }

    /// Whether what this opens may not be referred to after the block: something then still runs or is given back.
    pub fn pins(&self) -> bool {
        self.opens().is_some() || matches!(self.kind, ExKind::Lock(_))
    }

    /// The signature of the `access fn` or `iter fn` that this calls.
    pub fn opens(&self) -> Option<&Sig> {
        match &self.kind {
            ExKind::Call { callee: Callee::Fn(_, _, sig), .. } if sig.kind.opens() => Some(sig),
            ExKind::Try(e) | ExKind::CatchBlock(e, ..) => e.opens(),
            _ => None,
        }
    }

    /// The value of this leaves the function. Where it comes from one of several arms, each of them returns its own, so
    /// that no path meets another and each drops what it still has.
    pub fn leaves_by_arms(&mut self) {
        fn end(b: &mut Block) {
            b.value.iter_mut().for_each(|v| v.returns());
        }
        // A function that gives nothing only ends here.
        if self.ty.is("unit") {
            return;
        }
        match &mut self.kind {
            ExKind::Block(b) => return b.value.iter_mut().for_each(|v| v.leaves_by_arms()),
            // What the call gives still comes from here.
            ExKind::CatchBlock(_, _, body) => return end(body),
            ExKind::If(_, then, Some(other)) => {
                end(then);
                other.returns();
            }
            ExKind::With { body, other, .. } => [body].into_iter().chain(other).for_each(end),
            ExKind::Match { arms, .. } => arms.iter_mut().for_each(|a| a.body.returns()),
            _ => return,
        }
        self.ty = Ty::Never;
    }

    fn returns(&mut self) {
        self.leaves_by_arms();
        if self.ty != Ty::Never {
            let value = std::mem::replace(self, Ex { at: self.at, ty: Ty::Never, kind: ExKind::Bad });
            self.kind = ExKind::Return(Some(Box::new(value)));
        }
    }

    /// How many ways go through it that meet again.
    pub fn arms(&self) -> usize {
        match &self.kind {
            ExKind::Match { arms, .. } => arms.len(),
            ExKind::If(..) | ExKind::With { .. } => 2,
            _ => 0,
        }
    }

    /// The expressions this one may take its value from: the ends of its branches, or itself.
    pub fn tails(&self) -> Vec<&Ex> {
        fn end(b: &Block) -> Vec<&Ex> {
            b.value.iter().flat_map(|v| v.tails()).collect()
        }
        match &self.kind {
            ExKind::Block(b) | ExKind::Nursery { body: b, .. } => end(b),
            ExKind::If(_, then, other) => end(then).into_iter().chain(other.iter().flat_map(|o| o.tails())).collect(),
            ExKind::Match { arms, .. } => arms.iter().flat_map(|a| a.body.tails()).collect(),
            ExKind::With { body, other, .. } => end(body).into_iter().chain(other.iter().flat_map(end)).collect(),
            _ => vec![self],
        }
    }

    /// The same, also behind what passes a value on.
    pub fn origins(&self) -> Vec<&Ex> {
        self.tails().into_iter().flat_map(|e| match &e.kind {
            ExKind::Move(e) | ExKind::Copy(e) | ExKind::Try(e) => e.origins(),
            ExKind::CatchBlock(e, _, b) => e.origins().into_iter().chain(b.value.iter().flat_map(|v| v.origins())).collect(),
            _ => vec![e],
        }).collect()
    }

    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Ex)) {
        f(self);
        let mut parts: Vec<&'a Ex> = Vec::new();
        self.parts(&mut parts);
        parts.into_iter().for_each(|p| p.walk(f));
    }

    /// Whether the code waits here, outside its closures.
    fn waits(&self) -> bool {
        let mut parts = Vec::new();
        match &self.kind {
            ExKind::Closure { .. } => return false,
            ExKind::Nursery { .. } | ExKind::Call { wait: Wait::Inside | Wait::Boxed, .. } | ExKind::Spawn { wait: Wait::Inside, .. } => return true,
            _ => self.parts(&mut parts),
        }
        parts.into_iter().any(Ex::waits)
    }

    /// The expressions directly inside this one, and in the body of a closure.
    pub fn parts<'a>(&'a self, out: &mut Vec<&'a Ex>) {
        match &self.kind {
            ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Local(_)
            | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef | ExKind::Break | ExKind::Continue => {}
            ExKind::Join(es) | ExKind::Lock(es) | ExKind::Struct(es) | ExKind::Variant(_, es) | ExKind::Array(es) => out.extend(es),
            ExKind::Call { callee, args, .. } => {
                out.extend(args.iter().map(|a| &a.1));
                if let Callee::Value(f) = callee {
                    out.push(f);
                }
            }
            ExKind::Index(a, b) | ExKind::Range(a, b) | ExKind::Binary(_, a, b) => out.extend([&**a, &**b]),
            ExKind::Field(e, _) | ExKind::SomeRef(e) | ExKind::Neg(e) | ExKind::Not(e) | ExKind::BitNot(e) | ExKind::Convert(e)
            | ExKind::Truncate(e) | ExKind::Box(e) | ExKind::Dyn(e) | ExKind::Copy(e) | ExKind::Move(e) | ExKind::Old(e) | ExKind::MutRef(e)
            | ExKind::Try(e) | ExKind::CatchResult(e) | ExKind::Fail(e) | ExKind::Spawn { task: e, .. } => out.push(e),
            ExKind::Return(e) => out.extend(e.as_deref()),
            ExKind::CatchBlock(e, _, b) => {
                out.push(e);
                b.parts(out);
            }
            ExKind::Block(b) | ExKind::Closure { body: b, .. } => b.parts(out),
            ExKind::Nursery { within, body, .. } => {
                out.extend(within.as_deref());
                body.parts(out);
            }
            ExKind::Quant { range, body, .. } => {
                out.push(range);
                body.parts(out);
            }
            ExKind::If(c, t, o) => {
                out.push(c);
                t.parts(out);
                out.extend(o.as_deref());
            }
            ExKind::With { value, body, other, .. } => {
                out.push(value);
                body.parts(out);
                other.iter().for_each(|o| o.parts(out));
            }
            ExKind::Match { value, arms, .. } => {
                out.push(value);
                out.extend(arms.iter().map(|a| &a.body));
            }
        }
    }

    /// The locals of the function around it that a closure refers to, each once. What it takes along is its own.
    pub fn outside(&self) -> Vec<usize> {
        let ExKind::Closure { captures, locals: (first, _), body, .. } = &self.kind else { return vec![] };
        let named = body.exprs().into_iter().filter_map(|e| if let ExKind::Local(i) = e.kind { Some(i) } else { None });
        let mut found: Vec<usize> = Vec::new();
        for i in captures.iter().filter(|c| c.0 == Mode::Mut).map(|c| c.1).chain(named) {
            if i < *first && !found.contains(&i) {
                found.push(i);
            }
        }
        found
    }

    /// The same without the `move` in front.
    pub fn moved(&self) -> &Ex {
        if let ExKind::Move(e) = &self.kind { e } else { self }
    }

    /// The blocks directly inside this one, and the body of a closure. The arms of a `match` are expressions.
    pub fn blocks(&self) -> Vec<&Block> {
        match &self.kind {
            ExKind::Block(b) | ExKind::CatchBlock(_, _, b) | ExKind::Closure { body: b, .. } | ExKind::Nursery { body: b, .. } | ExKind::Quant { body: b, .. } | ExKind::If(_, b, _) => vec![b],
            ExKind::With { body, other, .. } => [body].into_iter().chain(other).collect(),
            _ => vec![],
        }
    }
}

impl Block {
    /// Every expression inside, however deep.
    pub fn exprs(&self) -> Vec<&Ex> {
        let (mut parts, mut out) = (Vec::new(), Vec::new());
        self.parts(&mut parts);
        parts.into_iter().for_each(|p| p.walk(&mut |x| out.push(x)));
        out
    }

    /// Every statement inside, however deep.
    pub fn statements(&self) -> Vec<&St> {
        let mut out = Vec::new();
        self.own_statements(&mut out);
        self.exprs().into_iter().flat_map(Ex::blocks).for_each(|b| b.own_statements(&mut out));
        out
    }

    /// Those that are not inside an expression.
    fn own_statements<'a>(&'a self, out: &mut Vec<&'a St>) {
        for s in &self.stmts {
            let mut s = s;
            out.push(s);
            while let StKind::Defer { stmt, .. } = &s.kind {
                s = stmt;
                out.push(s);
            }
            if let StKind::For { body, .. } | StKind::While(_, body) = &s.kind {
                body.own_statements(out);
            }
        }
    }

    /// Whether a loop runs anywhere inside.
    pub fn loops(&self) -> bool {
        self.statements().iter().any(|s| matches!(s.kind, StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. }))
    }

    /// Whether anything in it may pause, outside its closures.
    pub fn waits(&self) -> bool {
        let mut parts = Vec::new();
        self.parts(&mut parts);
        parts.into_iter().any(Ex::waits)
    }

    pub fn parts<'a>(&'a self, out: &mut Vec<&'a Ex>) {
        self.stmts.iter().for_each(|s| s.parts(out));
        out.extend(self.value.as_deref());
    }
}

/// The local for the place of an item, where a loop over `seq` names one in front of the item. A map has two names of its own.
pub fn place_of(binds: &[usize], seq: &Ex) -> Option<usize> {
    (binds.len() == 2 && !crate::check::peel(&seq.ty).is("map")).then(|| binds[0])
}

/// How many items of an `await par for` one thread has under way.
pub const HANDS: usize = 4;

impl St {
    /// The loop that the tasks of an `await par for` share: where its locals start, what it binds, what it goes over, and
    /// its body.
    pub fn shared(run: &Ex) -> (usize, &[usize], &Ex, &Block) {
        let nursery = if let ExKind::Try(n) = &run.kind { n } else { run };
        let ExKind::Nursery { body, .. } = &nursery.kind else { unreachable!("the checker made one") };
        let StKind::Do(Ex { kind: ExKind::Spawn { task, .. }, .. }) = &body.stmts[0].kind else { unreachable!("the checker made one") };
        let ExKind::Closure { locals: (first, _), body, .. } = &task.kind else { unreachable!("the checker made one") };
        let StKind::For { binds, seq, body, .. } = &body.stmts[0].kind else { unreachable!("the checker made one") };
        (*first, binds, seq, body)
    }

    /// What this moves, its own locals included. An `errdefer` is switched off once one of them is gone.
    pub fn takes(&self) -> Vec<usize> {
        let (mut out, mut parts) = (Vec::new(), Vec::new());
        self.parts(&mut parts);
        for p in parts {
            p.walk(&mut |x| match &x.kind {
                ExKind::Move(inner) => out.extend(if let ExKind::Local(i) = inner.kind { Some(i) } else { None }),
                ExKind::Closure { captures, .. } => out.extend(captures.iter().filter(|c| c.0 == Mode::Move).map(|c| c.1)),
                _ => {}
            });
        }
        out
    }

    /// Whether anything in it may pause.
    pub fn waits(&self) -> bool {
        let mut parts = Vec::new();
        self.parts(&mut parts);
        parts.into_iter().any(Ex::waits)
    }

    fn parts<'a>(&'a self, out: &mut Vec<&'a Ex>) {
        match &self.kind {
            StKind::Let(_, e) | StKind::Destructure(_, e) | StKind::Do(e) | StKind::Discard(e) | StKind::Assert(e) | StKind::Failed(e) | StKind::Yield(e) => out.push(e),
            StKind::Assign(_, a, b) => out.extend([a, b]),
            StKind::Defer { stmt, .. } => stmt.parts(out),
            StKind::For { seq: e, body, turns, .. } => {
                out.push(e);
                out.extend(turns);
                body.parts(out);
            }
            StKind::While(e, body) => {
                out.push(e);
                body.parts(out);
            }
            StKind::Par { seq, item: run } | StKind::AwaitPar { seq, run, .. } => out.extend([seq, run]),
        }
    }
}
