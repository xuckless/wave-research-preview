//! The tree the parser builds. It covers the whole grammar, including what 0.2 refuses later.

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub line: u32,
    pub col: u32,
    pub start: usize,
    pub end: usize,
}

impl Span {
    /// The same place where the text starts that much later.
    pub fn later_by(self, start: usize) -> Span {
        Span { start: self.start + start, end: self.end + start, ..self }
    }

    /// Where one is behind `text`, which begins here.
    pub fn past(self, text: &str) -> Span {
        let last = text.rfind('\n').map(|i| i + 1);
        let col = if last.is_some() { 1 } else { self.col };
        Span {
            line: self.line + text.matches('\n').count() as u32,
            col: col + text[last.unwrap_or(0)..].chars().count() as u32,
            start: self.start + text.len(),
            ..self
        }
    }
}

/// Prints as nothing, so that two trees print alike when only their positions differ.
impl std::fmt::Debug for Span {
    fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result {
        Ok(())
    }
}

/// How a value is passed or bound. `Read` is the default and is never written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Read,
    Mut,
    Move,
}

#[derive(Clone, Debug)]
pub struct Type {
    pub at: Span,
    pub kind: TypeKind,
}

impl Type {
    /// Without its arguments.
    pub fn name(&self) -> String {
        match &self.kind {
            TypeKind::Path(parts, _) => parts.join("."),
            TypeKind::Int(n) => n.to_string(),
            TypeKind::Fn(_) => "fn".into(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Path(Vec<String>, Vec<Type>),
    Int(i128),
    Fn(Box<FnType>),
}

/// One entry of `needs`. `await f` allows for `f` to pause; `f` alone says that it never does.
#[derive(Clone, Debug)]
pub struct Effect {
    pub wait: bool,
    pub path: Path,
}

#[derive(Clone, Debug)]
pub struct FnType {
    /// `fnptr`, or `fn` with the mode it is called by.
    pub pointer: bool,
    pub mode: Mode,
    pub params: Vec<(Mode, Type)>,
    pub ret: Option<Type>,
    pub fails: Vec<Path>,
    pub needs: Option<Vec<Effect>>,
}

#[derive(Clone, Debug)]
pub struct Path {
    pub at: Span,
    pub parts: Vec<String>,
}

impl Path {
    pub fn text(&self) -> String {
        self.parts.join(".")
    }
}

#[derive(Debug, Default)]
pub struct File {
    /// Where each comma-separated list closes. The formatter ends such a list with a comma if it covers several lines.
    pub lists: Vec<Span>,
    pub imports: Vec<Path>,
    pub items: Vec<Item>,
}

#[derive(Debug)]
pub struct Item {
    pub at: Span,
    pub public: bool,
    pub kind: ItemKind,
}

impl Item {
    /// What other items may call it.
    pub fn name(&self) -> Option<&Name> {
        match &self.kind {
            ItemKind::Type(t) => Some(&t.name),
            ItemKind::Const(name, ..) | ItemKind::Interface(name, _) => Some(name),
            ItemKind::Fn(f) | ItemKind::ExternC(_, f) => Some(&f.head.name),
            ItemKind::Impl { .. } | ItemKind::Test(..) => None,
        }
    }
}

#[derive(Debug)]
pub enum ItemKind {
    Type(TypeDef),
    Const(Name, Type, Expr),
    Interface(Name, Vec<Head>),
    Impl { generics: Vec<Generic>, interface: Path, target: Type, fns: Vec<FnDef> },
    Fn(FnDef),
    /// The language in quotes, and a function whose body is empty here.
    ExternC(Name, FnDef),
    Test(String, Block),
}

#[derive(Clone, Debug)]
pub struct Name {
    pub at: Span,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct Generic {
    pub name: Name,
    pub bounds: Vec<Path>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Plain,
    Copy,
    Linear,
    /// Laid out as in C. Of a `linear` one only C knows what is in it, and a pointer to it has to be used up.
    Extern { linear: bool },
}

#[derive(Debug)]
pub struct TypeDef {
    pub name: Name,
    pub generics: Vec<Generic>,
    pub kind: Kind,
    pub shape: Shape,
    pub derives: Vec<Name>,
    pub invariants: Vec<Expr>,
}

#[derive(Debug)]
pub struct Field {
    pub public: bool,
    pub name: Name,
    pub ty: Type,
}

#[derive(Debug)]
pub enum Shape {
    Struct(Vec<Field>),
    Enum(Vec<(Name, Vec<Type>)>),
    Id,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    Plain,
    Access,
    Iter,
    Interrupt,
    /// `pub extern fn`: what a library shows to C.
    Extern,
    /// `extern fn` without `pub`: C calls it while a call into C lasts that it was given to.
    Callback,
    /// The same with an `else`: C keeps it, and calls it with the number of a `hook`.
    Handler,
    /// Declared by `extern "c"`: its body is elsewhere.
    C,
}

impl FnKind {
    /// Whether it lends to a block, so that only `with` or `for` can call it.
    pub fn opens(self) -> bool {
        match self {
            FnKind::Access | FnKind::Iter => true,
            FnKind::Plain | FnKind::Interrupt | FnKind::Extern | FnKind::Callback | FnKind::Handler | FnKind::C => false,
        }
    }

    /// Whether C calls it back, so that its name is only good for being given to C.
    pub fn called_back(self) -> bool {
        matches!(self, FnKind::Callback | FnKind::Handler)
    }
}

#[derive(Debug)]
pub struct FnDef {
    /// Without `pub`, and without what kind of function it is.
    pub at: Span,
    pub kind: FnKind,
    pub head: Head,
    pub clauses: Vec<Clause>,
    pub fallback: Option<Expr>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct Head {
    pub name: Name,
    pub generics: Vec<Generic>,
    pub params: Vec<Param>,
    pub ret: Option<Ret>,
    pub fails: Vec<Path>,
    pub needs: Vec<Effect>,
    /// From the word `needs` to its closing brace.
    /// The `needs` clause, or where the signature ends if it says none.
    pub needs_at: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Name,
    pub mode: Mode,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct Ret {
    /// Up to where `from` stands or would stand.
    pub at: Span,
    pub mutable: bool,
    pub ty: Type,
    /// `t?`: may return nothing.
    pub optional: bool,
    /// A parameter, or a path of fields into one, as in `from p.tree.src`.
    pub from: Vec<Path>,
}

#[derive(Debug)]
pub struct Clause {
    pub at: Span,
    pub audit: bool,
    pub kind: ClauseKind,
}

#[derive(Debug)]
pub enum ClauseKind {
    Requires(Expr),
    Ensures(Expr),
    Example(Expr),
    Traps(Expr),
    Changes(Vec<Path>),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub at: Span,
    /// The closing brace, where the value leaves and owned locals end.
    pub end: Span,
    pub stmts: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub at: Span,
    pub kind: StmtKind,
}

/// How a `for` runs its items: in turn, in turn as they come from a channel, on every core, or on every core where each
/// may wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Across {
    Turn,
    Await,
    Par,
    AwaitPar,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let { mutable: bool, name: Name, ty: Option<Type>, value: Expr },
    Destructure { mutable: bool, path: Name, names: Vec<Name>, value: Expr },
    Assign { op: Option<BinOp>, place: Expr, value: Expr },
    Defer { on_error: bool, stmt: Box<Stmt> },
    Return(Option<Expr>),
    Break,
    Continue,
    Fail(Expr),
    Yield(bool, Expr),
    Assert(Expr),
    For { across: Across, binds: Vec<Bind>, seq: Expr, body: Block },
    While(Expr, Block),
    MutRef(Expr),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Bind {
    pub mutable: bool,
    pub name: Name,
}

/// Whether a call may pause, and where its frame then lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wait {
    No,
    /// `await f()`: inside the caller's frame.
    Inside,
    /// `await box f()`: on the heap, since its size is not known.
    Boxed,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub at: Span,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i128),
    Float(f64),
    Char(u32),
    Bool(bool),
    Str(Vec<Part>),
    Hole,
    Name(String),
    Field(Box<Expr>, Name),
    Index(Box<Expr>, Vec<Bracket>),
    Call(Box<Expr>, Vec<Arg>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `a <= x < b`, with `x` worked out once.
    Between(Box<Expr>, BinOp, Box<Expr>, BinOp, Box<Expr>),
    Catch(Box<Expr>, Name, Block),
    /// `f() else { … }`: what the call gives, or the block where it fails or gives `none`.
    Else(Box<Expr>, Block),
    Block(Block),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    With { binds: Vec<Bind>, value: Box<Expr>, body: Block, other: Option<Block> },
    Match { mode: Mode, value: Box<Expr>, arms: Vec<Arm> },
    Closure { captures: Vec<(Mode, Name)>, params: Vec<Param>, body: Block },
    Array(Vec<Expr>),
    Quant { all: bool, name: Name, range: Box<Expr>, body: Box<Expr> },
    /// `size` stands in the brackets of `nursery[4] n`.
    Nursery { name: Name, size: Option<i128>, within: Option<Box<Expr>>, body: Block },
}

/// What stands between `[ ]`. Names decide later whether an expression is really a type.
#[derive(Clone, Debug)]
pub enum Bracket {
    Expr(Expr),
    Type(Type),
    /// `v[a..]`: from there to the end of what is sliced.
    From(Expr),
}

#[derive(Clone, Debug)]
pub enum Part {
    Text(String),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Arg {
    pub label: Option<Name>,
    pub mutable: bool,
    pub value: Expr,
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub patterns: Vec<Pattern>,
    pub body: Stmt,
}

#[derive(Clone, Debug)]
pub struct Pattern {
    pub at: Span,
    pub kind: PatternKind,
}

#[derive(Clone, Debug)]
pub enum PatternKind {
    Any,
    Int(i128),
    /// None matches one, so its number is of no use.
    Float,
    Bool(bool),
    Str(String),
    /// A binding or a variant without data; the matched type decides.
    Name(String),
    Variant(Path, Vec<Pattern>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
    Try,
    Await,
    Box,
    Copy,
    Move,
    Catch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Range,
    Add,
    Sub,
    AddWrap,
    SubWrap,
    BitOr,
    BitXor,
    Mul,
    Div,
    Rem,
    MulWrap,
    BitAnd,
    Shl,
    Shr,
}
