//! Tokens to tree: recursive descent, two tokens of lookahead, no backtracking.

use crate::ast::*;
use crate::diag::{Class, Diag, Edit};
use crate::lex::{DEEP, FREE, RAW_HINT, Tok, Token, brace_meant, character, lex, too_deep, value};

type Res<T> = Result<T, Diag>;

/// Binary operators, loosest first. `chains` is false where `a < b < c` would mislead.
const LEVELS: &[(bool, &[(&str, BinOp)])] = &[
    (true, &[("or", BinOp::Or)]),
    (true, &[("and", BinOp::And)]),
    (false, &[("==", BinOp::Eq), ("!=", BinOp::Ne), ("<", BinOp::Lt), ("<=", BinOp::Le), (">", BinOp::Gt), (">=", BinOp::Ge)]),
    (false, &[("..", BinOp::Range)]),
    (true, &[("+", BinOp::Add), ("-", BinOp::Sub), ("+%", BinOp::AddWrap), ("-%", BinOp::SubWrap), ("|", BinOp::BitOr), ("^", BinOp::BitXor)]),
    (true, &[("*", BinOp::Mul), ("/", BinOp::Div), ("%", BinOp::Rem), ("*%", BinOp::MulWrap), ("&", BinOp::BitAnd), ("<<", BinOp::Shl), (">>", BinOp::Shr)]),
];
/// `not` binds looser than comparisons and tighter than `and`.
const NOT_LEVEL: usize = 2;
const RANGE_LEVEL: usize = 3;

const PREFIX: &[(&str, UnOp)] = &[
    ("-", UnOp::Neg), ("~", UnOp::BitNot), ("try", UnOp::Try), ("await", UnOp::Await), ("box", UnOp::Box),
    ("copy", UnOp::Copy), ("move", UnOp::Move), ("catch", UnOp::Catch),
];

const OPENED: &str = "what an `option` holds is taken out by `match f() { some(x) => x, none => return none }`, or whatever leaves instead, and `f() else { … }` says the same in braces; `try f()` passes on a failure";
const IN_BRACES: &str = "this is a statement; where a value stands, put it in braces: `{ … }`";
const ASSIGN: &[(&str, Option<BinOp>)] = &[
    ("=", None), ("+=", Some(BinOp::Add)), ("-=", Some(BinOp::Sub)), ("*=", Some(BinOp::Mul)), ("/=", Some(BinOp::Div)),
    ("%=", Some(BinOp::Rem)), ("+%=", Some(BinOp::AddWrap)), ("-%=", Some(BinOp::SubWrap)), ("*%=", Some(BinOp::MulWrap)),
    ("|=", Some(BinOp::BitOr)), ("&=", Some(BinOp::BitAnd)), ("^=", Some(BinOp::BitXor)), ("<<=", Some(BinOp::Shl)),
    (">>=", Some(BinOp::Shr)),
];

/// `if v is p { a } else { b }`, which is `match v { p => { a }, _ => { b } }`.
fn one_pattern(lent: bool, value: Expr, pattern: Pattern, then: Block, other: Option<Box<Expr>>) -> ExprKind {
    let (mode, value) = match value.kind {
        ExprKind::Unary(UnOp::Move, taken) => (Mode::Move, *taken),
        kind => (if lent { Mode::Mut } else { Mode::Read }, Expr { kind, ..value }),
    };
    let end = then.end;
    let arm = |pattern, body: Expr| Arm { patterns: vec![pattern], body: Stmt { at: body.at, kind: StmtKind::Expr(body) } };
    let other = other.map_or_else(|| Expr { at: end, kind: ExprKind::Block(Block { at: end, end, stmts: vec![] }) }, |e| *e);
    let rest = Pattern { at: pattern.at, kind: PatternKind::Any };
    let then = Expr { at: then.at, kind: ExprKind::Block(then) };
    ExprKind::Match { mode, value: Box::new(value), arms: vec![arm(pattern, then), arm(rest, other)] }
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    i: usize,
    lists: Vec<Span>,
    /// How many levels stand around this place.
    deep: usize,
    /// How many are in the tallest thing read since `level` was last entered.
    tall: usize,
    /// Mistakes whose meaning is plain, so parsing goes on behind them.
    slips: Vec<Diag>,
}

/// Parses a whole file, and keeps its tokens for the check on later features.
pub fn parse(src: &str) -> Res<(File, Vec<Token>)> {
    parse_all(src, Span { line: 1, col: 1, start: 0, end: src.len() }).map_err(|mut found| found.swap_remove(0))
}

/// The same for the file at `at` in `src`, with every mistake that can be told apart, in order.
pub fn parse_all(src: &str, at: Span) -> Result<(File, Vec<Token>), Vec<Diag>> {
    let mut slips = Vec::new();
    let toks = match lex(src, at, &mut slips) {
        Ok(toks) => toks,
        Err(d) => {
            slips.push(d);
            return Err(slips);
        }
    };
    let mut p = Parser { src, toks, i: 0, lists: Vec::new(), deep: 0, tall: 0, slips };
    let file = p.file();
    let mut found = p.slips;
    match file {
        Ok(file) if found.is_empty() => Ok((file, p.toks)),
        Ok(_) => Err(found),
        Err(d) => {
            found.push(d);
            Err(found)
        }
    }
}

impl Parser<'_> {
    // ---- tokens

    fn at(&self) -> Span {
        self.toks[self.i].at
    }
    fn is(&self, s: &str) -> bool {
        match &self.toks[self.i].tok {
            Tok::Sym(t) => *t == s,
            Tok::Name(n) => n == s && FREE.contains(&s),
            _ => false,
        }
    }
    fn next_is(&self, s: &str) -> bool {
        matches!(self.toks.get(self.i + 1), Some(Token { tok: Tok::Sym(t), .. }) if *t == s)
    }
    fn one_of(&self, set: &[&str]) -> bool {
        set.iter().any(|s| self.is(s))
    }
    fn opt(&mut self, s: &str) -> bool {
        let hit = self.is(s);
        if hit && let Some(word) = FREE.iter().find(|word| **word == s) {
            self.toks[self.i].tok = Tok::Sym(word);
        }
        self.i += usize::from(hit);
        hit
    }
    /// Takes the operator at hand if the table has it.
    fn pick<T: Copy>(&mut self, table: &[(&str, T)]) -> Option<T> {
        let (s, hit) = table.iter().find(|(s, _)| self.is(s))?;
        self.opt(s);
        Some(*hit)
    }
    fn fail<T>(&self, want: &str) -> Res<T> {
        let t = &self.toks[self.i];
        let found = match &t.tok {
            Tok::Newline => "the end of the line".to_string(),
            Tok::End => "the end of the file".to_string(),
            _ => format!("`{}`", &self.src[t.at.start..t.at.end]),
        };
        Err(Diag::new("E0002", t.at, format!("expected {want}, found {found}")))
    }
    fn tuple(&self) -> Diag {
        let mut d = Diag::new("E0002", self.at(), "there are no tuples; values that belong together are a `struct`".into());
        d.hint("write `type pair = struct { a: i64, b: i64 }`, build it with `pair(a: 1, b: 2)`, and read `x.a`");
        d
    }
    fn eat(&mut self, s: &str) -> Res<Span> {
        let at = self.at();
        if self.opt(s) { Ok(at) } else { self.fail(&format!("`{s}`")) }
    }
    fn name(&mut self) -> Res<Name> {
        let text = match &self.toks[self.i].tok {
            Tok::Name(text) => text,
            Tok::Sym(k) if k.starts_with(char::is_alphabetic) => {
                return Err(Diag::new("E0002", self.at(), format!("`{k}` is a word of the language, so it cannot be a name")));
            }
            _ => return self.fail("a name"),
        };
        let name = Name { at: self.at(), text: text.clone() };
        self.i += 1;
        Ok(name)
    }
    fn newlines(&mut self) {
        while self.toks[self.i].tok == Tok::Newline {
            self.i += 1;
        }
    }
    /// From `from` to the last token taken.
    fn since(&self, from: Span) -> Span {
        Span { end: self.toks[self.i.saturating_sub(1)].at.end.max(from.end), ..from }
    }
    /// Reads something that is `more` levels further in than what it is read for.
    fn level<T>(&mut self, more: usize, one: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let before = std::mem::take(&mut self.tall);
        self.deep += more;
        self.fits()?;
        let read = one(self)?;
        self.deep -= more;
        self.tall = before.max(self.tall + more);
        Ok(read)
    }
    /// Reads what stands in brackets behind a value, which is a level further in. `grown` counts it into the height of the
    /// whole, but only on the way back, and by then any number of them would have filled the stack.
    fn within<T>(&mut self, one: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        self.deep += 1;
        self.fits()?;
        let read = one(self)?;
        self.deep -= 1;
        Ok(read)
    }
    /// What was just read becomes a part of something that begins where it does, as `a` and then `a + b` in `a + b + c`.
    fn grown(&mut self) -> Res<()> {
        self.tall += 1;
        self.fits()
    }
    fn fits(&self) -> Res<()> {
        if self.deep + self.tall > DEEP { Err(too_deep(self.at())) } else { Ok(()) }
    }
    /// Whether the line ends without the comma that it needs, because the next one is an arm of a `match` or a field.
    fn forgot_comma(&mut self) -> bool {
        let ahead = &self.toks[self.i..];
        let next = ahead.iter().position(|t| t.tok != Tok::Newline).unwrap_or(0);
        let mut line = ahead[next..].iter().take_while(|t| t.tok != Tok::Newline);
        let field = matches!(ahead[next..], [Token { tok: Tok::Name(_), .. }, Token { tok: Tok::Sym(":"), .. }, ..]);
        let forgot = next > 0 && (field || line.any(|t| t.tok == Tok::Sym("=>")));
        if forgot {
            let last = self.toks[self.i - 1].at;
            let mut d = Diag::new("E0002", last, "a `,` is missing at the end of this line".into());
            d.fix(Class::Mechanical, "put a `,` there", vec![Edit::after(last, ",")]);
            self.slips.push(d);
            self.newlines();
        }
        forgot
    }
    /// Comma-separated, up to `close`; a trailing comma is allowed.
    fn list<T>(&mut self, close: &str, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = Vec::new();
        self.newlines();
        while !self.is(close) {
            out.push(one(self)?);
            if self.forgot_comma() {
                continue;
            }
            self.newlines();
            if !self.opt(",") {
                break;
            }
            self.newlines();
        }
        let at = self.eat(close)?;
        self.lists.push(at);
        Ok(out)
    }
    /// One or more, with `sep` between.
    fn chain<T>(&mut self, sep: &str, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = vec![one(self)?];
        while self.opt(sep) {
            out.push(one(self)?);
        }
        Ok(out)
    }
    fn path(&mut self) -> Res<Path> {
        let at = self.at();
        let parts = self.chain(".", |p| p.name())?.into_iter().map(|n| n.text).collect();
        Ok(Path { at: self.since(at), parts })
    }
    /// `any` and `par` are keywords that also name a bound and an effect.
    fn path_or(&mut self, word: &str) -> Res<Path> {
        let at = self.at();
        if self.opt(word) { Ok(Path { at, parts: vec![word.into()] }) } else { self.path() }
    }
    fn mode(&mut self) -> Mode {
        self.pick(&[("mut", Mode::Mut), ("move", Mode::Move)]).unwrap_or(Mode::Read)
    }

    // ---- items

    fn file(&mut self) -> Res<File> {
        let (mut imports, mut items) = (Vec::new(), Vec::new());
        self.newlines();
        while self.toks[self.i].tok != Tok::End {
            if self.opt("import") {
                imports.push(self.path()?);
            } else {
                let at = self.at();
                let public = self.opt("pub");
                let kind = self.item(public)?;
                items.push(Item { at: self.since(at), public, kind });
            }
            if !matches!(self.toks[self.i].tok, Tok::Newline | Tok::End) {
                return self.fail("the end of the item");
            }
            self.newlines();
        }
        Ok(File { lists: std::mem::take(&mut self.lists), imports, items })
    }

    fn item(&mut self, public: bool) -> Res<ItemKind> {
        if self.opt("type") {
            return Ok(ItemKind::Type(self.type_def()?));
        }
        if self.opt("const") {
            let name = self.name()?;
            self.eat(":")?;
            let ty = self.ty()?;
            self.eat("=")?;
            return Ok(ItemKind::Const(name, ty, self.expr()?));
        }
        if self.opt("interface") {
            let name = self.name()?;
            self.eat("{")?;
            return Ok(ItemKind::Interface(name, self.members(|p| p.head())?));
        }
        if self.opt("impl") {
            let generics = self.generics()?;
            let interface = self.path()?;
            self.eat("for")?;
            let target = self.ty()?;
            self.eat("{")?;
            return Ok(ItemKind::Impl { generics, interface, target, fns: self.members(|p| p.fn_def(FnKind::Plain))? });
        }
        if self.opt("test") {
            let (Tok::Str(name) | Tok::Raw(name)) = self.toks[self.i].tok.clone() else { return self.fail("the test's name in quotes") };
            self.i += 1;
            return Ok(ItemKind::Test(name, self.block()?));
        }
        let kind = self.pick(&[("access", FnKind::Access), ("iter", FnKind::Iter), ("interrupt", FnKind::Interrupt), ("extern", FnKind::Extern)]);
        if let (Some(FnKind::Extern), Tok::Str(text) | Tok::Raw(text)) = (kind, self.toks[self.i].tok.clone()) {
            let language = Name { at: self.at(), text };
            self.i += 1;
            let at = self.at();
            let (head, clauses) = (self.head()?, self.clauses()?);
            let at = self.since(at);
            let body = Block { at: Span { start: at.end, ..at }, end: at, stmts: vec![] };
            return Ok(ItemKind::ExternC(language, FnDef { at, kind: FnKind::C, head, clauses, fallback: None, body }));
        }
        if !self.is("fn") {
            return self.fail("a type, const, interface, impl, fn or test");
        }
        let mut f = self.fn_def(kind.unwrap_or(FnKind::Plain))?;
        if f.kind == FnKind::Extern {
            f.kind = if f.fallback.is_some() { FnKind::Handler } else if public { FnKind::Extern } else { FnKind::Callback };
        }
        Ok(ItemKind::Fn(f))
    }

    fn members<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = Vec::new();
        self.newlines();
        while !self.opt("}") {
            out.push(one(self)?);
            if !self.is("}") && self.toks[self.i].tok != Tok::Newline {
                return self.fail("the end of the function");
            }
            self.newlines();
        }
        Ok(out)
    }

    /// The module in front of a name is for the library alone, and `collect` refuses it elsewhere.
    fn type_def(&mut self) -> Res<TypeDef> {
        let name = self.path().map(|p| Name { at: p.at, text: p.text() })?;
        let generics = self.generics()?;
        self.eat("=")?;
        let kind = match self.pick(&[("copy", Kind::Copy), ("linear", Kind::Linear), ("extern", Kind::Extern { linear: false })]) {
            Some(Kind::Linear) if self.opt("extern") => Kind::Extern { linear: true },
            kind => kind.unwrap_or(Kind::Plain),
        };
        let shape = if self.opt("struct") {
            self.eat("{")?;
            Shape::Struct(self.list("}", |p| {
                let public = p.opt("pub");
                let name = p.name()?;
                p.eat(":")?;
                Ok(Field { public, name, ty: p.ty()? })
            })?)
        } else if self.opt("enum") {
            self.eat("{")?;
            Shape::Enum(self.list("}", |p| Ok((p.name()?, if p.opt("(") { p.list(")", |p| p.carried())? } else { Vec::new() })))?)
        } else if matches!(&self.toks[self.i].tok, Tok::Name(n) if n == "id") {
            self.i += 1;
            Shape::Id
        } else {
            return self.fail("struct, enum or id").map_err(|mut d| {
                d.hint("a type has no second name; write it out where it is used, or put it into a `struct`");
                d
            });
        };
        let derives = if self.opt("derives") { self.chain(",", |p| p.name())? } else { Vec::new() };
        let mut invariants = Vec::new();
        while self.opt("invariant") {
            invariants.push(self.clause_expr()?);
        }
        Ok(TypeDef { name, generics, kind, shape, derives, invariants })
    }

    fn generics(&mut self) -> Res<Vec<Generic>> {
        if !self.opt("[") {
            return Ok(Vec::new());
        }
        self.list("]", |p| {
            let name = p.name()?;
            let bounds = if p.opt(":") { p.chain("+", |p| p.path_or("any"))? } else { Vec::new() };
            Ok(Generic { name, bounds })
        })
    }

    fn fn_def(&mut self, kind: FnKind) -> Res<FnDef> {
        let at = self.at();
        let head = self.head()?;
        let clauses = self.clauses()?;
        if self.is("else") && kind != FnKind::Extern {
            return self.fail("`{`, since `else` is only for `extern fn`");
        }
        let fallback = if self.opt("else") { Some(self.expr()?) } else { None };
        self.newlines();
        let body = self.block()?;
        Ok(FnDef { at: self.since(at), kind, head, clauses, fallback, body })
    }

    fn clauses(&mut self) -> Res<Vec<Clause>> {
        let mut out = Vec::new();
        while self.one_of(&["audit", "requires", "ensures", "example", "traps", "changes"]) {
            let at = self.at();
            let audit = self.opt("audit");
            if audit && !self.one_of(&["requires", "ensures"]) {
                return self.fail("requires or ensures after audit");
            }
            let kind = if self.opt("changes") {
                ClauseKind::Changes(self.chain(",", |p| p.path())?)
            } else {
                let make = self.pick(&[
                    ("requires", ClauseKind::Requires as fn(Expr) -> ClauseKind), ("ensures", ClauseKind::Ensures),
                    ("example", ClauseKind::Example), ("traps", ClauseKind::Traps),
                ]);
                make.unwrap()(self.clause_expr()?)
            };
            out.push(Clause { at: self.since(at), audit, kind });
        }
        Ok(out)
    }

    /// What a clause says. A `catch` stands in brackets there, as an `else` does, which would read as that of `extern fn`.
    fn clause_expr(&mut self) -> Res<Expr> {
        let at = self.at();
        let e = self.binary(0)?;
        if !self.is("catch") {
            return Ok(e);
        }
        self.i = self.toks[..self.i].iter().rposition(|t| t.at.start < at.start).map_or(0, |i| i + 1);
        let whole = self.expr()?;
        let mut d = Diag::new("E0002", whole.at, "in a clause a `catch` stands in brackets".into());
        d.fix(Class::Mechanical, "put it in brackets", Edit::around(whole.at, "(", ")"));
        self.slips.push(d);
        Ok(whole)
    }

    fn head(&mut self) -> Res<Head> {
        self.eat("fn")?;
        let name = self.name()?;
        let generics = self.generics()?;
        self.eat("(")?;
        let params = self.list(")", |p| p.param())?;
        let at = self.at();
        let ret = if self.opt("->") {
            let mutable = self.opt("mut");
            let ty = self.ty()?;
            let optional = self.opt("?");
            let at = self.since(at);
            // `from` is an ordinary name everywhere else
            let has_from = matches!(&self.toks[self.i].tok, Tok::Name(n) if n == "from");
            self.i += usize::from(has_from);
            let from = if has_from { self.chain(",", |p| p.path_or("const"))? } else { Vec::new() };
            if has_from && (self.is("[") || self.is("(")) {
                return Err(Diag::new("E0002", self.at(), "`from` names a path of fields, with no index and no call".to_string()));
            }
            Some(Ret { at, mutable, ty, optional, from })
        } else {
            None
        };
        let fails = self.fails()?;
        let at = self.at();
        let (needs, needs_at) = if self.is("needs") {
            (self.needs()?, self.since(at))
        } else {
            let last = self.toks[self.i - 1].at;
            (Vec::new(), Span { start: last.end, ..last })
        };
        Ok(Head { name, generics, params, ret, fails, needs, needs_at })
    }

    fn param(&mut self) -> Res<Param> {
        let front = self.at();
        let early = self.mode();
        let name = self.name()?;
        self.eat(":")?;
        let at = self.at();
        let mode = self.mode();
        if early == Mode::Read {
            return Ok(Param { name, mode, ty: self.ty()? });
        }
        let word = if early == Mode::Mut { "mut" } else { "move" };
        let mut d = Diag::new("E0002", front, format!("`{word}` stands in front of the type of a parameter, not of its name"));
        let there = if mode == Mode::Read { vec![Edit::before(at, &format!("{word} "))] } else { vec![] };
        d.fix(Class::Mechanical, format!("write `{}: {word} …`", name.text), [vec![Edit::up_to(front, name.at, "")], there].concat());
        self.slips.push(d);
        Ok(Param { name, mode: if mode == Mode::Read { early } else { mode }, ty: self.ty()? })
    }

    /// The type of a value that a variant carries.
    fn carried(&mut self) -> Res<Type> {
        let at = self.at();
        if let [Token { tok: Tok::Name(_), .. }, Token { tok: Tok::Sym(":"), .. }, next, ..] = &self.toks[self.i..] {
            let mut d = Diag::new("E0002", at, "what a variant carries has no names".into());
            d.fix(Class::Mechanical, "leave the name out", vec![Edit::up_to(at, next.at, "")]);
            self.slips.push(d);
            self.i += 2;
        }
        self.ty()
    }

    fn capture(&mut self) -> Res<(Mode, Name)> {
        let taken = (self.mode(), self.name()?);
        if self.is(".") {
            return self.fail("`,` or `]`").map_err(|mut d| {
                d.hint(match taken.0 {
                    Mode::Move => format!("a closure takes whole variables; take `{0}` apart first, by its type: `let channel(tx, rx) = move {0}` for a channel", taken.1.text),
                    Mode::Read | Mode::Mut => format!("a closure takes whole variables; give the part a name first: `with mut part = {}.… {{ … fn[mut part] … }}`", taken.1.text),
                });
                d
            });
        }
        Ok(taken)
    }

    fn fails(&mut self) -> Res<Vec<Path>> {
        if self.opt("fails") { self.chain("|", |p| p.path()) } else { Ok(Vec::new()) }
    }

    fn needs(&mut self) -> Res<Vec<Effect>> {
        self.eat("needs")?;
        self.eat("{")?;
        self.list("}", |p| {
            let wait = p.opt("await");
            Ok(Effect { wait, path: if wait { p.path()? } else { p.path_or("par")? } })
        })
    }

    fn ty(&mut self) -> Res<Type> {
        self.level(1, Self::type_here)
    }

    fn type_here(&mut self) -> Res<Type> {
        let at = self.at();
        let mode = self.mode();
        let pointer = self.is("fnptr");
        if self.opt("fn") || self.opt("fnptr") {
            self.eat("(")?;
            let params = self.list(")", |p| Ok((p.mode(), p.ty()?)))?;
            let ret = if self.opt("->") { Some(self.ty()?) } else { None };
            let fails = self.fails()?;
            let needs = if self.is("needs") { Some(self.needs()?) } else { None };
            let kind = TypeKind::Fn(Box::new(FnType { pointer, mode, params, ret, fails, needs }));
            return Ok(Type { at: self.since(at), kind });
        }
        if mode != Mode::Read {
            return self.fail("`fn` after the mode");
        }
        if self.is("(") {
            return Err(self.tuple());
        }
        let path = self.path_or("box")?;
        let args = if self.opt("[") { self.list("]", |p| p.type_argument())? } else { Vec::new() };
        Ok(Type { at: self.since(at), kind: TypeKind::Path(path.parts, args) })
    }

    /// A type, or the number in `array[t, 4]`.
    fn type_argument(&mut self) -> Res<Type> {
        let (at, Tok::Int(n)) = (self.at(), &self.toks[self.i].tok) else { return self.ty() };
        let kind = TypeKind::Int(*n);
        self.i += 1;
        Ok(Type { at, kind })
    }

    // ---- statements

    fn block(&mut self) -> Res<Block> {
        let at = self.eat("{")?;
        self.newlines();
        let mut stmts = Vec::new();
        while !self.is("}") {
            stmts.push(self.stmt()?);
            if !self.is("}") && self.toks[self.i].tok != Tok::Newline {
                let opened = self.one_of(&["?", "else"]);
                let test = matches!(&self.toks[self.i - 1].tok, Tok::Name(n) if n == "test") && matches!(self.toks[self.i].tok, Tok::Str(_) | Tok::Raw(_));
                return self.fail("the end of the statement").map_err(|mut d| {
                    if opened {
                        d.hint(OPENED);
                    }
                    if test {
                        d.hint("a `test` stands outside of every function");
                    }
                    d
                });
            }
            self.newlines();
        }
        let end = self.eat("}")?;
        Ok(Block { at: self.since(at), end, stmts })
    }

    fn stmt(&mut self) -> Res<Stmt> {
        let at = self.at();
        let kind = self.level(1, Self::stmt_kind)?;
        Ok(Stmt { at: self.since(at), kind })
    }

    fn stmt_kind(&mut self) -> Res<StmtKind> {
        let at = self.at();
        if let Some(mutable) = self.pick(&[("let", false), ("var", true)]) {
            if self.is("(") {
                return Err(self.tuple());
            }
            let mutable = mutable || self.is("mut");
            if self.is("mut") {
                let mut d = Diag::new("E0002", self.since(at), "`let mut x` is written `var x`".into());
                d.fix(Class::Mechanical, "write `var`", vec![Edit::up_to(at, self.toks[self.i + 1].at, "var ")]);
                self.slips.push(d);
                self.i += 1;
            }
            let path = self.path()?;
            let name = Name { at: path.at, text: path.text() };
            if path.parts.len() > 1 && !self.is("(") {
                return self.fail("`(`, since only a type has its module in front");
            }
            if self.opt("(") {
                let names = self.list(")", |p| p.name())?;
                self.eat("=")?;
                return Ok(StmtKind::Destructure { mutable, path: name, names, value: self.expr()? });
            }
            let ty = if self.opt(":") { Some(self.ty()?) } else { None };
            self.eat("=")?;
            return Ok(StmtKind::Let { mutable, name, ty, value: self.expr()? });
        }
        if let Some(on_error) = self.pick(&[("defer", false), ("errdefer", true)]) {
            return Ok(StmtKind::Defer { on_error, stmt: Box::new(self.stmt()?) });
        }
        if self.opt("return") {
            let bare = self.one_of(&["}", ","]) || self.toks[self.i].tok == Tok::Newline;
            return Ok(StmtKind::Return(if bare { None } else { Some(self.expr()?) }));
        }
        if self.opt("break") {
            return Ok(StmtKind::Break);
        }
        if self.opt("continue") {
            return Ok(StmtKind::Continue);
        }
        if self.opt("yield") {
            return Ok(StmtKind::Yield(self.opt("mut"), self.expr()?));
        }
        if self.opt("assert") {
            return Ok(StmtKind::Assert(self.expr()?));
        }
        if self.opt("fail") {
            return Ok(StmtKind::Fail(self.expr()?));
        }
        if self.opt("mut") {
            return Ok(StmtKind::MutRef(self.expr()?));
        }
        if self.is("await") && self.next_is("for") {
            let mut d = Diag::new("E0002", at, "`await for x in …` is written `for await x in …`".into());
            let word = self.toks[self.i + 1].at;
            d.fix(Class::Semantic, "put `await` behind `for`, if a channel receives them", vec![Edit::up_to(at, word, ""), Edit::after(word, " await")]);
            return Err(d);
        }
        // `await` in front of anything else is an expression.
        let waits = self.next_is("par") && self.opt("await");
        let across = match (waits, self.opt("par")) {
            (true, _) => Across::AwaitPar,
            (false, true) => Across::Par,
            (false, false) => Across::Turn,
        };
        if !matches!(across, Across::Turn) || self.is("for") {
            self.eat("for")?;
            let (across, binds) = if across == Across::Turn && self.opt("await") {
                (Across::Await, vec![Bind { mutable: false, name: self.name()? }])
            } else {
                (across, self.binds()?)
            };
            self.eat("in")?;
            return Ok(StmtKind::For { across, binds, seq: self.expr()?, body: self.block()? });
        }
        if self.opt("while") {
            return Ok(StmtKind::While(self.expr()?, self.block()?));
        }
        if let (Tok::Name(word), Some(Token { tok: Tok::Name(_), .. })) = (&self.toks[self.i].tok, self.toks.get(self.i + 1)) {
            if ["raise", "throw"].contains(&word.as_str()) {
                let mut d = Diag::new("E0002", at, format!("`{word} e` is written `fail e`"));
                d.fix(Class::Mechanical, "write `fail`", vec![Edit::Replace(at, "fail".into())]);
                return Err(d);
            }
        }
        let place = self.expr()?;
        match self.pick(ASSIGN) {
            Some(op) => Ok(StmtKind::Assign { op, place, value: self.expr()? }),
            None => Ok(StmtKind::Expr(place)),
        }
    }

    fn binds(&mut self) -> Res<Vec<Bind>> {
        self.chain(",", |p| Ok(Bind { mutable: p.opt("mut"), name: p.name()? }))
    }

    // ---- expressions

    fn node(&mut self, at: Span, kind: ExprKind) -> Expr {
        Expr { at: self.since(at), kind }
    }

    fn expr(&mut self) -> Res<Expr> {
        let at = self.at();
        let e = self.binary(0)?;
        if self.opt("catch") {
            let name = self.name()?;
            let body = self.block()?;
            return Ok(self.node(at, ExprKind::Catch(Box::new(e), name, body)));
        }
        // `extern fn … else 0` has an `else` of its own, which no block follows.
        if self.is("else") && self.next_is("{") {
            self.i += 1;
            let body = self.block()?;
            return Ok(self.node(at, ExprKind::Else(Box::new(e), body)));
        }
        Ok(e)
    }

    fn binary(&mut self, level: usize) -> Res<Expr> {
        let at = self.at();
        if level == NOT_LEVEL && self.opt("not") {
            let e = self.level(1, |p| p.binary(level))?;
            return Ok(self.node(at, ExprKind::Unary(UnOp::Not, Box::new(e))));
        }
        let Some((chains, ops)) = LEVELS.get(level) else { return self.unary() };
        self.level(0, |p| p.operators(level, *chains, ops))
    }

    fn operators(&mut self, level: usize, chains: bool, ops: &[(&str, BinOp)]) -> Res<Expr> {
        let at = self.at();
        let mut left = self.binary(level + 1)?;
        while !(self.is("..") && self.next_is("]")) && let Some(op) = self.pick(ops) {
            let right = self.binary(level + 1)?;
            self.grown()?;
            let between = !chains && ops.iter().any(|(s, _)| self.is(s));
            left = match self.second_bound(between, op, ops) {
                Some(second) => {
                    let last = self.binary(level + 1)?;
                    self.grown()?;
                    self.node(at, ExprKind::Between(Box::new(left), op, Box::new(right), second, Box::new(last)))
                }
                None => self.node(at, ExprKind::Binary(op, Box::new(left), Box::new(right))),
            };
            if !chains && ops.iter().any(|(s, _)| self.is(s)) {
                return self.fail("parentheses: comparisons and ranges do not chain, but for `a <= x < b`");
            }
        }
        Ok(left)
    }

    /// The second comparison of `a <= x < b`, if it goes the way of the first one.
    fn second_bound(&mut self, follows: bool, first: BinOp, ops: &[(&str, BinOp)]) -> Option<BinOp> {
        const WAYS: [[BinOp; 2]; 2] = [[BinOp::Lt, BinOp::Le], [BinOp::Gt, BinOp::Ge]];
        let way = WAYS.iter().find(|w| follows && w.contains(&first))?;
        let second = ops.iter().find(|(s, op)| self.is(s) && way.contains(op))?.1;
        self.i += 1;
        Some(second)
    }

    fn unary(&mut self) -> Res<Expr> {
        let at = self.at();
        match self.pick(PREFIX) {
            Some(op) => {
                let e = self.level(1, Self::unary)?;
                Ok(self.node(at, ExprKind::Unary(op, Box::new(e))))
            }
            None => self.level(0, Self::postfix),
        }
    }

    fn postfix(&mut self) -> Res<Expr> {
        let at = self.at();
        let mut e = self.level(1, Self::primary)?;
        loop {
            let kind = if self.opt(".") {
                ExprKind::Field(Box::new(e), self.name()?)
            } else if self.opt("[") {
                let items = self.within(|p| p.list("]", |p| {
                    // `box [i]` is no index and no key, so `box[` starts a type here.
                    let is_type = p.one_of(&["fn", "fnptr", "mut", "move"]) || p.is("box") && p.next_is("[");
                    if is_type {
                        return Ok(Bracket::Type(p.ty()?));
                    }
                    let start = p.at();
                    if p.opt("..") {
                        let first = p.node(start, ExprKind::Int(0));
                        let end = p.binary(RANGE_LEVEL + 1)?;
                        return Ok(Bracket::Expr(p.node(start, ExprKind::Binary(BinOp::Range, Box::new(first), Box::new(end)))));
                    }
                    let e = p.expr()?;
                    // `operators` leaves this `..` where it is.
                    Ok(if p.opt("..") { Bracket::From(e) } else { Bracket::Expr(e) })
                }))?;
                ExprKind::Index(Box::new(e), items)
            } else if self.opt("(") {
                let args = self.within(|p| p.list(")", |p| {
                    let labelled = matches!(p.toks[p.i].tok, Tok::Name(_)) && p.next_is(":");
                    let label = if labelled { Some(p.name()?) } else { None };
                    p.i += usize::from(labelled);
                    Ok(Arg { label, mutable: p.opt("mut"), value: p.expr()? })
                }))?;
                ExprKind::Call(Box::new(e), args)
            } else if matches!(&self.toks[self.i].tok, Tok::Name(n) if n == "as") && matches!(self.toks[self.i + 1].tok, Tok::Name(_)) {
                let from = self.at();
                self.i += 1;
                let ty = self.path()?;
                let mut d = Diag::new("E0002", from, format!("`x as {0}` is written `{0}(x)`, which traps when the value does not fit", ty.text()));
                d.fix(Class::Semantic, format!("write `{}(…)`", ty.text()), vec![Edit::before(e.at, &format!("{}(", ty.text())), Edit::Replace(Span { start: e.at.end, end: ty.at.end, ..from }, ")".into())]);
                return Err(d);
            } else {
                return Ok(e);
            };
            self.grown()?;
            e = self.node(at, kind);
        }
    }

    fn primary(&mut self) -> Res<Expr> {
        let at = self.at();
        // `all` and `any` begin a quantifier only in front of a name, and `is` there is the word of `if`.
        let quantifies = (self.is("all") || self.is("any")) && matches!(self.toks.get(self.i + 1), Some(Token { tok: Tok::Name(n), .. }) if n != "is");
        let leaf = match self.toks[self.i].tok.clone() {
            Tok::Int(n) => Some(ExprKind::Int(n)),
            Tok::Float(x) => Some(ExprKind::Float(x)),
            Tok::Char(c) => Some(ExprKind::Char(c)),
            Tok::Str(s) => Some(ExprKind::Str(self.parts(&s, at)?)),
            Tok::Raw(s) => Some(ExprKind::Str(vec![Part::Text(s)])),
            Tok::Name(n) => (!quantifies).then_some(ExprKind::Name(n)),
            Tok::Sym("true") => Some(ExprKind::Bool(true)),
            Tok::Sym("false") => Some(ExprKind::Bool(false)),
            Tok::Sym("?") => Some(ExprKind::Hole),
            Tok::Sym(_) | Tok::Newline | Tok::End => None,
        };
        if let Some(kind) = leaf {
            self.i += 1;
            return Ok(self.node(at, kind));
        }
        if self.opt("(") {
            let e = self.expr()?;
            self.eat(")")?;
            return Ok(Expr { at: self.since(at), ..e });
        }
        let kind = if self.is("{") {
            ExprKind::Block(self.block()?)
        } else if self.opt("[") {
            ExprKind::Array(self.list("]", |p| p.expr())?)
        } else if self.opt("if") {
            let lent = self.opt("mut");
            let cond = Box::new(self.expr()?);
            // `is` is an ordinary name everywhere else
            let pattern = matches!(&self.toks[self.i].tok, Tok::Name(n) if n == "is");
            self.i += usize::from(pattern);
            let pattern = if pattern { Some(self.pattern()?) } else { None };
            if lent && pattern.is_none() {
                return self.fail("`is` and a pattern, which is what `mut` lends to");
            }
            let then = self.block()?;
            let other = if !self.opt("else") {
                None
            } else if self.is("if") {
                Some(Box::new(self.level(1, Self::primary)?))
            } else {
                let at = self.at();
                let block = self.block()?;
                Some(Box::new(self.node(at, ExprKind::Block(block))))
            };
            match pattern {
                Some(pattern) => one_pattern(lent, *cond, pattern, then, other),
                None => ExprKind::If(cond, then, other),
            }
        } else if self.opt("with") {
            let binding = self.is("mut") || self.next_is("=") || self.next_is(",");
            let binds = if binding { self.binds()? } else { Vec::new() };
            if binding {
                self.eat("=")?;
            }
            let value = Box::new(self.expr()?);
            let body = self.block()?;
            ExprKind::With { binds, value, body, other: if self.opt("else") { Some(self.block()?) } else { None } }
        } else if self.opt("match") {
            let mode = self.mode();
            let value = Box::new(self.expr()?);
            self.eat("{")?;
            let arms = self.list("}", |p| {
                let patterns = p.chain("|", |p| p.pattern())?;
                let more = p.next_is("|");
                p.eat("=>").map_err(|mut d| {
                    if more {
                        d.hint("to go on in the next line, end this one with `|`");
                    }
                    d
                })?;
                let at = p.at();
                let leaves = p.one_of(&["fail", "return", "break", "continue"]);
                let body = if leaves { p.stmt()? } else { let e = p.expr()?; Stmt { at: p.since(at), kind: StmtKind::Expr(e) } };
                if ASSIGN.iter().any(|a| p.is(a.0)) {
                    return p.fail("`,` or `}`").map_err(|mut d| {
                        d.hint(IN_BRACES);
                        d
                    });
                }
                Ok(Arm { patterns, body })
            })?;
            ExprKind::Match { mode, value, arms }
        } else if self.opt("fn") {
            let captures = if self.opt("[") { self.list("]", |p| p.capture())? } else { Vec::new() };
            let params = if self.opt("(") { self.list(")", |p| p.param())? } else { Vec::new() };
            if self.one_of(&["->", "fails", "needs"]) {
                return self.fail("`{`").map_err(|mut d| {
                    d.hint("what a closure gives, how it fails and what it needs follow from where it is passed, so it is `fn(x: i64) { … }`");
                    d
                });
            }
            ExprKind::Closure { captures, params, body: self.block()? }
        } else if self.opt("nursery") {
            let size = if self.opt("[") {
                let Tok::Int(n) = self.toks[self.i].tok else { return self.fail("how many tasks it has room for, as a number") };
                self.i += 1;
                self.eat("]")?;
                Some(n)
            } else {
                None
            };
            let name = self.name()?;
            let within = if self.opt("within") { Some(Box::new(self.expr()?)) } else { None };
            ExprKind::Nursery { name, size, within, body: self.block()? }
        } else if let Some(all) = self.pick(&[("all", true), ("any", false)]) {
            let name = self.name()?;
            self.eat("in")?;
            let range = Box::new(self.binary(RANGE_LEVEL)?);
            self.eat(":")?;
            ExprKind::Quant { all, name, range, body: Box::new(self.expr()?) }
        } else {
            let open_range = self.is("..") || self.i > 0 && matches!(self.toks[self.i - 1].tok, Tok::Sym(".."));
            let asked = self.is("let") && self.i > 0 && ["if", "while"].contains(&&self.src[self.toks[self.i - 1].at.start..self.toks[self.i - 1].at.end]);
            let statement = ["let", "var", "assert", "for", "while", "return", "fail", "break", "continue", "defer"].iter().any(|w| self.is(w));
            return self.fail("an expression").map_err(|mut d| {
                if open_range {
                    d.hint("a range has both its ends, and only between the brackets of a slice may one be left out: `v[a..]`, `v[..b]`");
                }
                if asked {
                    d.hint("a value is taken apart by `if x is some(y) { … }` or by `match x { some(y) => …, none => … }`, and in a `while true` an arm may `break`");
                } else if statement {
                    d.hint(IN_BRACES);
                }
                d
            });
        };
        Ok(self.node(at, kind))
    }

    /// Splits a string literal at its `{ }` and parses what is inside them.
    fn parts(&mut self, raw: &str, at: Span) -> Res<Vec<Part>> {
        let mut parts = Vec::new();
        let mut text = String::new();
        let mut chars = raw.chars();
        while !chars.as_str().is_empty() {
            let rest = chars.as_str();
            if !rest.starts_with('{') {
                text.push(character(&mut chars, at)?);
                continue;
            }
            let from = raw.len() - rest.len() + 1;
            // The lexer has seen that it is closed.
            let len = value(rest, 0).ok().unwrap() - 1;
            let written = &self.src[at.start..at.end];
            let inner = at.past(&written[..1 + from]);
            let inner = Span { end: inner.start + len - 1, ..inner };
            // `"{" + x + "}"` would be the text ` + x + `. Nobody means that.
            let begins = rest[1..len].trim_start();
            if begins.is_empty() || begins.starts_with(['"', '\\']) {
                return Err(brace_meant(written, at, from));
            }
            let toks = lex(self.src, inner, &mut self.slips)?;
            let mut sub = Parser { src: self.src, toks, i: 0, lists: Vec::new(), deep: self.deep, tall: 0, slips: Vec::new() };
            let e = sub.expr()?;
            if sub.toks[sub.i].tok != Tok::End {
                return sub.fail("the end of the interpolation").map_err(|mut d| {
                    d.hint("write `\\{` for a brace that starts no value").hint(RAW_HINT);
                    d
                });
            }
            self.tall = self.tall.max(sub.tall);
            self.slips.append(&mut sub.slips);
            parts.push(Part::Text(std::mem::take(&mut text)));
            parts.push(Part::Expr(e));
            chars = rest[len + 1..].chars();
        }
        parts.push(Part::Text(text));
        parts.retain(|p| !matches!(p, Part::Text(t) if t.is_empty()));
        Ok(parts)
    }

    fn pattern(&mut self) -> Res<Pattern> {
        self.level(1, Self::pattern_here)
    }

    fn pattern_here(&mut self) -> Res<Pattern> {
        let at = self.at();
        let negative = self.opt("-");
        let kind = match self.toks[self.i].tok.clone() {
            Tok::Int(n) => PatternKind::Int(if negative { -n } else { n }),
            Tok::Float(_) => PatternKind::Float,
            _ if negative => return self.fail("a number"),
            Tok::Char(c) => PatternKind::Int(c.into()),
            Tok::Sym("true") => PatternKind::Bool(true),
            Tok::Sym("false") => PatternKind::Bool(false),
            Tok::Str(s) => match self.parts(&s, at)?.as_slice() {
                [] => PatternKind::Str(String::new()),
                [Part::Text(t)] => PatternKind::Str(t.clone()),
                _ => return self.fail("a pattern without `{ }`"),
            },
            Tok::Raw(s) => PatternKind::Str(s),
            Tok::Name(n) if n == "_" => PatternKind::Any,
            Tok::Name(_) => {
                let path = self.path()?;
                let kind = if self.opt("(") {
                    PatternKind::Variant(path, self.list(")", |p| p.pattern())?)
                } else if path.parts.len() > 1 {
                    PatternKind::Variant(path, vec![])
                } else {
                    PatternKind::Name(path.text())
                };
                return Ok(Pattern { at: self.since(at), kind });
            }
            Tok::Sym(_) | Tok::Newline | Tok::End => return self.fail("a pattern"),
        };
        self.i += 1;
        Ok(Pattern { at: self.since(at), kind })
    }
}
