//! The tokens, the tree and the layout of a file in one plain form, which `self/`, the compiler in Wave, prints as well. The
//! two are compared line by line, so `self/dump.wave` says the same in the same words.

use crate::ast::*;
use crate::diag::Diag;
use crate::format::format;
use crate::lex::{Tok, Token, lex};
use crate::parse::parse_all;

fn placed(at: Span) -> String {
    format!("{}:{} {}..{}", at.line, at.col, at.start, at.end)
}

fn escaped(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\n', "\\n").replace('\r', "\\r")
}

fn whole(src: &str) -> Span {
    Span { line: 1, col: 1, start: 0, end: src.len() }
}

#[derive(Default)]
struct Printer {
    out: String,
    depth: usize,
}

impl Printer {
    fn line(&mut self, label: &str, rest: &str) {
        let gap = if rest.is_empty() { "" } else { " " };
        self.out += &format!("{}{label}{gap}{rest}\n", "  ".repeat(self.depth));
    }

    /// A line for a part with a place, and what is in it.
    fn open(&mut self, label: &str, at: Span, detail: &str, inside: impl FnOnce(&mut Printer)) {
        let gap = if detail.is_empty() { "" } else { " " };
        self.group(label, &format!("{}{gap}{detail}", placed(at)), inside);
    }

    /// The same for what has no place of its own.
    fn group(&mut self, label: &str, detail: &str, inside: impl FnOnce(&mut Printer)) {
        self.line(label, detail);
        self.depth += 1;
        inside(self);
        self.depth -= 1;
    }

    fn mistake(&mut self, d: &Diag) {
        self.line("error", &format!("{} {}", d.code, placed(d.at)));
    }

    fn tokens(&mut self, src: &str, toks: &[Token]) {
        for t in toks {
            let detail = match &t.tok {
                Tok::Name(_) => "name".into(),
                Tok::Sym(_) => "sym".into(),
                Tok::Int(n) => format!("int {n}"),
                Tok::Float(x) => format!("float {}", x.to_bits()),
                Tok::Str(_) => "str".into(),
                Tok::Raw(_) => "raw".into(),
                Tok::Char(c) => format!("char {c}"),
                Tok::Newline => "newline".into(),
                Tok::End => "end".into(),
            };
            debug_assert!(src.get(t.at.start..t.at.end).is_some());
            self.open("tok", t.at, &detail, |_| {});
        }
    }

    fn file(&mut self, f: &File) {
        for at in &f.lists {
            self.open("list", *at, "", |_| {});
        }
        for p in &f.imports {
            self.path("import", p);
        }
        for i in &f.items {
            self.item(i);
        }
    }

    fn name(&mut self, label: &str, n: &Name) {
        self.open(label, n.at, &n.text, |_| {});
    }

    fn path(&mut self, label: &str, p: &Path) {
        self.open(label, p.at, &p.text(), |_| {});
    }

    fn item(&mut self, i: &Item) {
        self.open("item", i.at, &format!("public={}", i.public), |w| match &i.kind {
            ItemKind::Type(d) => w.type_def(d),
            ItemKind::Const(name, ty, value) => {
                w.name("const", name);
                w.ty(ty);
                w.expr(value);
            }
            ItemKind::Interface(name, heads) => {
                w.name("interface", name);
                heads.iter().for_each(|h| w.head(h));
            }
            ItemKind::Impl { generics, interface, target, fns } => w.group("impl", "", |w| {
                w.generics(generics);
                w.path("path", interface);
                w.ty(target);
                fns.iter().for_each(|f| w.fn_def(f));
            }),
            ItemKind::Fn(f) => w.fn_def(f),
            ItemKind::ExternC(language, f) => {
                w.name("extern", language);
                w.fn_def(f);
            }
            ItemKind::Test(title, body) => w.group("test", &escaped(title), |w| w.block(body)),
        });
    }

    fn generics(&mut self, given: &[Generic]) {
        for g in given {
            self.name("generic", &g.name);
            g.bounds.iter().for_each(|b| self.path("bound", b));
        }
    }

    fn type_def(&mut self, d: &TypeDef) {
        let kind = match d.kind {
            Kind::Plain => "plain",
            Kind::Copy => "copy",
            Kind::Linear => "linear",
            Kind::Extern { linear: false } => "extern",
            Kind::Extern { linear: true } => "linear_extern",
        };
        self.group("type", kind, |w| {
            w.name("name", &d.name);
            w.generics(&d.generics);
            match &d.shape {
                Shape::Struct(fields) => w.group("struct", "", |w| {
                    for f in fields {
                        w.group("field", &format!("public={}", f.public), |w| {
                            w.name("name", &f.name);
                            w.ty(&f.ty);
                        });
                    }
                }),
                Shape::Enum(variants) => w.group("enum", "", |w| {
                    for (name, carried) in variants {
                        w.name("variant", name);
                        carried.iter().for_each(|c| w.ty(c));
                    }
                }),
                Shape::Id => w.line("id", ""),
            }
            d.derives.iter().for_each(|n| w.name("derives", n));
            for e in &d.invariants {
                w.group("invariant", "", |w| w.expr(e));
            }
        });
    }

    fn ty(&mut self, t: &Type) {
        match &t.kind {
            TypeKind::Path(parts, args) => self.open("ty", t.at, &format!("path {}", parts.join(".")), |w| args.iter().for_each(|a| w.ty(a))),
            TypeKind::Int(n) => self.open("ty", t.at, &format!("int {n}"), |_| {}),
            TypeKind::Fn(f) => self.open("ty", t.at, &format!("fn pointer={} mode={}", f.pointer, mode_word(f.mode)), |w| {
                for (mode, ty) in &f.params {
                    w.group("mtype", mode_word(*mode), |w| w.ty(ty));
                }
                if let Some(ret) = &f.ret {
                    w.group("ret", "", |w| w.ty(ret));
                }
                f.fails.iter().for_each(|p| w.path("fails", p));
                if let Some(needed) = &f.needs {
                    w.group("needs", "", |w| w.effects(needed));
                }
            }),
        }
    }

    fn effects(&mut self, needed: &[Effect]) {
        for e in needed {
            self.group("effect", &format!("wait={}", e.wait), |w| w.path("path", &e.path));
        }
    }

    fn head(&mut self, h: &Head) {
        self.group("head", "", |w| {
            w.name("name", &h.name);
            w.generics(&h.generics);
            h.params.iter().for_each(|p| w.param(p));
            if let Some(r) = &h.ret {
                w.open("ret", r.at, &format!("mutable={} optional={}", r.mutable, r.optional), |w| w.ty(&r.ty));
                r.from.iter().for_each(|p| w.path("from", p));
            }
            h.fails.iter().for_each(|p| w.path("fails", p));
            w.effects(&h.needs);
            w.open("needs_at", h.needs_at, "", |_| {});
        });
    }

    fn param(&mut self, p: &Param) {
        self.group("param", mode_word(p.mode), |w| {
            w.name("name", &p.name);
            w.ty(&p.ty);
        });
    }

    fn fn_def(&mut self, f: &FnDef) {
        let kind = match f.kind {
            FnKind::Plain => "plain",
            FnKind::Access => "access",
            FnKind::Iter => "iter",
            FnKind::Interrupt => "interrupt",
            FnKind::Extern => "extern",
            FnKind::Callback => "callback",
            FnKind::Handler => "handler",
            FnKind::C => "c",
        };
        self.open("fndef", f.at, kind, |w| {
            w.head(&f.head);
            f.clauses.iter().for_each(|c| w.clause(c));
            if let Some(e) = &f.fallback {
                w.group("fallback", "", |w| w.expr(e));
            }
            w.block(&f.body);
        });
    }

    fn clause(&mut self, c: &Clause) {
        let word = match c.kind {
            ClauseKind::Requires(_) => "requires",
            ClauseKind::Ensures(_) => "ensures",
            ClauseKind::Example(_) => "example",
            ClauseKind::Traps(_) => "traps",
            ClauseKind::Changes(_) => "changes",
        };
        self.open("clause", c.at, &format!("audit={} {word}", c.audit), |w| match &c.kind {
            ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Example(e) | ClauseKind::Traps(e) => w.expr(e),
            ClauseKind::Changes(paths) => paths.iter().for_each(|p| w.path("path", p)),
        });
    }

    fn block(&mut self, b: &Block) {
        self.open("block", b.at, &format!("end={}", placed(b.end)), |w| b.stmts.iter().for_each(|s| w.stmt(s)));
    }

    fn binds(&mut self, binds: &[Bind]) {
        for b in binds {
            self.group("bind", &format!("mutable={}", b.mutable), |w| w.name("name", &b.name));
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        let word = match &s.kind {
            StmtKind::Let { mutable, .. } => format!("let mutable={mutable}"),
            StmtKind::Destructure { mutable, .. } => format!("destructure mutable={mutable}"),
            StmtKind::Assign { op, .. } => format!("assign op={}", op.map_or("none", bin_word)),
            StmtKind::Defer { on_error, .. } => format!("defer on_error={on_error}"),
            StmtKind::Return(_) => "return".into(),
            StmtKind::Break => "break".into(),
            StmtKind::Continue => "continue".into(),
            StmtKind::Fail(_) => "fail".into(),
            StmtKind::Yield(mutable, _) => format!("yield mutable={mutable}"),
            StmtKind::Assert(_) => "assert".into(),
            StmtKind::For { across, .. } => format!("for across={}", match across {
                Across::Turn => "turn",
                Across::Await => "await",
                Across::Par => "par",
                Across::AwaitPar => "await_par",
            }),
            StmtKind::While(..) => "while".into(),
            StmtKind::MutRef(_) => "mutref".into(),
            StmtKind::Expr(_) => "expr".into(),
        };
        self.open("stmt", s.at, &word, |w| match &s.kind {
            StmtKind::Let { name, ty, value, .. } => {
                w.name("name", name);
                ty.iter().for_each(|t| w.ty(t));
                w.expr(value);
            }
            StmtKind::Destructure { path, names, value, .. } => {
                w.name("name", path);
                names.iter().for_each(|n| w.name("takes", n));
                w.expr(value);
            }
            StmtKind::Assign { place, value, .. } => {
                w.expr(place);
                w.expr(value);
            }
            StmtKind::Defer { stmt, .. } => w.stmt(stmt),
            StmtKind::Return(value) => value.iter().for_each(|e| w.expr(e)),
            StmtKind::Break | StmtKind::Continue => {}
            StmtKind::Fail(e) | StmtKind::Assert(e) | StmtKind::MutRef(e) | StmtKind::Expr(e) | StmtKind::Yield(_, e) => w.expr(e),
            StmtKind::For { binds, seq, body, .. } => {
                w.binds(binds);
                w.expr(seq);
                w.block(body);
            }
            StmtKind::While(cond, body) => {
                w.expr(cond);
                w.block(body);
            }
        });
    }

    fn expr(&mut self, e: &Expr) {
        let word = match &e.kind {
            ExprKind::Int(n) => format!("int {n}"),
            ExprKind::Float(x) => format!("float {}", x.to_bits()),
            ExprKind::Char(c) => format!("char {c}"),
            ExprKind::Bool(b) => format!("bool {b}"),
            ExprKind::Str(_) => "str".into(),
            ExprKind::Hole => "hole".into(),
            ExprKind::Name(n) => format!("name {n}"),
            ExprKind::Field(..) => "field".into(),
            ExprKind::Index(..) => "index".into(),
            ExprKind::Call(..) => "call".into(),
            ExprKind::Unary(op, _) => format!("unary {}", match op {
                UnOp::Neg => "neg",
                UnOp::Not => "not",
                UnOp::BitNot => "bitnot",
                UnOp::Try => "try",
                UnOp::Await => "await",
                UnOp::Box => "box",
                UnOp::Copy => "copy",
                UnOp::Move => "move",
                UnOp::Catch => "catch",
            }),
            ExprKind::Binary(op, ..) => format!("binary {}", bin_word(*op)),
            ExprKind::Between(_, first, _, second, _) => format!("between {} {}", bin_word(*first), bin_word(*second)),
            ExprKind::Catch(..) => "catch".into(),
            ExprKind::Else(..) => "else".into(),
            ExprKind::Block(_) => "block".into(),
            ExprKind::If(..) => "if".into(),
            ExprKind::With { .. } => "with".into(),
            ExprKind::Match { mode, .. } => format!("match {}", mode_word(*mode)),
            ExprKind::Closure { .. } => "closure".into(),
            ExprKind::Array(_) => "array".into(),
            ExprKind::Quant { all, .. } => format!("quant all={all}"),
            ExprKind::Nursery { size, .. } => format!("nursery size={}", size.map_or_else(|| "none".into(), |n| n.to_string())),
        };
        self.open("expr", e.at, &word, |w| match &e.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Char(_) | ExprKind::Bool(_) | ExprKind::Hole | ExprKind::Name(_) => {}
            ExprKind::Str(parts) => {
                for p in parts {
                    match p {
                        Part::Text(text) => w.line("text", &escaped(text)),
                        Part::Expr(v) => w.expr(v),
                    }
                }
            }
            ExprKind::Field(base, name) => {
                w.expr(base);
                w.name("name", name);
            }
            ExprKind::Index(base, brackets) => {
                w.expr(base);
                for b in brackets {
                    match b {
                        Bracket::Expr(v) => w.group("at", "", |w| w.expr(v)),
                        Bracket::Type(t) => w.group("type", "", |w| w.ty(t)),
                        Bracket::From(v) => w.group("from", "", |w| w.expr(v)),
                    }
                }
            }
            ExprKind::Call(callee, args) => {
                w.expr(callee);
                for a in args {
                    w.group("arg", &format!("mutable={}", a.mutable), |w| {
                        a.label.iter().for_each(|l| w.name("label", l));
                        w.expr(&a.value);
                    });
                }
            }
            ExprKind::Unary(_, v) => w.expr(v),
            ExprKind::Binary(_, a, b) => {
                w.expr(a);
                w.expr(b);
            }
            ExprKind::Between(a, _, b, _, c) => {
                w.expr(a);
                w.expr(b);
                w.expr(c);
            }
            ExprKind::Catch(v, name, body) => {
                w.expr(v);
                w.name("name", name);
                w.block(body);
            }
            ExprKind::Else(v, body) => {
                w.expr(v);
                w.block(body);
            }
            ExprKind::Block(body) => w.block(body),
            ExprKind::If(cond, then, other) => {
                w.expr(cond);
                w.block(then);
                other.iter().for_each(|v| w.expr(v));
            }
            ExprKind::With { binds, value, body, other } => {
                w.binds(binds);
                w.expr(value);
                w.block(body);
                other.iter().for_each(|b| w.block(b));
            }
            ExprKind::Match { value, arms, .. } => {
                w.expr(value);
                for a in arms {
                    w.group("arm", "", |w| {
                        a.patterns.iter().for_each(|p| w.pattern(p));
                        w.stmt(&a.body);
                    });
                }
            }
            ExprKind::Closure { captures, params, body } => {
                for (mode, name) in captures {
                    w.group("capture", mode_word(*mode), |w| w.name("name", name));
                }
                params.iter().for_each(|p| w.param(p));
                w.block(body);
            }
            ExprKind::Array(values) => values.iter().for_each(|v| w.expr(v)),
            ExprKind::Quant { name, range, body, .. } => {
                w.name("name", name);
                w.expr(range);
                w.expr(body);
            }
            ExprKind::Nursery { name, within, body, .. } => {
                w.name("name", name);
                within.iter().for_each(|v| w.expr(v));
                w.block(body);
            }
        });
    }

    fn pattern(&mut self, p: &Pattern) {
        let word = match &p.kind {
            PatternKind::Any => "any".into(),
            PatternKind::Int(n) => format!("int {n}"),
            PatternKind::Float => "float".into(),
            PatternKind::Bool(b) => format!("bool {b}"),
            PatternKind::Str(s) => format!("string {}", escaped(s)),
            PatternKind::Name(n) => format!("name {n}"),
            PatternKind::Variant(path, _) => format!("variant {}", path.text()),
        };
        self.open("pattern", p.at, &word, |w| {
            if let PatternKind::Variant(path, inner) = &p.kind {
                w.path("path", path);
                inner.iter().for_each(|i| w.pattern(i));
            }
        });
    }
}

fn mode_word(m: Mode) -> &'static str {
    match m {
        Mode::Read => "read",
        Mode::Mut => "mut",
        Mode::Move => "move",
    }
}

fn bin_word(op: BinOp) -> &'static str {
    match op {
        BinOp::Or => "or",
        BinOp::And => "and",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Range => "..",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::AddWrap => "+%",
        BinOp::SubWrap => "-%",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::MulWrap => "*%",
        BinOp::BitAnd => "&",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
    }
}

/// What `self dump` prints for a file.
pub fn dumped(src: &str) -> String {
    let mut w = Printer::default();
    let mut slips = Vec::new();
    let toks = match lex(src, whole(src), &mut slips) {
        Ok(toks) => toks,
        Err(d) => {
            slips.push(d);
            slips.iter().for_each(|d| w.mistake(d));
            return w.out;
        }
    };
    let parsed = parse_all(src, whole(src));
    // The parser's own say which of the free words it took as words.
    w.tokens(src, parsed.as_ref().map_or(&toks, |(_, seen)| seen));
    match parsed {
        Ok((file, _)) => {
            w.line("tree", "");
            w.file(&file);
            w.line("fmt", "");
            match format(src) {
                Ok(text) => w.out += &text,
                Err(d) => w.mistake(&d),
            }
        }
        Err(found) => found.iter().for_each(|d| w.mistake(d)),
    }
    w.out
}

/// Runs one pass `times` times over all, to be measured against `self bench`. The number depends on the work.
pub fn bench(pass: &str, times: usize, sources: &[String]) -> usize {
    let mut made = 0;
    for _ in 0..times {
        for src in sources {
            made += match pass {
                "lex" => lex(src, whole(src), &mut Vec::new()).map_or(0, |t| t.len()),
                "parse" => parse_all(src, whole(src)).map_or_else(|d| d.len(), |(_, t)| t.len()),
                _ => format(src).map_or(0, |t| t.len()),
            };
        }
    }
    made
}
