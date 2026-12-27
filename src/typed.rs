//! The typed tree of each definition in one plain form, or why it was refused, which `self/` prints as well
//! (`self typed`). It is there to compare `self/` with this compiler, and `self/typedump.wave` says the same in the same
//! words.

use crate::ast::{Item, ItemKind, Span, Wait};
use crate::check;
use crate::diag::Diag;
use crate::hir::{Block, Callee, Ex, ExKind, LetGo, Local, Origin, Pat, St, StKind};
use crate::embed::Embedded;
use crate::interp::{Files, Interp, Value};
use crate::source::Source;
use crate::types::{self, Ty};
use std::fmt::Write;
use std::sync::Arc;

struct Printer {
    out: String,
    /// Where the part that is printed begins, since places are counted from there.
    start: usize,
}

/// What stands before `check` is printed by `dump --names`; here it is one line.
pub fn typed(source: Arc<Source>) -> String {
    let scoped = source.parts.iter().any(|p| !crate::scope::later(&p.toks).is_empty());
    if !source.slips.is_empty() || scoped || !source.refused.is_empty() {
        return "part before\n".into();
    }
    let (world, diags) = types::collect(source.clone());
    // What stands between Wave and C is told apart, and dropped.
    if diags.iter().any(|d| d.refuses() && !d.code.starts_with("E08")) {
        return "part before\n".into();
    }
    let (program, diags) = check::check(&world);
    let (items, whole) = diags.split_at(program.said_in_items);
    // Only a program that is right in every other way is looked at for its sizes, and its constants are computed after
    // that.
    let right = !diags.iter().any(Diag::refuses);
    let mut large = if right { crate::size::limits(&world, &program) } else { vec![] };
    // Ownership is looked at in what is right so far, as `check` does it: a body with a type error hides its own later
    // checks, and nobody else's.
    let wrong = |from: usize, to: usize| diags.iter().any(|d| d.refuses() && (from..to).contains(&d.at.start));
    let mut fine = program.clone();
    fine.keep(|f| !wrong(f.at.start, f.body.end.end));
    fine.tests.retain(|t| !wrong(t.1.start, t.1.end));
    let (owned, let_go) = crate::flow::check(&world, &fine);
    let moves = right && large.is_empty() && owned.iter().any(Diag::refuses);
    let computed = right && large.is_empty() && !moves;
    if computed {
        large = crate::compute_constants(&world, &program);
    }
    let whole: Vec<&Diag> = whole.iter().chain(&large).filter(|d| d.refuses() && !d.code.starts_with("E08")).collect();
    let mut p = Printer { out: "part bodies\n".into(), start: 0 };
    let (mut fns, mut consts, mut tests, mut invariants) = (program.fns.iter(), program.consts.iter(), program.tests.iter(), program.invariants.iter());
    for part in &source.parts {
        p.start = part.start;
        for item in &part.file.items {
            let inside: Vec<&Diag> = items.iter().filter(|d| d.refuses() && !d.code.starts_with("E08") && item.at.start <= d.at.start && d.at.start < item.at.end).collect();
            // What the item was lowered to, taken whether it is printed or not, so the lists stay in step.
            let (func, constant, test, invariant) = match &item.kind {
                ItemKind::Fn(_) | ItemKind::ExternC(..) => (1, false, false, 0),
                ItemKind::Impl { interface, target, fns, .. } => {
                    let found = world.whole(&interface.text(), interface.at).zip(world.whole(&target.name(), target.at));
                    let count = found.map_or(0, |(i, t)| fns.iter().filter(|f| world.fns.contains_key(&(types::impl_module(&i, &t), f.head.name.text.clone()))).count());
                    (count, false, false, 0)
                }
                ItemKind::Const(..) => (0, true, false, 0),
                ItemKind::Test(..) => (0, false, true, 0),
                ItemKind::Type(t) => (0, false, false, t.invariants.len()),
                ItemKind::Interface(..) => (0, false, false, 0),
            };
            let taken: Vec<_> = fns.by_ref().take(func).collect();
            let constant = constant.then(|| consts.next().unwrap());
            let test = test.then(|| tests.next().unwrap());
            let held: Vec<_> = invariants.by_ref().take(invariant).collect();
            if matches!(item.kind, ItemKind::Interface(..)) || matches!(&item.kind, ItemKind::Type(t) if t.invariants.is_empty()) {
                continue;
            }
            p.heading(part, item);
            if !inside.is_empty() {
                p.findings("  error", &source, &inside);
                continue;
            }
            for f in taken {
                p.line(1, format_args!("fn {}|{}", f.module, f.name));
                p.locals(&f.locals);
                for (word, list) in [("requires", &f.requires), ("ensures", &f.ensures), ("audit-requires", &f.audit_requires), ("audit-ensures", &f.audit_ensures)] {
                    for e in list {
                        p.line(1, word);
                        p.ex(2, e);
                    }
                }
                p.line(1, format_args!("result {}", f.result));
                for e in &f.examples {
                    p.line(1, format_args!("example {}", e.traps));
                    p.ex(2, &e.value);
                }
                if let Some(e) = &f.fallback {
                    p.line(1, "fallback");
                    p.ex(2, e);
                }
                p.block(1, &f.body);
            }
            if let Some((name, locals, value)) = constant {
                p.line(1, format_args!("const {name}"));
                p.locals(locals);
                p.ex(2, value);
                if computed && let Ok(found) = Interp::new(&world, &program, Files::in_memory()).known(name) {
                    p.line(1, format_args!("value {}", plain(&found)));
                }
            }
            if let Some((_, _, locals, body)) = test {
                p.locals(locals);
                p.block(1, body);
            }
            for (_, locals, value) in held {
                p.line(1, "invariant");
                p.locals(locals);
                p.ex(2, value);
            }
            let within = |at: Span| item.at.start <= at.start && at.start < item.at.end;
            let flows: Vec<&Diag> = owned.iter().filter(|d| within(d.at)).collect();
            p.findings("  flow", &source, &flows);
            p.drops(&let_go, within);
        }
    }
    p.out.push_str("whole\n");
    p.findings("  error", &source, &whole);
    p.out
}

/// The value of a constant in the one form that `self/` prints too.
fn plain(v: &Value) -> String {
    let several = |all: &[Value]| all.iter().map(plain).collect::<Vec<_>>().join(", ");
    match v {
        Value::Unit => "()".into(),
        Value::Int(n, _) => n.to_string(),
        // Chips and compilers leave different bits for what is not a number.
        Value::Float(x, _) if x.is_nan() => "nan".into(),
        Value::Float(x, _) => format!("f{}", x.to_bits()),
        Value::Bool(x) => x.to_string(),
        Value::Str(s) => format!("\"{}\"", escaped(s)),
        Value::Embedded(Embedded::Text(s)) => format!("\"{}\"", escaped(s)),
        Value::Embedded(Embedded::Bytes(all)) => format!("[{}]", all.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")),
        Value::List(all) => format!("[{}]", several(all)),
        Value::Struct(_, all) => format!("({})", several(all)),
        Value::Variant(_, i, all) => format!("#{i}({})", several(all)),
        Value::Range(a, b, _) => format!("{a}..{b}"),
        Value::Fn(name) => format!("fn {name}"),
        // What no constant should hold: `self/` says none of it.
        _ => "other".into(),
    }
}

/// Text in one line: printable ASCII as it is, and every other byte as two digits.
fn escaped(text: &str) -> String {
    let mut out = String::new();
    for b in text.bytes() {
        if (b' '..=b'~').contains(&b) && b != b'\\' && b != b'"' {
            out.push(b.into());
        } else {
            write!(out, "\\{b:02x}").unwrap();
        }
    }
    out
}

impl Printer {
    fn line(&mut self, depth: usize, text: impl std::fmt::Display) {
        writeln!(self.out, "{:width$}{text}", "", width = 2 * depth).unwrap();
    }

    fn at(&self, at: Span) -> String {
        format!("{}..{}", at.start - self.start, at.end - self.start)
    }

    fn heading(&mut self, part: &crate::source::Part, item: &Item) {
        let at = self.at(item.at);
        self.line(0, format_args!("def {} {at}", part.path));
    }

    fn findings(&mut self, word: &str, source: &Source, found: &[&Diag]) {
        let mut lines: Vec<(usize, usize, String)> = found.iter().map(|d| {
            let n = source.number(d.at);
            let part = &source.parts[n];
            let (start, end) = (d.at.start - part.start, d.at.end - part.start);
            (n, start, format!("{word} {} {} {start}..{end}", d.code, part.path))
        }).collect();
        lines.sort();
        lines.into_iter().for_each(|l| self.out.push_str(&(l.2 + "\n")));
    }

    /// What an arm lets go of because another one gave it away, by where the whole stands and the number of the arm.
    fn drops(&mut self, let_go: &LetGo, within: impl Fn(Span) -> bool) {
        let mut arms: Vec<_> = let_go.iter().filter(|((at, _), _)| within(*at)).collect();
        arms.sort_by_key(|((at, arm), _)| (at.start, at.end, *arm));
        for ((at, arm), drops) in arms {
            let taken: Vec<usize> = drops.iter().flat_map(St::takes).collect();
            let at = self.at(*at);
            self.line(1, format_args!("drops {at} {arm} {taken:?}"));
        }
    }

    fn locals(&mut self, locals: &[Local]) {
        for (i, l) in locals.iter().enumerate() {
            let origin = match l.origin {
                Origin::Owned { mutable: false } => "owned",
                Origin::Owned { mutable: true } => "owned-var",
                Origin::Ref { mutable: false } => "lent",
                Origin::Ref { mutable: true } => "lent-mut",
            };
            let at = self.at(l.at);
            self.line(1, format_args!("local {i} \"{}\" {} {origin} {at}", escaped(&l.name), l.ty));
        }
    }

    fn block(&mut self, depth: usize, b: &Block) {
        let (at, end) = (self.at(b.at), self.at(b.end));
        self.line(depth, format_args!("block {at} {end} {}", b.ty));
        b.stmts.iter().for_each(|s| self.st(depth + 1, s));
        if let Some(v) = &b.value {
            self.line(depth + 1, "value");
            self.ex(depth + 2, v);
        }
    }

    fn st(&mut self, depth: usize, s: &St) {
        let at = self.at(s.at);
        match &s.kind {
            StKind::Let(i, v) => {
                self.line(depth, format_args!("let {i} {at}"));
                self.ex(depth + 1, v);
            }
            StKind::Destructure(all, v) => {
                self.line(depth, format_args!("destructure {all:?} {at}"));
                self.ex(depth + 1, v);
            }
            StKind::Assign(op, place, v) => {
                let op = op.map_or_else(|| "=".into(), |op| format!("{op:?}"));
                self.line(depth, format_args!("assign {op} {at}"));
                self.ex(depth + 1, place);
                self.ex(depth + 1, v);
            }
            StKind::Do(e) => {
                self.line(depth, format_args!("do {at}"));
                self.ex(depth + 1, e);
            }
            StKind::Discard(e) => {
                self.line(depth, format_args!("discard {at}"));
                self.ex(depth + 1, e);
            }
            StKind::Defer { on_error, stmt } => {
                self.line(depth, format_args!("defer {on_error} {at}"));
                self.st(depth + 1, stmt);
            }
            StKind::Assert(e) => {
                self.line(depth, format_args!("assert {at}"));
                self.ex(depth + 1, e);
            }
            StKind::Failed(e) => {
                self.line(depth, format_args!("failed {at}"));
                self.ex(depth + 1, e);
            }
            StKind::For { binds, seq, body, .. } => {
                self.line(depth, format_args!("for {binds:?} {at}"));
                self.ex(depth + 1, seq);
                self.block(depth + 1, body);
            }
            StKind::While(cond, body) => {
                self.line(depth, format_args!("while {at}"));
                self.ex(depth + 1, cond);
                self.block(depth + 1, body);
            }
            StKind::Par { seq, item } => {
                self.line(depth, format_args!("par {at}"));
                self.ex(depth + 1, seq);
                self.ex(depth + 1, item);
            }
            StKind::AwaitPar { seq, over, next, run } => {
                self.line(depth, format_args!("await-par {over:?} {next} {at}"));
                self.ex(depth + 1, seq);
                self.ex(depth + 1, run);
            }
            StKind::Yield(e) => {
                self.line(depth, format_args!("yield {at}"));
                self.ex(depth + 1, e);
            }
        }
    }

    fn types(all: &[Ty]) -> String {
        all.iter().map(Ty::to_string).collect::<Vec<_>>().join(" ")
    }

    fn pat(p: &Pat) -> String {
        match p {
            Pat::Any => "_".into(),
            // Which of the two it is matters to the holds, which self/ does not have yet.
            Pat::Bind(i) => format!("bind {i}"),
            Pat::Copied(i) => format!("copied {i}"),
            Pat::Int(n) => n.to_string(),
            Pat::Bool(b) => b.to_string(),
            Pat::Str(s) => format!("\"{}\"", escaped(s)),
            Pat::Variant(of, i, parts) => format!("{of}#{i}({})", parts.iter().map(Self::pat).collect::<Vec<_>>().join(", ")),
        }
    }

    fn ex(&mut self, depth: usize, e: &Ex) {
        let mut inside: Vec<&Ex> = Vec::new();
        let mut blocks: Vec<&Block> = Vec::new();
        let head = match &e.kind {
            ExKind::Bad => "bad".into(),
            ExKind::Int(n) => format!("int {n}"),
            ExKind::Float(x) => format!("float {}", x.to_bits()),
            ExKind::Bool(b) => format!("bool {b}"),
            ExKind::Str(s) => format!("str \"{}\"", escaped(s)),
            ExKind::Join(all) => {
                inside.extend(all);
                "join".into()
            }
            ExKind::Local(i) => format!("local {i}"),
            ExKind::Const(n) => format!("const {n}"),
            ExKind::File(_) => "file".into(),
            ExKind::FnName(n) => format!("fn-name {n}"),
            ExKind::Field(of, i) => {
                inside.push(of);
                format!("field {i}")
            }
            ExKind::Index(a, b) => {
                inside.extend([&**a, b]);
                "index".into()
            }
            ExKind::Range(a, b) => {
                inside.extend([&**a, b]);
                "range".into()
            }
            ExKind::Call { callee, types, args, fails, wait, heap } => {
                let to = match callee {
                    Callee::Fn(m, n, _) => format!("fn {m}|{n}"),
                    Callee::Method(i, n, _) => format!("method {i}|{n}"),
                    Callee::Value(f) => {
                        inside.push(f);
                        "value".into()
                    }
                };
                let modes = args.iter().map(|a| format!("{:?}", a.0)).collect::<Vec<_>>().join(" ");
                inside.extend(args.iter().map(|a| &a.1));
                let wait = match wait {
                    Wait::No => "no",
                    Wait::Inside => "inside",
                    Wait::Boxed => "boxed",
                };
                format!("call {to} [{}] fails [{}] wait {wait} heap {heap} modes [{modes}]", Self::types(types), Self::types(fails))
            }
            ExKind::Struct(all) => {
                inside.extend(all);
                "struct".into()
            }
            ExKind::Variant(i, all) => {
                inside.extend(all);
                format!("variant {i}")
            }
            ExKind::SomeRef(a) => {
                inside.push(a);
                "some-ref".into()
            }
            ExKind::NoRef => "no-ref".into(),
            ExKind::Array(all) => {
                inside.extend(all);
                "array".into()
            }
            ExKind::Neg(a) | ExKind::Not(a) | ExKind::BitNot(a) | ExKind::Convert(a) | ExKind::Truncate(a) | ExKind::Box(a) | ExKind::Dyn(a) | ExKind::Copy(a) | ExKind::Move(a) | ExKind::Old(a) | ExKind::MutRef(a) | ExKind::Try(a) | ExKind::CatchResult(a) => {
                inside.push(a);
                match &e.kind {
                    ExKind::Neg(_) => "neg",
                    ExKind::Not(_) => "not",
                    ExKind::BitNot(_) => "bit-not",
                    ExKind::Convert(_) => "convert",
                    ExKind::Truncate(_) => "truncate",
                    ExKind::Box(_) => "box",
                    ExKind::Dyn(_) => "dyn",
                    ExKind::Copy(_) => "copy",
                    ExKind::Move(_) => "move",
                    ExKind::Old(_) => "old",
                    ExKind::MutRef(_) => "mut-ref",
                    ExKind::Try(_) => "try",
                    _ => "catch-result",
                }
                .into()
            }
            ExKind::Binary(op, a, b) => {
                inside.extend([&**a, b]);
                format!("binary {op:?}")
            }
            ExKind::End => "end".into(),
            ExKind::CatchBlock(call, i, b) => {
                inside.push(call);
                blocks.push(b);
                format!("catch {i}")
            }
            ExKind::Block(b) => {
                blocks.push(b);
                "block".into()
            }
            ExKind::If(cond, then, other) => {
                inside.push(cond);
                inside.extend(other.as_deref());
                blocks.push(then);
                "if".into()
            }
            ExKind::With { binds, value, body, other } => {
                inside.push(value);
                blocks.push(body);
                blocks.extend(other);
                format!("with {binds:?}")
            }
            ExKind::Lock(all) => {
                inside.extend(all);
                "lock".into()
            }
            ExKind::Match { mode, value, arms } => {
                let patterns: Vec<String> = arms.iter().map(|a| a.patterns.iter().map(Self::pat).collect::<Vec<_>>().join(" | ")).collect();
                inside.push(value);
                inside.extend(arms.iter().map(|a| &a.body));
                format!("match {mode:?} [{}]", patterns.join("; "))
            }
            ExKind::Quant { all, bind, range, body } => {
                inside.push(range);
                blocks.push(body);
                format!("quant {all} {bind}")
            }
            ExKind::Nursery { name, within, body, fails, .. } => {
                inside.extend(within.as_deref());
                blocks.push(body);
                format!("nursery {name} fails [{}]", Self::types(fails))
            }
            ExKind::Spawn { nursery, task, wait, times } => {
                inside.push(task);
                format!("spawn {nursery} {wait:?} {times}")
            }
            ExKind::Closure { captures, params, locals, body } => {
                blocks.push(body);
                let captures: Vec<String> = captures.iter().map(|c| format!("{:?} {}", c.0, c.1)).collect();
                format!("closure [{}] {params:?} {}..{}", captures.join(", "), locals.0, locals.1)
            }
            ExKind::Return(v) => {
                inside.extend(v.as_deref());
                "return".into()
            }
            ExKind::Fail(v) => {
                inside.push(v);
                "fail".into()
            }
            ExKind::Break => "break".into(),
            ExKind::Continue => "continue".into(),
        };
        let at = self.at(e.at);
        self.line(depth, format_args!("{head} : {} {at}", e.ty));
        inside.into_iter().for_each(|x| self.ex(depth + 1, x));
        blocks.into_iter().for_each(|b| self.block(depth + 1, b));
    }
}
