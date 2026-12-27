//! Bodies: names, types, failures and effects. Each body is checked alone, against signatures only.

use crate::ast::{self, *};
use crate::clause::{self, Shapes};
use crate::content;
use crate::diag::{Class as Fixer, Diag, Edit};
use crate::embed::{self, Embedded};
use crate::growth;
use crate::hir::{self, Callee, Ex, ExKind, Func, Local, Origin, Pat, Program, St, StKind};
use crate::settings::Vouched;
use crate::size::{MOST_TYPES, count};
use crate::source::{apart, short, whole};
use crate::types::*;
use std::collections::HashMap;
use std::sync::Arc;

mod atomics;
mod isolate;
mod longer;
mod par;

/// Where `f(x)` is looked up, by the type of `x`. The file's own functions and `core` come on top.
pub(crate) const NAMESPACES: &[(&str, &[&str])] = &[
    ("string", &["string", "str"]),
    ("str", &["str"]),
    ("vec", &["vec", "slice"]),
    ("array", &["array", "slice"]),
    ("buf", &["buf"]),
    ("ringbuf", &["ringbuf"]),
    ("slice", &["slice"]),
    ("slice.gap", &["slice"]),
    ("map", &["map"]),
    ("store", &["store"]),
    ("pool", &["pool"]),
    ("option", &["option"]),
    ("blob", &["blob"]),
    ("items", &["items"]),
    ("channel.sender", &["channel"]),
    ("channel.receiver", &["channel"]),
    ("channel.slot", &["channel"]),
    ("signal", &["signal"]),
    ("hook", &["hook"]),
    ("mutex", &["mutex"]),
    ("atomic", &["atomic"]),
    ("fs.file", &["fs"]),
    ("fs.temp_file", &["fs"]),
    ("fs.appended", &["fs"]),
    ("net.conn", &["net"]),
    ("net.reading", &["net"]),
    ("net.writing", &["net"]),
    ("net.listener", &["net"]),
    ("rand.repeatable", &["rand"]),
    ("simd.u8x16", &["simd"]),
    ("proc.command", &["proc"]),
    ("proc.child", &["proc"]),
];
/// These hold types and need no import.
pub(crate) const ALWAYS: &[&str] = &["core", "option", "vec", "slice", "map", "store", "pool", "str", "string", "array", "buf", "ringbuf", "blob", "items", "channel", "signal", "atomic", "hook", "mutex"];

/// A `defer` runs while its block is already being left.
const STAYS: &str = "a deferred statement cannot leave, declare or defer";

/// Library functions that say what a `test` finds, so that nothing outside of its own block can call them.
pub(crate) const IN_TESTS: &[(&str, &str)] = &[("env", "pretend"), ("proc", "pretend"), ("proc", "pretend_asked"), ("clock", "pretend")];

/// How a task is started, for whoever wrote it another way.
/// The most that a nursery of a fixed size has room for. Its tasks lie in the frame of one function.
const PLACES: i128 = 1024;
const SPAWN: &str = "`await nursery n { spawn(n, fn[…]() { … }) }`";

/// Library functions whose time grows with their input. The rest take the same time whatever they are given.
const GROWS: &[(&str, &str)] = &[
    ("slice", "sort"), ("slice", "sort_by"), ("slice", "count"), ("slice", "sum"), ("slice", "dot"), ("parallel", "joined"), ("vec", "append"), ("vec", "append_moved"), ("vec", "insert_at"),
    ("vec", "remove_at"), ("vec", "clear"), ("vec", "turn"), ("str", "words"), ("str", "lines"), ("str", "split"), ("items", "collect"), ("slice", "join"), ("slice", "same_bytes"), ("slice", "find_bytes"),
    ("str", "trim"), ("str", "find"), ("str", "contains"), ("str", "starts_with"), ("str", "ends_with"), ("str", "parse_i64"), ("str", "parse_f64"),
    ("str", "replace_all"), ("str", "repeat"), ("str", "ascii_upper"), ("str", "ascii_lower"),
    ("rand", "shuffle"), ("rand", "secret_bytes"), ("proc", "command"), ("isolate", "run"),
    ("string", "append"), ("string", "from_bytes"), ("string", "view"), ("string", "from_c"), ("blob", "new"), ("array", "filled"), ("array", "from_fn"), ("vec", "drain"), ("buf", "drain"), ("ringbuf", "drain"), ("store", "drain"), ("pool", "drain"), ("array", "drain"),
];

/// Why evaluating `e` takes longer for bigger input, if it does. `open` holds the functions being looked at.
fn grows(w: &World, p: &Program, e: &Ex, open: &mut Vec<(String, String)>) -> Option<String> {
    let mut why = None;
    e.walk(&mut |x| {
        let found = match &x.kind {
            ExKind::Copy(inner) if !w.copies_at_once(&inner.ty) => Some(format!("copies a `{}`", inner.ty)),
            ExKind::Old(inner) if !w.copies_at_once(&inner.ty) => Some(format!("copies a `{}`", inner.ty)),
            ExKind::Join(_) => Some("builds a string".into()),
            ExKind::Call { callee: Callee::Value(_), .. } => Some("calls a function it was given".into()),
            ExKind::Call { callee: Callee::Method(interface, name, _), .. } => {
                let mut all = p.fns.iter().filter(|f| f.name == *name && f.module.strip_prefix(interface.as_str()).is_some_and(|m| m.starts_with(" for ")));
                all.find_map(|f| walks(w, p, f, open))
            }
            ExKind::Call { callee: Callee::Fn(module, name, _), .. } => {
                if GROWS.contains(&(module, name)) {
                    Some(format!("calls `{name}`, which walks its input"))
                } else {
                    p.fns.iter().find(|f| f.module == *module && f.name == *name).and_then(|f| walks(w, p, f, open))
                }
            }
            _ => None,
        };
        why = why.take().or(found);
    });
    why
}

/// The same for calling `f`.
fn walks(w: &World, p: &Program, f: &Func, open: &mut Vec<(String, String)>) -> Option<String> {
    let key = (f.module.clone(), f.name.clone());
    if open.contains(&key) {
        return Some(format!("`{}` calls itself", f.name));
    }
    if f.body.loops() {
        return Some(format!("`{}` loops", f.name));
    }
    open.push(key);
    let mut parts = Vec::new();
    f.body.parts(&mut parts);
    let found = parts.into_iter().find_map(|x| grows(w, p, x, open));
    open.pop();
    found
}

/// Values that say whether something went well, and what to do with one. Dropping it may drop a failure, so no edit is
/// offered: `_ = …` is for the author to write.
const TELLS: &[(&str, &str)] = &[
    ("bool", "test it, as in `if … { … }`, or hand it on. Only `_ = …` ignores it, and says so"),
    ("option", "say with `match` what happens when it is `none`, or hand it on. Only `_ = …` ignores it, and says so"),
    ("result", "say with `match` what happens when it is an `err`, or hand it on. Only `_ = …` ignores it, and says so"),
    ("channel.next", "say with `match` what happens to an `item`, when it is `empty` and when it is `over`. Only `_ = …` throws an item away, and says so"),
    ("maybe", "open it, and say what happens when it is absent: `with x = … { … } else { … }`"),
];
const C_TELLS: &str = "C reports a failure in what it gives back, so look at it. Only `_ = …` ignores it, and says so";

/// What to do with the pieces of a text, other than looping over them.
const PIECES: &str = "pieces of text can only be looped over; `collect(…)` copies them into a `vec[string]`";

const LAST: &str = "`main` cannot fail: handle it with `catch e { … }`, once for all if they are in a function that `fails`";

fn of_text(ty: &Ty) -> bool {
    *peel(ty) == Ty::of("items", Ty::named("str"))
}

/// What a body does and nobody declares: that is gathered and not checked.
#[derive(Clone, Copy, PartialEq)]
enum Gathers {
    Nothing,
    /// In a `test`, which ends with what it fails with.
    Test,
    /// In the block of a nursery, whose failures are those of the nursery.
    Failures,
    /// In a closure.
    Everything,
}

/// A nursery whose tasks may be started here.
struct Nursery {
    local: usize,
    grows: bool,
    /// What its tasks fail with.
    fails: Vec<Ty>,
}

/// What a `return` here does.
#[derive(Clone)]
enum Returns {
    /// Gives a value of this type.
    Value(Ty),
    /// Gives a value that nothing around the closure decides. The first `return` does, or else the end. What is known
    /// of its type says what a list in brackets becomes.
    Undecided(Option<Ty>),
    /// Nothing: a deferred statement runs while the function is already leaving.
    Deferred,
    /// Nothing: a clause or a constant ends in its value.
    Clause,
    /// Nothing: an item of a `par for` ends alone, with `continue`. It is a function, or a round of a loop.
    Item(Across),
}

/// What a function or closure may do, and what it has done so far.
struct Frame {
    ret: Returns,
    /// The result is a reference, so its final value is not moved out.
    lends: Option<(bool, bool)>,
    fails: Vec<Ty>,
    needs: Vec<String>,
    /// Whether `fails` and `needs` say what may be done, or what was done.
    gathers: Gathers,
    /// One entry per open loop: whether a `break` leaves it.
    loops: Vec<bool>,
    /// What each `yield` gives, in the body of an `access fn` or an `iter fn`.
    yields: Option<Ty>,
    /// In the block of a `lock`, but not in a closure there, which runs only where it is called.
    locked: bool,
}

/// What a `lock` block may need, or why it may not. Whatever is not here is refused as well.
const IN_LOCK: &[(&str, par::Fit)] = &[
    ("alloc", Ok(())),
    ("par", Ok(())),
    ("io.clock", Ok(())),
    ("io.rand", Ok(())),
    ("io.env", Ok(())),
    ("io.fs.read", Ok(())),
    ("io.fs.write", Ok(())),
    ("io.net.connect", Ok(())),
    ("io.net.listen", Ok(())),
    ("io.proc", Ok(())),
    ("ffi", Ok(())),
    (VOUCHED, Ok(())),
    (THREADS, Ok(())),
    ("io.term", Err("and whoever reads at the other end may be slow; print after the block")),
    ("io", Err("which has `io.term` in it")),
    ("suspend", Err("which would keep the mutex while the task waits; wait before the block or after it")),
    ("lock", Err("and one that waits while it holds another can wait for ever; take both at once with `lock(a, b)`")),
];

struct Cx<'a> {
    w: &'a World,
    diags: Vec<Diag>,
    /// The nurseries around this point, but none from outside a closure or a deferred statement.
    nurseries: Vec<Nursery>,
    generics: Vec<Generic>,
    locals: Vec<Local>,
    scopes: Vec<Vec<(String, usize)>>,
    frames: Vec<Frame>,
    def: String,
    /// Inside an `ensures`, where `result` and `old` mean something: the parameters that were moved in and are gone.
    moved_in: Option<Vec<usize>>,
    /// `all` and `any` mean something here.
    in_audit: bool,
    /// Whether the loop checked last can be left by `break`.
    left_loop: bool,
    /// The call that a `with` or a `for` is about to open, and the kind of function it opens.
    opened: Option<(Span, FnKind)>,
    /// A name of this file that stands where a variant of the same name is wanted, and the enums that have it.
    meant: Option<(Span, Vec<String>)>,
    /// Where `isolate.outside` may stand: right among what the work of an isolate takes.
    asked: Vec<Span>,
    /// Whether the function being checked is public, and how it starts. Nothing else has a `needs`.
    head: Option<(bool, Head)>,
    /// What the body being checked fails with only because something it was given does.
    fails_like: Vec<Ty>,
    /// The word `let` before each name that has one, by where the name starts.
    lets: HashMap<usize, Span>,
    /// Where a `move` would make a name in a pattern own its value: in front of what is matched.
    matched: HashMap<usize, Span>,
    /// Whether the name that comes next is given to C, or to a `hook` for C.
    for_c: bool,
    /// `ffi` ends at the function that is being checked: its package answers for the C, and others see the function.
    answers: bool,
    /// How many of the locals are parameters of the function being checked.
    params: usize,
    /// The value of a constant is being checked, where `some` and a struct may hold texts.
    constant: bool,
    /// Where the value of that constant stands, which alone may be a file of the package.
    whole_value: Option<Span>,
    /// Where each type of the program is defined.
    types: HashMap<String, Span>,
    /// What a call of a function under this name may call, for each that a `let` made and that waits.
    held: HashMap<usize, Held>,
}

/// Locals of the function being checked that hold functions that wait. Whoever makes such a function lends it room for the
/// frame of one call, so a second call at the same time takes its frame from the heap.
#[derive(Clone, Default)]
struct Held {
    /// The value goes by these names.
    names: Vec<usize>,
    /// It took these along, or they were taken along by what it took.
    inside: Vec<usize>,
}

/// What is written in front of a call.
#[derive(Clone, Copy)]
struct Marks {
    /// `try` or `catch`.
    handled: bool,
    wait: Wait,
    /// Where they start.
    front: Span,
}

/// Takes the `await` off a call.
fn awaited(e: &Expr) -> (Wait, &Expr) {
    let ExprKind::Unary(UnOp::Await, inner) = &e.kind else { return (Wait::No, e) };
    match &inner.kind {
        ExprKind::Unary(UnOp::Box, call) => (Wait::Boxed, call),
        _ => (Wait::Inside, inner),
    }
}

/// The functions of a program with their numbers, by name.
type Named<'a> = HashMap<&'a str, Vec<(usize, &'a Func)>>;

fn by_name(p: &Program) -> Named<'_> {
    let mut fns = Named::new();
    p.fns.iter().enumerate().for_each(|(i, f)| fns.entry(&f.name).or_default().push((i, f)));
    fns
}

/// Those called `name` whose module is one that `at` lets through.
fn called<'a>(fns: &'a Named, name: &str, at: impl Fn(&str) -> bool + 'a) -> impl Iterator<Item = (usize, &'a Func)> {
    fns.get(name).into_iter().flatten().filter(move |(_, f)| at(&f.module)).copied()
}

/// Those that a call may mean, as far as its text says.
fn meant(fns: &Named, callee: &Callee) -> Vec<usize> {
    match callee {
        Callee::Fn(module, name, _) => called(fns, name, |m| m == module).map(|f| f.0).collect(),
        // Any of its implementations may be the one.
        Callee::Method(interface, name, _) => called(fns, name, |m| m.strip_prefix(interface.as_str()).is_some_and(|m| m.starts_with(" for "))).map(|f| f.0).collect(),
        Callee::Value(_) => vec![],
    }
}

/// Every function whose frame lies inside the one that `e` runs in, with the call that puts it there. Whoever writes a
/// closure lends it room, also where it is given to a call whose own frame is on the heap.
fn inside(fns: &Named, e: &Ex, out: &mut Vec<(usize, Span)>) {
    let mut parts = Vec::new();
    e.parts(&mut parts);
    if let ExKind::Call { callee, args, wait, .. } = &e.kind {
        match wait {
            Wait::No | Wait::Boxed => {}
            Wait::Inside => {
                let mut held = meant(fns, callee);
                let passed = args.iter().filter_map(|x| if let ExKind::FnName(n) = &x.1.kind { Some(apart(n)) } else { None });
                held.extend(passed.flat_map(|(module, name)| called(fns, name, move |m| m == module)).map(|f| f.0));
                held.sort();
                held.dedup();
                out.extend(held.into_iter().map(|i| (i, e.at)));
            }
        }
    }
    parts.into_iter().for_each(|x| inside(fns, x, out));
}

/// Calls that would put a function's frame inside itself.
fn endless_frames(p: &Program) -> Vec<(usize, Span)> {
    let fns = by_name(p);
    let holds: Vec<Vec<(usize, Span)>> = p.fns.iter().map(|f| {
        let (mut parts, mut out) = (Vec::new(), Vec::new());
        f.body.parts(&mut parts);
        parts.into_iter().for_each(|e| inside(&fns, e, &mut out));
        out
    }).collect();
    let holds = &holds;
    holds.iter().enumerate().flat_map(|(i, calls)| calls.iter().filter(move |c| reached(holds, c.0)[i]).map(move |c| (i, c.1))).collect()
}

/// Which functions the calls in `calls` lead to from `from`, itself included.
fn reached(calls: &[Vec<(usize, Span)>], from: usize) -> Vec<bool> {
    let (mut seen, mut todo) = (vec![false; calls.len()], vec![from]);
    while let Some(i) = todo.pop() {
        if !std::mem::replace(&mut seen[i], true) {
            todo.extend(calls[i].iter().map(|c| c.0));
        }
    }
    seen
}

/// Each `for` over an `iter fn` and `with` on an `access fn` in `body`: which of the program's functions it opens, where,
/// and what runs while that one is open.
fn openings<'a>(fns: &Named, body: &'a hir::Block) -> Vec<(usize, Span, &'a hir::Block)> {
    let loops = body.statements().into_iter().filter_map(|s| if let StKind::For { seq, body, .. } = &s.kind { Some((seq, body)) } else { None });
    let withs = body.exprs().into_iter().filter_map(|e| if let ExKind::With { value, body, .. } = &e.kind { Some((&**value, body)) } else { None });
    let opened = |(mut e, body): (&'a Ex, &'a hir::Block)| {
        while let ExKind::Try(inner) | ExKind::CatchBlock(inner, ..) = &e.kind {
            e = inner;
        }
        // Behind `box` the frame is on the heap.
        let ExKind::Call { callee: Callee::Fn(module, name, _), wait: Wait::No | Wait::Inside, .. } = &e.kind else { return None };
        let (i, _) = called(fns, name, |m| m == module).find(|(_, f)| f.sig.kind.opens())?;
        Some((i, e.at, body))
    };
    loops.chain(withs).filter_map(opened).collect()
}

/// Blocks that wait on top of a chain of open functions that has no end.
fn endless_openings(p: &Program) -> Vec<(usize, Span)> {
    let fns = by_name(p);
    let all: Vec<_> = p.fns.iter().map(|f| openings(&fns, &f.body)).chain(p.tests.iter().map(|t| openings(&fns, &t.3))).collect();
    let calls: Vec<Vec<(usize, Span)>> = all.iter().take(p.fns.len()).map(|o| o.iter().map(|o| (o.0, o.1)).collect()).collect();
    let endless = |from: usize| {
        let seen = reached(&calls, from);
        (0..calls.len()).any(|i| seen[i] && calls[i].iter().any(|c| reached(&calls, c.0)[i]))
    };
    all.iter().enumerate().flat_map(|(i, o)| o.iter().filter(|o| endless(o.0) && o.2.waits()).map(move |o| (i, o.1))).collect()
}

/// What a call through a signature builds.
enum Make {
    Fn(String),
    Method(String),
    Variant(usize),
    Struct,
}

pub fn check(w: &World) -> (Program, Vec<Diag>) {
    let items = || w.source.parts.iter().flat_map(|p| &p.file.items);
    let mut cx = Cx { held: HashMap::new(),
        w,
        diags: Vec::new(),
        nurseries: Vec::new(),
        generics: Vec::new(),
        locals: Vec::new(),
        scopes: Vec::new(),
        frames: Vec::new(),
        def: String::new(),
        moved_in: None,
        in_audit: false,
        left_loop: false,
        opened: None,
        meant: None,
        asked: vec![],
        head: None,
        fails_like: Vec::new(),
        lets: HashMap::new(),
        matched: HashMap::new(),
        for_c: false,
        answers: false,
        params: 0,
        constant: false,
        whole_value: None,
        types: items().filter_map(|i| if let ItemKind::Type(t) = &i.kind { Some((w.mine(&t.name), i.at)) } else { None }).collect(),
    };
    let mut p = Program::default();
    for item in items() {
        match &item.kind {
            ItemKind::Type(t) => {
                let name = w.mine(&t.name);
                for inv in &t.invariants {
                    let this = Ty::Named(name.clone(), t.generics.iter().map(|g| Ty::Param(g.name.text.clone())).collect());
                    let fields = w.fields(&this).unwrap_or_default();
                    cx.open(&t.name.text, &w.bounded(&t.generics), Returns::Clause, None, vec![], vec!["alloc".into()]);
                    // Fields are written bare, so each one stands for a place in local 0.
                    cx.locals.push(Local { name: String::new(), at: t.name.at, ty: this, origin: Origin::Ref { mutable: false } });
                    for (n, ty) in &fields {
                        cx.declare(&Name { at: t.name.at, text: n.clone() }, ty.clone(), Origin::Ref { mutable: false });
                    }
                    let value = cx.expr_as(inv, &Ty::named("bool"));
                    let mut open = Vec::new();
                    value.walk(&mut |x| {
                        // After the fields come the locals of its closures.
                        let field = if let ExKind::Local(i) = x.kind { i.checked_sub(1).and_then(|i| fields.get(i)) } else { None };
                        open.extend(field.filter(|f| w.open_field(&name, &f.0)).map(|f| (x.at, &f.0)));
                    });
                    for (at, field) in open {
                        cx.say("E0608", at, format!("`{field}` is `pub`, so what this says about it could be broken from outside, where nobody checks it")).hint("leave the `pub` out, and let a public function give the value");
                    }
                    p.invariants.push((name.clone(), cx.close(), value));
                }
            }
            ItemKind::Const(name, _, value) => {
                let whole = w.mine(name);
                cx.open(&whole, &[], Returns::Clause, None, vec![], vec![]);
                let ty = &w.consts[&whole];
                (cx.constant, cx.whole_value) = (true, Some(value.at));
                let value = cx.owned_as(value, ty);
                (cx.constant, cx.whole_value) = (false, None);
                match w.class(ty) {
                    Class::Linear => drop(cx.say("E0203", name.at, format!("everyone can use `{}`, so nothing makes sure that it is used up once", name.text)).hint("make it where it is needed")),
                    // Text lies in the program itself.
                    Class::View if !w.is_text(ty) && !matches!(value.kind, ExKind::File(_)) => drop(cx.say("E0201", name.at, format!("`{ty}` is a reference, and a constant keeps what it is made of")).hint("use an `array` for a list, and an `fnptr` for a function")),
                    Class::Copy | Class::Owned | Class::View => {}
                }
                if w.holds_shared(ty) {
                    cx.say("E0707", name.at, format!("`{}` could change while everyone can see it, and there are no global variables", name.text)).hint("make it in `main`, and pass it on");
                }
                p.consts.push((whole, cx.close(), value));
            }
            ItemKind::Fn(f) => {
                let key = w.function_key(&f.head.name);
                let sig = w.fns[&key].clone();
                p.fns.push(cx.func(item.public, key.0.clone(), sig.clone(), f));
                if key.0.is_empty() && sig.name == "main" && !starts(&sig) {
                    cx.say("E0108", f.head.name.at, "`main` takes nothing or one `vec[string]`, gives nothing or a whole number, and cannot fail".into());
                }
            }
            ItemKind::Impl { interface, target, fns, .. } => {
                let (Some(interface), Some(target)) = (w.whole(&interface.text(), interface.at), w.whole(&target.name(), target.at)) else { continue };
                let module = impl_module(&interface, &target);
                for f in fns {
                    if let Some(sig) = w.fns.get(&(module.clone(), f.head.name.text.clone())) {
                        p.fns.push(cx.func(item.public, module.clone(), sig.clone(), f));
                    }
                }
            }
            ItemKind::Test(name, body) => {
                // A test may do anything; it runs on the simulated runtime.
                let all = ["alloc", "suspend", "par", "lock", "io", "ffi"].map(String::from).to_vec();
                cx.open(&format!("test \"{name}\""), &[], Returns::Value(unit()), None, vec![], all);
                cx.frame().gathers = Gathers::Test;
                let body = cx.block(body, Some(&unit()));
                p.tests.push((name.clone(), item.at, cx.close(), body));
            }
            ItemKind::ExternC(_, f) => {
                let key = w.function_key(&f.head.name);
                p.fns.push(cx.func(item.public, key.0.clone(), w.fns[&key].clone(), f));
            }
            ItemKind::Interface(..) => {}
        }
    }
    for (name, _, value) in &p.consts {
        let ty = &w.consts[name];
        if let Some(at) = w.keeps_texts(ty).then(|| computed_text(w, &p.consts, value, ty, &mut vec![name.clone()])).flatten() {
            cx.def = name.clone();
            cx.say("E0201", at, format!("`{ty}` keeps its texts, and only a literal lives as long as the program does")).hint("write the text here, or name a constant that is one");
        }
    }
    p.said_in_items = cx.diags.len();
    let shapes = Shapes::new(&p);
    for f in &p.fns {
        cx.def = f.name.clone();
        for c in f.clauses().filter(|c| !cx.diags.iter().any(|d| d.code == "E0601" && d.at == c.at)).collect::<Vec<_>>() {
            for part in clause::parts(c).into_iter().filter(|part| shapes.settled(part) == Some(true)) {
                cx.say("E0601", part.at, "this is true for every value of its types, so it says nothing".into());
            }
        }
        for i in shapes.unmeasured(f) {
            let name = &f.sig.params[i].0;
            cx.say("E0802", f.locals[i].at, format!("C gets no length with `{name}`, so a `requires` must say how long it is"))
                .hint(format!("such as `requires i64(n) <= len({name})`: `len({name})` alone on one side, and on the other what C is told, or a number above zero"));
        }
    }
    for f in &p.fns {
        for c in f.requires.iter().chain(&f.ensures) {
            if let Some(why) = grows(w, &p, c, &mut Vec::new()) {
                cx.def = f.name.clone();
                cx.say("E0602", c.at, format!("a plain clause runs on every call, so it must take constant time; this one {why}"));
            }
        }
    }
    for (i, at) in endless_frames(&p) {
        cx.def = p.fns[i].name.clone();
        cx.say("E0703", at, "this can lead back to the function it is in, so the size of its frame is not known".into()).put(at, "box ", "write `await box`");
    }
    for (i, at) in endless_openings(&p) {
        cx.def = body_name(&p, i);
        cx.say("E0703", at, "the block waits while this is open, and this opens itself again, so the size of its frame is not known".into()).hint("collect what it gives in a `vec` first and wait after that, or let it need `suspend` and open itself with `await box`");
    }
    let types = items().filter_map(|i| if let ItemKind::Type(t) = &i.kind { Some((w.mine(&t.name), t.name.at)) } else { None });
    for step in growth::endless(w, &p, types) {
        cx.def = step.owner().into();
        cx.say("E0126", step.at, step.why()).hint("each of them would need code of its own, without end; go round with types that stay the same");
    }
    for (i, at) in atomics::spins(&p) {
        cx.def = body_name(&p, i);
        cx.say("E0709", at, "this loop only looks at an atomic again and again, and may keep its thread for ever".into()).hint("let whoever changes it `notify` a `signal` or send through a channel, and `await` that");
    }
    for d in cx.diags.iter_mut().filter(|d| ["E0602", "E0607"].contains(&d.code)) {
        let note = "mark the clause `audit`: then it runs in `check` and tests only";
        match clause_at(items(), d.at) {
            Some(at) => d.put(at, "audit ", note),
            None => d.hint("write a loop"),
        };
    }
    for (i, at, what) in isolate::starts_tasks(&p) {
        cx.def = body_name(&p, i);
        cx.say("E0715", at, format!("the work of an isolate waits, and somewhere it comes to {what}")).hint("do that around the isolate");
    }
    for (i, at) in isolate::asked_by_items(&p) {
        cx.def = body_name(&p, i);
        cx.say("E0712", at, "an item of this `await par for` comes to `proc.asked`, and only the tasks of the first thread hear that the program is asked to end".into()).hint("wait for it in a task beside the loop");
    }
    let stays = bodies(&p).any(|b| b.exprs().into_iter().any(|e| isolates(e).is_some_and(|work| work.ty.waits())));
    p.stays = stays;
    p.tasks = p.stays || has_tasks(w, &p);
    let par = bodies(&p).any(|b| b.statements().iter().any(|s| matches!(s.kind, StKind::Par { .. } | StKind::AwaitPar { .. })));
    p.par = par;
    let across = bodies(&p).any(|b| b.statements().iter().any(|s| matches!(s.kind, StKind::AwaitPar { .. })));
    p.called_back = p.fns.iter().any(|f| f.sig.kind.called_back());
    // A thread of C that has a sender wakes the tasks of another.
    let sends = bodies(&p).any(|b| b.exprs().into_iter().any(|e| hooks(e).is_some_and(|state| w.on_tasks(state))));
    p.across = across || sends;
    p.par |= sends;
    let calls = |of: fn(&str, &str) -> bool| bodies(&p).any(|b| b.exprs().into_iter().any(|e| matches!(&e.kind, ExKind::Call { callee: Callee::Fn(module, name, _), .. } if of(module, name))));
    (p.proc, p.isolates, p.par, p.reads_at) = (calls(|module, _| module == "proc"), calls(|module, _| module == "isolate"), p.par || calls(|module, _| module == "parallel"), calls(|module, name| (module, name) == ("fs", "read_at")));
    // The threads of such a loop wake each other through their drivers.
    p.io = p.across || p.tasks && bodies(&p).any(|b| b.exprs().into_iter().any(goes_out));
    p.away = p.io && bodies(&p).any(|b| b.exprs().into_iter().any(awaits_work));
    p.keep(|_| true);
    (p, cx.diags)
}

/// Where a text of this value of `want` is not written as a literal. `seen` are the constants looked into.
fn computed_text(w: &World, consts: &[(String, Vec<Local>, Ex)], e: &Ex, want: &Ty, seen: &mut Vec<String>) -> Option<Span> {
    if !w.is_text(want) {
        return None;
    }
    let Ty::Named(_, args) = want else { return None };
    // What each part of `e` is wanted as.
    let (parts, wanted): (&[Ex], Vec<Ty>) = match &e.kind {
        ExKind::Str(_) | ExKind::File(_) | ExKind::Bad => return None,
        // A constant that holds itself is refused elsewhere.
        ExKind::Const(name) if seen.contains(name) => return None,
        ExKind::Const(name) => {
            seen.push(name.clone());
            return consts.iter().find(|c| c.0 == *name).and_then(|c| computed_text(w, consts, &c.2, want, seen));
        }
        // The first argument of an `array` and of an `option` is what each of its parts is.
        ExKind::Array(parts) | ExKind::Variant(_, parts) => (parts, args[..1].to_vec()),
        ExKind::Struct(parts) => (parts, w.fields(want).map_or(vec![], |f| f.into_iter().map(|f| f.1).collect())),
        _ => return Some(e.at),
    };
    parts.iter().zip(wanted.iter().cycle()).find_map(|(p, t)| computed_text(w, consts, p, t, seen))
}

/// The definition that `bodies` gives in this place.
fn body_name(p: &Program, i: usize) -> String {
    p.fns.get(i).map_or_else(|| format!("test \"{}\"", p.tests[i - p.fns.len()].0), |f| f.name.clone())
}

/// The modules whose functions stand on the runtime of tasks.
const ON_TASKS: &[&str] = &["clock", "signal", "channel", "net", "proc"];

fn bodies(p: &Program) -> impl Iterator<Item = &hir::Block> {
    p.fns.iter().map(|f| &f.body).chain(p.tests.iter().map(|t| &t.3))
}

/// Whether `e` calls what blocks a thread, so that another one or the driver does it.
pub fn goes_out(e: &Ex) -> bool {
    match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, sig), .. } => ["fs", "net", "proc"].contains(&module.as_str()) || (&**module, &**name) == ("term", "read") || sig.kind == FnKind::C && sig.needs.iter().any(|n| n == "suspend") || awaits_work(e),
        _ => false,
    }
}

pub use isolate::asked;

/// An `await isolate.run`, whose work may go on on a helper thread.
pub fn awaits_work(e: &Ex) -> bool {
    matches!(&e.kind, ExKind::Call { wait: Wait::Inside | Wait::Boxed, .. }) && isolates(e).is_some_and(|work| !work.ty.waits())
}

/// The work, if this is an `isolate.run`.
pub fn isolates(e: &Ex) -> Option<&Ex> {
    match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if module == "isolate" && name == "run" => args.get(2).map(|a| &a.1),
        _ => None,
    }
}

/// The state, if this makes a hook.
pub fn hooks(e: &Ex) -> Option<&Ty> {
    match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), types, .. } if module == "hook" && name == "new" => types.first(),
        _ => None,
    }
}

fn has_tasks(w: &World, p: &Program) -> bool {
    p.fns.iter().map(|f| (&f.locals, &f.body)).chain(p.tests.iter().map(|t| (&t.2, &t.3))).any(|(locals, body)| on_tasks(w, locals, body) || body.exprs().into_iter().any(tells_time))
}

/// The runtime of tasks has the clock, but whoever asks for the time needs no task.
fn tells_time(e: &Ex) -> bool {
    matches!(&e.kind, ExKind::Call { callee: Callee::Fn(module, name, _), .. } if module == "clock" && name != "sleep")
}

/// Whether this body needs the runtime of tasks by itself.
pub fn on_tasks(w: &World, locals: &[Local], body: &hir::Block) -> bool {
    let starts = |e: &Ex| match &e.kind {
        ExKind::Nursery { .. } => true,
        ExKind::Call { callee: Callee::Fn(module, ..), .. } => ON_TASKS.contains(&module.as_str()) && !tells_time(e),
        _ => false,
    };
    locals.iter().any(|l| w.on_tasks(&l.ty)) || body.exprs().into_iter().any(starts)
}

/// The start of the plain `requires` or `ensures` around `at`.
fn clause_at<'a>(items: impl Iterator<Item = &'a Item>, at: Span) -> Option<Span> {
    let defs = items.flat_map(|i| match &i.kind {
        ItemKind::Fn(f) | ItemKind::ExternC(_, f) => std::slice::from_ref(f),
        ItemKind::Impl { fns, .. } => fns,
        ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Interface(..) | ItemKind::Test(..) => &[],
    });
    let plain = |c: &&Clause| !c.audit && matches!(c.kind, ClauseKind::Requires(_) | ClauseKind::Ensures(_));
    defs.flat_map(|f| &f.clauses).filter(plain).map(|c| c.at).find(|c| c.start <= at.start && at.end <= c.end)
}

impl Cx<'_> {
    // ---- bookkeeping

    fn open(&mut self, def: &str, generics: &[Generic], ret: Returns, lends: Option<(bool, bool)>, fails: Vec<Ty>, needs: Vec<String>) {
        self.def = def.into();
        self.head = None;
        self.answers = false;
        self.fails_like = Vec::new();
        self.generics = generics.to_vec();
        self.locals = Vec::new();
        self.held = HashMap::new();
        self.params = 0;
        self.scopes = vec![Vec::new()];
        self.frames = vec![Frame { ret, lends, fails, needs, gathers: Gathers::Nothing, loops: Vec::new(), yields: None, locked: false }];
    }

    fn close(&mut self) -> Vec<Local> {
        std::mem::take(&mut self.locals)
    }

    fn say(&mut self, code: &'static str, at: Span, message: String) -> &mut Diag {
        self.diags.push(Diag { def: self.def.clone(), ..Diag::new(code, at, message) });
        let d = self.diags.last_mut().unwrap();
        // What does not fit was perhaps meant for the variant.
        let misfit = matches!(code, "E0103" | "E0105" | "E0110" | "E0117" | "E0122");
        if let Some((name, owners)) = self.meant.take_if(|(name, _)| misfit && at.start <= name.start && name.start < at.end) {
            let own = self.w.source.text.get(name.start..name.end).unwrap_or("…");
            for of in owners {
                d.put(name, &format!("{of}."), format!("the `{own}` of this file goes first; write `{of}.{own}` for the variant"));
            }
        }
        d
    }

    /// Reports, and gives back an expression that fits everywhere, so one mistake is one message.
    fn bad(&mut self, code: &'static str, at: Span, message: String) -> Ex {
        self.say(code, at, message);
        Ex { at, ty: Ty::Never, kind: ExKind::Bad }
    }

    fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().unwrap()
    }

    fn find(&self, name: &str) -> Option<usize> {
        self.scopes.iter().rev().flat_map(|s| s.iter().rev()).find(|(n, _)| n == name).map(|(_, i)| *i)
    }

    /// Whether the program has something of its own by that name, which then goes before a form of the language.
    fn has_own(&self, name: &str, at: Span) -> bool {
        self.find(name).is_some() || self.w.fns.contains_key(&(self.w.source.module(at).to_string(), name.to_string()))
    }

    fn declare(&mut self, name: &Name, ty: Ty, origin: Origin) -> usize {
        let taken = self.find(&name.text).map(|i| self.locals[i].at).filter(|_| name.text != "_");
        if let Some(first) = taken {
            let d = self.say("E0118", name.at, format!("`{}` already has a meaning here; shadowing is an error", name.text));
            d.because.push((first, "the first one".into()));
        }
        self.locals.push(Local { name: name.text.clone(), at: name.at, ty, origin });
        let i = self.locals.len() - 1;
        self.scopes.last_mut().unwrap().push((name.text.clone(), i));
        i
    }

    fn need(&mut self, effect: &str, at: Span, who: &str) {
        if effect == OPEN {
            let d = self.say("E0501", at, format!("{who} runs a function whose type leaves open what it needs, and no `needs` can speak of it here"));
            d.hint("only the name of a parameter can stand in `needs`, so pass the parameter itself, or say `needs { … }` in its type");
            return;
        }
        if self.frame().locked && let Some(why) = self.unfit(IN_LOCK, effect) {
            self.say("E0716", at, format!("{who} needs `{effect}` in a `lock` block, {why}"));
        }
        let f = self.frames.last_mut().unwrap();
        if f.needs.iter().any(|have| covers(have, effect)) {
            return;
        }
        f.needs.push(effect.into());
        // Whoever calls a function that others see is told of C by nobody but the package that answers for it.
        if effect == "ffi" && f.gathers != Gathers::Everything && self.answers {
            return;
        }
        let f = self.frames.last_mut().unwrap();
        if f.gathers != Gathers::Everything {
            // Pushed above, so each missing effect is reported once per function.
            let def = self.def.clone();
            let head = self.head.clone();
            if vouched(effect) {
                self.say("E0502", at, format!("{who} calls C, and what `check` computes calls none")).hint("a `test` may call it, and so may an `example`; `wave ci` runs those");
                return;
            }
            let d = self.say("E0502", at, format!("{who} needs `{effect}`, which `{def}` does not declare"));
            let note = format!("add `{effect}` to its `needs`");
            match head {
                None => d.hint(note),
                // Granting an effect is the owner's business wherever others rely on its absence.
                Some((public, _)) if public || effect == "ffi" => d.fix(Fixer::Authority, note, vec![]),
                Some((_, h)) => d.fix(Fixer::Semantic, note, vec![match h.needs.last() {
                    _ if let Some(have) = h.needs.iter().find(|e| !e.wait && e.path.text() == passed(effect)) => Edit::before(have.path.at, WAITS),
                    Some(last) => Edit::after(last.path.at, &format!(", {effect}")),
                    None => {
                        // Where no clause is written, one goes behind the signature.
                        let gap = if h.needs_at.start == h.needs_at.end { " " } else { "" };
                        Edit::Replace(h.needs_at, format!("{gap}needs {{ {effect} }}"))
                    }
                }]),
            };
        }
    }

    /// Through whom one of these gets to C that a package answers for, for the end of a message.
    fn leads(&self, exprs: &[&Ex]) -> String {
        let named = |e: &Ex| match &e.kind {
            ExKind::FnName(name) => Some(apart(name)).map(|(m, n)| (m.to_string(), n.to_string())),
            ExKind::Call { callee: Callee::Fn(module, name, _), .. } => Some((module.clone(), name.clone())),
            _ => None,
        };
        exprs.iter().find_map(|e| self.w.reach.get(&named(e)?)).map_or(String::new(), |path| format!(": {}", path.join(" -> ")))
    }

    fn leads_of(&self, e: &Ex, need: &str) -> String {
        let mut parts = Vec::new();
        e.walk(&mut |x| parts.push(x));
        if vouched(need) { self.leads(&parts) } else { String::new() }
    }

    /// Converting shows how large a number of C is here, which only code that may call C sees. That goes for the clauses
    /// of such a function too, though they call nothing.
    fn sized(&mut self, at: Span) {
        let clause = matches!(self.frame().ret, Returns::Clause);
        let may = self.answers || self.head.as_ref().is_some_and(|(_, h)| h.needs.iter().any(|e| covers(&e.path.text(), "ffi")));
        if !(clause && may) {
            self.need("ffi", at, "converting a number of C");
        }
    }

    /// What a closure gives from here on, where its first `return` was the first to say.
    fn decided(&mut self, ty: Ty) -> Ty {
        if ty != Ty::Never {
            self.frame().ret = Returns::Value(ty.clone());
        }
        ty
    }

    /// Reports a pause that nothing marks. Where the signature says already that there are some, one thing can be meant.
    fn unmarked(&mut self, at: Span, message: String) {
        let class = if self.frames[0].needs.iter().any(|n| n == "suspend") { Fixer::Mechanical } else { Fixer::Semantic };
        self.say("E0701", at, message).fix(class, "put `await` in front", vec![Edit::before(at, "await ")]);
    }

    /// Whether a failure at `at` would have to leave `main`, which nothing calls that could handle it.
    fn last(&mut self, at: Span) -> bool {
        let begins = self.head.as_ref().is_some_and(|(_, h)| h.name.text == "main" && self.w.source.number(at) == 0);
        let f = self.frame();
        begins && f.gathers == Gathers::Nothing && !matches!(f.ret, Returns::Deferred)
    }

    /// Reports a failure that nothing handles. `front` is where a `try` would go, which a deferred statement may not have.
    fn unhandled(&mut self, at: Span, front: Span, message: String) {
        let deferred = matches!(self.frame().ret, Returns::Deferred);
        let last = self.last(at);
        let d = self.say("E0119", at, message);
        if last { d.hint(LAST) } else if deferred { d.hint("handle it with `catch e { … }`") } else { d.put(front, "try ", "put `try` in front, or handle it with `catch e { … }`") };
    }

    /// Whether a failure ends a `test` here, and nothing but the test.
    fn ends_test(&mut self) -> bool {
        let f = self.frame();
        f.gathers == Gathers::Test && !matches!(f.ret, Returns::Deferred)
    }

    /// What a `test` does with the failure in a local: it ends there and tells it, or the name of its type if it has no `show`.
    fn test_ends(&mut self, error: usize, at: Span) -> hir::Block {
        let (text, ty) = (Ty::named("string"), self.locals[error].ty.clone());
        let words = |s: String| Ex { at, ty: text.clone(), kind: ExKind::Str(s) };
        let why = if self.w.meets(&ty, "show", &self.generics) {
            Ex { at, ty: text.clone(), kind: ExKind::Join(vec![words("this failed with ".into()), Ex { at, ty, kind: ExKind::Local(error) }]) }
        } else {
            words(format!("this failed with `{ty}`"))
        };
        let leaves = Ex { at, ty: Ty::Never, kind: ExKind::Return(None) };
        hir::Block { at, end: at, stmts: vec![St { at, kind: StKind::Failed(why) }], value: Some(Box::new(leaves)), ty: Ty::Never }
    }

    fn may_fail(&mut self, ty: &Ty, at: Span) {
        let f = self.frames.last_mut().unwrap();
        if *ty == Ty::Never || f.fails.contains(ty) {
            return;
        }
        // `defer` reports what its statement fails with.
        if f.gathers != Gathers::Nothing || matches!(f.ret, Returns::Deferred) {
            f.fails.push(ty.clone());
            if self.w.class_in(ty, &self.generics) >= Class::Linear {
                self.say("E0401", at, format!("`{ty}` cannot be an error, because an error may be dropped"));
            }
            return;
        }
        let def = self.def.clone();
        let (head, last) = (self.head.clone(), self.last(at));
        let near = if let Ty::Named(name, args) = ty { Ty::Named(self.w.spelled(name, at), args.clone()) } else { ty.clone() };
        let d = self.say("E0122", at, format!("this can fail with `{ty}`, which `{def}` does not declare"));
        if last {
            d.hint(LAST);
            return;
        }
        let edit = head.map(|(_, h)| match h.fails.last() {
            Some(last) => Edit::after(last.at, &format!(" | {near}")),
            None if h.needs_at.start == h.needs_at.end => Edit::before(h.needs_at, &format!(" fails {near}")),
            None => Edit::before(h.needs_at, &format!("fails {near} ")),
        });
        d.fix(Fixer::Semantic, format!("add `{ty}` to its `fails`, or handle it with `catch e {{ … }}`"), edit.into_iter().collect());
    }

    // ---- functions

    fn func(&mut self, public: bool, module: String, sig: Arc<Sig>, f: &FnDef) -> Func {
        let failures = sig.fails.iter().cloned().chain(sig.fails_like.iter().map(|n| Ty::Param(n.clone()))).collect();
        let ret = if matches!(sig.lends, Some((_, true))) { Ty::of("maybe", sig.ret.clone()) } else { sig.ret.clone() };
        let yields = sig.kind.opens();
        self.open(&f.head.name.text, &sig.generics, Returns::Value(if yields { unit() } else { ret.clone() }), sig.lends, failures, sig.needs.clone());
        self.frame().yields = yields.then(|| ret.clone());
        self.head = Some((public, f.head.clone()));
        let package = &self.w.source.project.packages[self.w.source.part(f.head.name.at).expect("a function is in a file").package];
        // What gives a type to an interface is seen by all that see both.
        self.answers = package.vouched() != Vouched::No && (public || module.contains(" for "));
        for (p, (_, mode, ty)) in f.head.params.iter().zip(&sig.params) {
            let origin = match mode {
                Mode::Read => Origin::Ref { mutable: false },
                Mode::Mut => Origin::Ref { mutable: true },
                Mode::Move => Origin::Owned { mutable: true },
            };
            self.declare(&p.name, ty.absent_view().unwrap_or(ty).clone(), origin);
        }
        self.params = self.locals.len();
        // Clauses may allocate and nothing else, whatever the function does. They only look at the parameters.
        let origins: Vec<Origin> = self.locals.iter_mut().map(|l| std::mem::replace(&mut l.origin, Origin::Ref { mutable: false })).collect();
        let clause = Frame { ret: Returns::Clause, lends: None, fails: vec![], needs: vec!["alloc".into()], gathers: Gathers::Nothing, loops: vec![], yields: None, locked: false };
        let mine = std::mem::replace(self.frame(), clause);
        let bool = Ty::named("bool");
        let (mut requires, mut ensures, mut examples, mut changes) = (Vec::new(), Vec::new(), Vec::new(), None);
        let (mut audit_requires, mut audit_ensures) = (Vec::new(), Vec::new());
        self.scopes.push(Vec::new());
        let result = self.locals.len();
        self.locals.push(Local { name: "result".into(), at: f.head.name.at, ty: ret.clone(), origin: Origin::Ref { mutable: false } });
        for c in &f.clauses {
            self.in_audit = c.audit;
            match &c.kind {
                ClauseKind::Requires(e) => {
                    let e = self.expr_as(e, &bool);
                    self.vacuous(&e, |k| matches!(k, ExKind::Local(_)), "a parameter");
                    if c.audit { &mut audit_requires } else { &mut requires }.push(e);
                }
                ClauseKind::Ensures(e) => {
                    self.moved_in = Some((0..sig.params.len()).filter(|i| sig.params[*i].1 == Mode::Move && self.w.class(&sig.params[*i].2) != Class::Copy).collect());
                    // What was yielded is over by the time an `ensures` is checked.
                    if self.find("result").is_none() && !yields {
                        self.scopes.last_mut().unwrap().push(("result".into(), result));
                    }
                    let e = self.expr_as(e, &bool);
                    self.moved_in = None;
                    let changes: Vec<usize> = (0..sig.params.len()).filter(|i| sig.params[*i].1 == Mode::Mut).chain([result]).collect();
                    self.vacuous(&e, |k| matches!(k, ExKind::Local(i) if changes.contains(i)), "`result` or a `mut` parameter");
                    if c.audit { &mut audit_ensures } else { &mut ensures }.push(e);
                }
                ClauseKind::Example(e) | ClauseKind::Traps(e) => {
                    let traps = matches!(c.kind, ClauseKind::Traps(_));
                    if mine.needs.iter().any(|n| n != "alloc" && !vouched(n)) {
                        self.say("E0603", c.at, "only a function that needs at most `alloc` can have examples; write a `test`".into());
                    }
                    // An example calls the function from outside, where its parameters mean nothing.
                    let inside = std::mem::replace(&mut self.scopes, vec![Vec::new()]);
                    // Where it calls C, only a compiled program runs it.
                    let needs = self.frame().needs.clone();
                    self.frame().needs.extend([VOUCHED, THREADS].map(String::from));
                    let value = if traps { self.expr(e, None) } else { self.expr_as(e, &bool) };
                    self.frame().needs = needs;
                    self.scopes = inside;
                    examples.push(hir::Example { at: c.at, traps, value });
                }
                ClauseKind::Changes(paths) => {
                    let listed: Vec<_> = paths.iter().filter_map(|p| self.changed(&sig, p)).collect();
                    changes.get_or_insert_with(Vec::new).extend(listed);
                }
            }
        }
        self.in_audit = false;
        let fallback = f.fallback.as_ref().map(|e| {
            let inside = std::mem::replace(&mut self.scopes, vec![Vec::new()]);
            let e = self.expr_as(e, &sig.ret);
            self.scopes = inside;
            // It is wanted while the state may be in use, on any thread, and as often as C likes.
            let mut runs = None;
            e.walk(&mut |x| runs = runs.or(matches!(x.kind, ExKind::Call { .. } | ExKind::With { .. } | ExKind::Nursery { .. } | ExKind::Return(_)).then_some(x.at)));
            if let Some(at) = runs {
                self.say("E0806", at, "what C gets without the handler is known beforehand, so nothing runs for it".into()).hint("write a number, a constant or `{}`");
            }
            e
        });
        self.scopes.pop();
        self.locals.iter_mut().zip(origins).for_each(|(l, origin)| l.origin = origin);
        *self.frame() = mine;
        self.fails_like = sig.fails_like.iter().map(|n| Ty::Param(n.clone())).collect();
        let nothing = unit();
        let mut body = if sig.kind == FnKind::C {
            hir::Block { at: f.body.at, end: f.body.end, stmts: vec![], value: None, ty: ret }
        } else {
            self.block(&f.body, Some(if yields { &nothing } else { &ret }))
        };
        if !yields {
            body.value.iter().for_each(|e| self.only(e, &sig.ret));
        }
        match sig.lends.filter(|_| !yields) {
            None => self.own_block(&mut body),
            Some((true, _)) => body.value.iter().for_each(|v| self.lent_mut(v)),
            Some((false, _)) => {}
        }
        body.value.iter_mut().for_each(|v| v.leaves_by_arms());
        Func { public, module, name: f.head.name.text.clone(), at: f.head.name.at, sig, locals: self.close(), requires, ensures, audit_requires, audit_ensures, result, examples, changes, fallback, body }
    }

    /// The parameter and fields that one path of a `changes` clause names.
    fn changed(&mut self, sig: &Sig, p: &ast::Path) -> Option<(usize, Vec<usize>)> {
        let Some(i) = sig.params.iter().position(|(n, m, _)| *n == p.parts[0] && *m == Mode::Mut) else {
            self.say("E0604", p.at, format!("`{}` is not a `mut` parameter", p.parts[0]));
            return None;
        };
        let (mut ty, mut steps) = (sig.params[i].2.clone(), Vec::new());
        for part in &p.parts[1..] {
            let fields = self.w.fields(peel(&ty)).unwrap_or_default();
            let Some(k) = fields.iter().position(|f| f.0 == *part) else {
                self.say("E0117", p.at, format!("`{ty}` has no field `{part}`"));
                return None;
            };
            if let Ty::Named(name, _) = peel(&ty) {
                self.allowed(self.w.private_field(name, part, p.at)).ok()?;
            }
            steps.push(k);
            ty = fields[k].1.clone();
        }
        Some((i, steps))
    }

    /// A clause that cannot be false, or says nothing about the function, is no contract.
    fn vacuous(&mut self, e: &Ex, about: impl Fn(&ExKind) -> bool, what: &str) {
        let (mut found, mut same) = (false, false);
        e.walk(&mut |x| {
            found |= about(&x.kind) || matches!(x.kind, ExKind::Bad);
            if let ExKind::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, b) = &x.kind {
                // Positions print as nothing, so equal text means equal code.
                same |= format!("{a:?}") == format!("{b:?}");
            }
        });
        if same {
            self.say("E0601", e.at, "this compares a thing with itself, so it says nothing".into());
        } else if !found {
            self.say("E0601", e.at, format!("this clause does not mention {what}, so it says nothing about the function"));
        }
    }

    // ---- blocks and statements

    fn block(&mut self, b: &ast::Block, want: Option<&Ty>) -> hir::Block {
        self.block_for(b, |_| want.cloned())
    }

    /// `want` is asked when the statements are done, since a `return` among them may decide what a closure gives.
    fn block_for(&mut self, b: &ast::Block, want: impl Fn(&Self) -> Option<Ty>) -> hir::Block {
        self.scopes.push(Vec::new());
        let (mut stmts, mut value, mut ends) = (Vec::new(), None, false);
        // A statement that was refused may or may not end the block.
        let mut unsure = false;
        for (i, s) in b.stmts.iter().enumerate() {
            let last = i + 1 == b.stmts.len();
            if ends {
                self.say("E0123", s.at, "nothing reaches this statement".into());
                break;
            }
            if last && matches!(s.kind, StmtKind::Expr(_) | StmtKind::MutRef(_)) {
                let e = self.stmt_value(s, want(self).as_ref());
                ends = e.ty == Ty::Never;
                value = Some(Box::new(e));
                break;
            }
            let before = self.diags.len();
            let st = self.stmt(s);
            ends = match &st.kind {
                StKind::Do(e) => e.ty == Ty::Never,
                StKind::While(cond, _) => matches!(cond.kind, ExKind::Bool(true)) && !self.left_loop,
                _ => false,
            };
            if ends && self.diags[before..].iter().any(Diag::refuses) {
                (ends, unsure) = (false, true);
            }
            stmts.push(st);
        }
        self.scopes.pop();
        let ty = match &value {
            _ if ends || unsure => Ty::Never,
            Some(e) => e.ty.clone(),
            None => unit(),
        };
        let block = hir::Block { at: b.at, end: b.end, stmts, value, ty };
        if let (Some(want), None) = (want(self), &block.value) {
            self.fit(&block.ty, &want, b.end);
        }
        block
    }

    /// The final expression of a block or a match arm.
    fn stmt_value(&mut self, s: &Stmt, want: Option<&Ty>) -> Ex {
        let e = match &s.kind {
            StmtKind::Expr(e) => self.expr(e, want),
            StmtKind::MutRef(place) => {
                if !matches!(self.returns_lent(), Some((true, _))) {
                    return self.bad("E0114", s.at, "`mut` here lends a place, but the function does not return a `mut` reference".into());
                }
                let place = self.expr(place, want);
                self.writable(&place);
                Ex { at: s.at, ty: place.ty.clone(), kind: ExKind::MutRef(Box::new(place)) }
            }
            _ => match self.stmt(s).kind {
                StKind::Do(e) => e,
                _ => unreachable!("arms hold an expression or a statement that leaves"),
            },
        };
        match want {
            Some(want) if want.is("unit") && !e.ty.is("unit") && e.ty != Ty::Never => {
                self.unused(&e);
                Ex { ty: Ty::Never, kind: ExKind::Bad, ..e }
            }
            Some(want) if !self.fit(&e.ty, want, e.at) => Ex { ty: Ty::Never, ..e },
            _ => e,
        }
    }

    fn unused(&mut self, e: &Ex) {
        let from_c = matches!(&e.kind, ExKind::Call { callee: Callee::Fn(_, _, sig), .. } if sig.kind == FnKind::C);
        let tells = TELLS.iter().find(|t| e.ty.is(t.0)).map(|t| t.1).or(from_c.then_some(C_TELLS));
        let said = self.say("E0115", e.at, format!("nothing uses this `{}`", e.ty));
        match tells {
            Some(how) => said.hint(how),
            None => said.put(e.at, "_ = ", "discard it with `_ = …`"),
        };
    }

    fn stmt(&mut self, s: &Stmt) -> St {
        let leave = |kind| StKind::Do(Ex { at: s.at, ty: Ty::Never, kind });
        let kind = match &s.kind {
            StmtKind::Let { mutable, name, ty, value } => {
                self.lets.insert(name.at.start, Span { end: s.at.start + "let".len(), ..s.at });
                let mut value = match ty {
                    Some(t) => {
                        let ty = self.w.ty(t, &self.generics, &mut self.diags);
                        self.stored_as(value, &ty)
                    }
                    // Under its new name a given function still does what the old one stands for.
                    None => {
                        let e = self.expr(value, None);
                        let e = self.chosen(e);
                        self.only(&e, &e.ty);
                        e
                    }
                };
                let ty = ty.as_ref().map_or_else(|| value.ty.clone(), |t| self.w.ty(t, &self.generics, &mut Vec::new()));
                // What lies inside another value is named where it is. A whole variable might be meant to move, so that is written.
                let inside = !mutable && matches!(value.kind, ExKind::Field(..) | ExKind::Index(..)) && self.w.class(&value.ty) >= Class::Owned;
                let view = self.w.class(&ty) == Class::View;
                if value.lends(self.w).is_none() && !inside && !view {
                    self.own(&mut value, false);
                }
                self.present(&value);
                if value.ty.is("unit") || value.ty.is("range") || value.ty.is("slice.two") {
                    let how = if value.ty.is("unit") { "this gives nothing to name" } else { "this can only be opened by `with` or `for`" };
                    self.say("E0114", value.at, how.into());
                }
                let origin = match value.lends(self.w) {
                    _ if ty.changes_hands() => Origin::Owned { mutable: *mutable },
                    _ if matches!(&ty, Ty::Fn(f) if f.mode == Mode::Mut) => Origin::Ref { mutable: *mutable },
                    Some(m) => Origin::Ref { mutable: m && *mutable },
                    None if view || inside => Origin::Ref { mutable: false },
                    None => Origin::Owned { mutable: *mutable },
                };
                let i = self.declare(name, ty, origin);
                let mut held = self.held(&value);
                held.names.push(i);
                self.held.insert(i, held);
                StKind::Let(i, value)
            }
            StmtKind::Destructure { mutable, path, names, value } => {
                let mut value = self.expr(value, None);
                self.own(&mut value, false);
                let of = peel(&value.ty);
                let fields = self.w.fields(of).unwrap_or_default();
                if let Some(module) = self.w.sealed(of) {
                    self.say("E0117", path.at, format!("only `{module}` takes a `{}` apart", value.ty)).hint("close it");
                } else if value.ty != Ty::Never && (self.w.whole(&path.text, path.at).is_none_or(|p| !of.is(&p)) || fields.len() != names.len()) {
                    self.say("E0110", path.at, format!("a `{}` with {} fields does not open as `{}` with {}", value.ty, fields.len(), path.text, names.len()));
                } else if let Ty::Named(name, _) = of {
                    let private = fields.iter().find_map(|f| self.w.private_field(name, &f.0, path.at));
                    let _ = self.allowed(private);
                }
                let types = fields.into_iter().map(|f| f.1).chain(std::iter::repeat(Ty::Never));
                let origin = Origin::Owned { mutable: *mutable };
                StKind::Destructure(names.iter().zip(types).map(|(n, ty)| self.declare(n, ty, origin)).collect(), value)
            }
            StmtKind::Assign { op: None, place: Expr { kind: ExprKind::Name(n), .. }, value } if n == "_" => {
                let mut e = self.expr(value, None);
                if e.lends(self.w).is_none() {
                    self.own(&mut e, false);
                }
                self.present(&e);
                StKind::Discard(e)
            }
            StmtKind::Assign { op, place, value } => {
                let place = self.expr(place, None);
                let place = self.held_place(place);
                if matches!(place.kind, ExKind::Local(_)) && self.w.class(&place.ty) == Class::View {
                    self.say("E0209", s.at, "a reference keeps pointing at one thing, so it is never reassigned".into()).hint("bind the new one with its own `let`");
                } else {
                    self.writable(&place);
                }
                let shift = matches!(op, Some(BinOp::Shl | BinOp::Shr));
                let value = if shift { self.expr(value, None) } else { self.owned_as(value, &place.ty) };
                if let Some(op) = op {
                    self.operands(*op, &place.ty, place.at);
                }
                StKind::Assign(*op, place, value)
            }
            StmtKind::Defer { on_error, stmt } => {
                let f = self.frame();
                let (yields, loops, ret) = (f.yields.take(), std::mem::take(&mut f.loops), std::mem::replace(&mut f.ret, Returns::Deferred));
                if matches!(stmt.kind, StmtKind::Let { .. } | StmtKind::Defer { .. }) {
                    self.say("E0114", stmt.at, STAYS.into());
                }
                // What it may fail with is hidden while it is checked, so a `try` inside is refused.
                let fails = std::mem::take(&mut self.frame().fails);
                let nurseries = std::mem::take(&mut self.nurseries);
                let at = stmt.at;
                let stmt = Box::new(self.stmt(stmt));
                self.nurseries = nurseries;
                let f = self.frame();
                (f.yields, f.loops, f.ret) = (yields, loops, ret);
                let own = std::mem::replace(&mut f.fails, fails);
                for ty in own {
                    self.say("E0122", at, format!("this can fail with `{ty}`, and a deferred statement may not fail")).hint("handle it with `catch e { … }`");
                }
                StKind::Defer { on_error: *on_error, stmt }
            }
            StmtKind::Return(value) => {
                if let Some((call, e)) = value.as_ref().and_then(err_of).filter(|_| self.find("Err").is_none()) {
                    let edits = vec![Edit::up_to(s.at, e.at, "fail "), Edit::Replace(Span { start: e.at.end, ..call.at }, String::new())];
                    let bad = self.bad("E0101", call.at, "`return Err(e)` is written `fail e`".into());
                    self.diags.last_mut().unwrap().fix(Fixer::Mechanical, "write `fail`", edits);
                    return St { at: s.at, kind: StKind::Do(bad) };
                }
                let lends = self.returns_lent();
                let why = match self.frame().ret.clone() {
                    Returns::Value(ret) => Ok((Some(ret), None)),
                    Returns::Undecided(outline) => Ok((None, outline)),
                    Returns::Deferred => Err(STAYS),
                    Returns::Item(_) => return St { at: s.at, kind: StKind::Do(self.leaves_items("return", s.at)) },
                    Returns::Clause => Err("a clause or a constant ends in its value, and has nothing to return from"),
                };
                let (ret, outline) = match why {
                    Ok(known) => known,
                    Err(why) => return St { at: s.at, kind: StKind::Do(self.bad("E0114", s.at, why.into())) },
                };
                let maybe = self.frame().yields.clone().filter(|t| t.is("maybe"));
                let value = match value {
                    // The one way an `access fn` ends without a `yield`.
                    Some(Expr { kind: ExprKind::Name(n), at, .. }) if n == "none" && maybe.is_some() => {
                        Some(Box::new(Ex { at: *at, ty: maybe.unwrap(), kind: ExKind::NoRef }))
                    }
                    None => {
                        let ret = ret.unwrap_or_else(|| self.decided(unit()));
                        self.fit(&unit(), &ret, s.at);
                        None
                    }
                    Some(e) => {
                        let mut e = self.expr(e, ret.as_ref().or(outline.as_ref()));
                        let ret = ret.unwrap_or_else(|| self.decided(e.ty.clone()));
                        if !self.fit(&e.ty, &ret, e.at) {
                            e.ty = Ty::Never;
                        }
                        self.only(&e, &ret);
                        match lends {
                            None => self.own(&mut e, true),
                            Some((true, _)) => self.lent_mut(&e),
                            Some((false, _)) => {}
                        }
                        self.stays(&e);
                        e.leaves_by_arms();
                        Some(Box::new(e))
                    }
                };
                leave(ExKind::Return(value))
            }
            StmtKind::Break | StmtKind::Continue => {
                let breaks = matches!(s.kind, StmtKind::Break);
                let f = self.frame();
                match (f.loops.last_mut(), &f.ret) {
                    (Some(left), _) => *left |= breaks,
                    (None, Returns::Deferred) => drop(self.say("E0114", s.at, STAYS.into())),
                    (None, Returns::Item(_)) if breaks => return St { at: s.at, kind: StKind::Do(self.leaves_items("break", s.at)) },
                    (None, Returns::Item(Across::AwaitPar)) => {}
                    (None, Returns::Item(Across::Par | Across::Turn | Across::Await)) => return St { at: s.at, kind: leave(ExKind::Return(None)) },
                    (None, Returns::Value(_) | Returns::Undecided(_) | Returns::Clause) => drop(self.say("E0121", s.at, "there is no loop to leave here".into())),
                }
                leave(if breaks { ExKind::Break } else { ExKind::Continue })
            }
            StmtKind::Fail(e) => {
                let fails = self.frame().fails.clone();
                let want = match fails.as_slice() {
                    [] => None,
                    [one] => Some(one.clone()),
                    many => Some(Ty::Named("one_of".into(), many.to_vec())),
                };
                let mut e = self.expr(e, want.as_ref());
                self.own(&mut e, true);
                if self.ends_test() && e.ty != Ty::Never {
                    let error = self.hidden(e.ty.clone(), Origin::Owned { mutable: false }, s.at);
                    let mut ends = self.test_ends(error, s.at);
                    ends.stmts.insert(0, St { at: s.at, kind: StKind::Let(error, e) });
                    return St { at: s.at, kind: StKind::Do(Ex { at: s.at, ty: Ty::Never, kind: ExKind::Block(ends) }) };
                }
                match &e.ty {
                    // An error passed on from `catch e` may be any of several.
                    Ty::Named(n, all) if n == "one_of" => all.iter().for_each(|t| self.may_fail(t, s.at)),
                    ty => self.may_fail(ty, s.at),
                }
                leave(ExKind::Fail(Box::new(e)))
            }
            StmtKind::Assert(e) => StKind::Assert(self.expr_as(e, &Ty::named("bool"))),
            StmtKind::For { across: across @ (Across::Par | Across::AwaitPar), binds, seq, body } => self.par(*across, binds, seq, body, s.at),
            StmtKind::For { across: Across::Await, binds, seq, body } => {
                let seq = self.expr(seq, None);
                StKind::Do(self.each_of(seq, &binds[0], body, s.at))
            }
            StmtKind::For { across: Across::Turn, binds, seq, body } => {
                let (seq, items) = self.sequence(Across::Turn, binds, seq);
                if matches!(seq.kind, ExKind::Move(_)) && let [bind] = &binds[..] {
                    return St { at: s.at, kind: StKind::Do(self.taken_from(seq, bind, body, s.at)) };
                }
                self.scopes.push(Vec::new());
                let binds = items.into_iter().map(|(name, ty, origin)| self.declare(name, ty, origin)).collect();
                let body = self.loop_body(body);
                self.scopes.pop();
                StKind::For { binds, seq, body, turns: None }
            }
            StmtKind::While(cond, body) => {
                let loops = std::mem::take(&mut self.frame().loops);
                let before = self.diags.len();
                let cond = self.expr_as(cond, &Ty::named("bool"));
                self.frame().loops = loops;
                if let Some(d) = self.diags[before..].iter_mut().find(|d| d.code == "E0121") {
                    d.hint("a condition is no part of its loop, nor of the one around it: write `while true { … }`, and leave from inside");
                }
                StKind::While(cond, self.loop_body(body))
            }
            StmtKind::MutRef(_) => StKind::Do(self.bad("E0114", s.at, "`mut` lends a place only as the final value of a function".into())),
            StmtKind::Expr(e) => {
                let e = self.expr(e, None);
                if !e.ty.is("unit") && e.ty != Ty::Never {
                    self.unused(&e);
                }
                StKind::Do(e)
            }
            StmtKind::Yield(mutable, e) => self.yielded(*mutable, e, s.at),
        };
        St { at: s.at, kind }
    }

    /// How this function's own result is lent. What an `access fn` yields is not its result.
    fn returns_lent(&self) -> Option<(bool, bool)> {
        let f = self.frames.last().unwrap();
        f.lends.filter(|_| f.yields.is_none())
    }

    fn yielded(&mut self, mutable: bool, e: &Expr, at: Span) -> StKind {
        let (Some(ty), lends) = (self.frame().yields.clone(), self.frame().lends) else {
            return StKind::Do(self.bad("E0124", at, "`yield` belongs in the body of an `access fn` or an `iter fn`, outside its closures, nurseries, `defer`s and `par for`s".into()));
        };
        if !self.nurseries.is_empty() {
            self.say("E0124", at, "`yield` lends to a block of the caller, which would then run inside this nursery".into()).hint("`yield` before the nursery is opened or after it has ended");
        }
        if self.frame().locked {
            self.say("E0716", at, "`yield` lends to a block of the caller, which would then run with the mutex held".into()).hint("copy out what is wanted, and `yield` after the block");
        }
        let wants = matches!(lends, Some((true, false)));
        if mutable != wants {
            let how = if ty.is("maybe") { "some(…)`, with any `mut` inside" } else if wants { "yield mut …`" } else { "yield …`, without `mut`" };
            self.say("E0210", at, format!("this function lends its result as `{how}"));
        }
        if lends.is_none() && self.w.class(&ty) != Class::View {
            return StKind::Yield(self.owned_as(e, &ty));
        }
        let place = self.expr_as(e, &ty);
        self.only(&place, &ty);
        if ty.is("maybe") && !matches!(place.kind, ExKind::SomeRef(_) | ExKind::Bad) && place.ty != Ty::Never {
            self.say("E0114", place.at, "this may be absent, so open it with `with` first; then `yield some(…)` or `return none`".into());
        }
        if !wants {
            return StKind::Yield(place);
        }
        self.writable(&place);
        StKind::Yield(Ex { at: place.at, ty: place.ty.clone(), kind: ExKind::MutRef(Box::new(place)) })
    }

    /// The value that a `with` or a `for` opens. Only there may a call to an `access fn` or an `iter fn` stand.
    fn opening(&mut self, e: &Expr, kind: FnKind) -> Ex {
        let call = match &e.kind {
            ExprKind::Unary(UnOp::Try, call) | ExprKind::Catch(call, ..) | ExprKind::Else(call, _) => call,
            _ => e,
        };
        let (_, call) = awaited(call);
        let outer = self.opened.replace((call.at, kind));
        let value = self.expr(e, None);
        self.opened = outer;
        if let (Some(_), ExKind::CatchBlock(_, _, b)) = (value.opens(), &value.kind) {
            if b.ty != Ty::Never {
                self.say("E0308", b.at, "nothing was opened, so this block must leave".into());
            }
        }
        value
    }

    /// `for await x in rx`, which is a `match` that holds `rx` for the loop, with a `while true` that matches on what
    /// `recv` gives. So all that is true of those is true of it.
    fn each_of(&mut self, rx: Ex, bind: &Bind, body: &ast::Block, at: Span) -> Ex {
        let ty = peel(&rx.ty).clone();
        let item = match &ty {
            Ty::Named(n, of) if n == "channel.receiver" => of[0].clone(),
            _ => {
                if ty != Ty::Never {
                    let d = self.say("E0114", rx.at, format!("`for await` takes what a channel receives, and this is a `{ty}`"));
                    d.hint("write `for x in …` for a list, a range or an `iter fn`");
                }
                Ty::Never
            }
        };
        self.need("suspend", at, "`for await`");
        let fresh = rx.fresh(self.w);
        if fresh && self.w.class_in(&ty, &self.generics) == Class::Linear {
            self.say("E0402", rx.at, "this receiver must be used up on every path, and nothing could name it after the loop".into()).hint("give it a name first, and `defer await drain(move …, …)`");
        }
        let (mode, origin) = if fresh { (Mode::Move, Origin::Owned { mutable: false }) } else { (Mode::Read, Origin::Ref { mutable: false }) };
        let from = self.hidden(ty.clone(), origin, rx.at);
        self.scopes.push(Vec::new());
        // As in any pattern, a name for what is in a `box` means the thing itself.
        let x = self.declare(&bind.name, peel(&item).clone(), Origin::Owned { mutable: false });
        let body = self.loop_body(body);
        self.scopes.pop();
        let (start, end) = (rx.at, body.end);
        let ex = |ty: Ty, kind| Ex { at: start, ty, kind };
        let block = |kind| hir::Block { at, stmts: vec![St { at, kind }], end, value: None, ty: unit() };
        let whole = |b: hir::Block| Ex { at, ty: unit(), kind: ExKind::Block(b) };
        let option = Ty::of("option", item.clone());
        let recv = ExKind::Call {
            callee: Callee::Fn("channel".into(), "recv".into(), self.w.fns[&("channel".into(), "recv".into())].clone()),
            types: vec![item],
            args: vec![(Mode::Read, ex(ty, ExKind::Local(from)))],
            fails: vec![],
            wait: Wait::Inside,
            heap: false,
        };
        let some = |parts, i| vec![Pat::Variant("option".into(), i, parts)];
        let arms = vec![
            hir::Arm { patterns: some(vec![Pat::Bind(x)], 1), body: whole(body) },
            hir::Arm { patterns: some(vec![], 0), body: Ex { at, ty: Ty::Never, kind: ExKind::Break } },
        ];
        let next = Ex { at, ty: unit(), kind: ExKind::Match { mode: Mode::Move, value: Box::new(ex(option, recv)), arms } };
        let turns = block(StKind::While(ex(Ty::named("bool"), ExKind::Bool(true)), block(StKind::Do(next))));
        let held = hir::Arm { patterns: vec![Pat::Bind(from)], body: whole(turns) };
        Ex { at, ty: unit(), kind: ExKind::Match { mode, value: Box::new(rx), arms: vec![held] } }
    }

    /// `for x in move v`: a `match` that takes `v` over, with a loop that takes out its items. What the loop leaves in there
    /// ends with it, like any other variable. They come off the end, so `turn` puts the last in front before. That one is not in
    /// `std.wave`, so no program can call it. To a caller it looks like `clear`.
    fn taken_from(&mut self, list: Ex, bind: &Bind, body: &ast::Block, at: Span) -> Ex {
        let ty = peel(&list.ty).clone();
        let Ty::Named(_, of) = &ty else { return Ex { at, ty: Ty::Never, kind: ExKind::Bad } };
        let item = of.first().cloned().unwrap_or(Ty::Never);
        if self.w.class_in(&item, &self.generics) == Class::Linear {
            self.say("E0402", list.at, format!("each `{item}` must be used up, and this loop may end before the last")).hint("write `drain(move v, fn(x: move t) { … })`, which always takes them all");
        }
        let from = self.hidden(ty.clone(), Origin::Owned { mutable: true }, list.at);
        // Only a variable is moved, and what nobody has is there to be taken.
        let list = match list.kind {
            ExKind::Move(e) if !matches!(e.kind, ExKind::Local(_)) => *e,
            kind => Ex { kind, ..list },
        };
        self.scopes.push(Vec::new());
        let x = self.declare(&bind.name, item.clone(), Origin::Owned { mutable: bind.mutable });
        let body = self.loop_body(body);
        self.scopes.pop();
        let (start, end) = (list.at, body.end);
        let ex = |ty: Ty, kind| Ex { at: start, ty, kind };
        let block = |all: Vec<StKind>| hir::Block { at, stmts: all.into_iter().map(|kind| St { at, kind }).collect(), end, value: None, ty: unit() };
        let whole = |b: hir::Block| Ex { at, ty: unit(), kind: ExKind::Block(b) };
        let call = |module: &str, name: &str, like: &str, mode, ret| {
            let callee = Callee::Fn(module.into(), name.into(), self.w.fns[&(module.into(), like.into())].clone());
            ex(ret, ExKind::Call { callee, types: vec![item.clone()], args: vec![(mode, ex(ty.clone(), ExKind::Local(from)))], fails: vec![], wait: Wait::No, heap: false })
        };
        let int = Ty::named("i64");
        let more = ex(Ty::named("bool"), ExKind::Binary(BinOp::Ne, Box::new(call("slice", "len", "len", Mode::Read, int.clone())), Box::new(ex(int, ExKind::Int(0)))));
        let turn = block(vec![StKind::Let(x, call("vec", "pop", "pop", Mode::Mut, item.clone())), StKind::Do(whole(body))]);
        let all = block(vec![StKind::Do(call("vec", "turn", "clear", Mode::Mut, unit())), StKind::While(more, turn)]);
        let held = hir::Arm { patterns: vec![Pat::Bind(from)], body: whole(all) };
        Ex { at, ty: unit(), kind: ExKind::Match { mode: Mode::Move, value: Box::new(list), arms: vec![held] } }
    }

    /// What a loop goes over, and the name, type and origin of each part of an item.
    fn sequence<'n>(&mut self, across: Across, binds: &'n [Bind], seq: &Expr) -> (Ex, Vec<(&'n Name, Ty, Origin)>) {
        let seq = self.opening(seq, FnKind::Iter);
        let types = match peel(&seq.ty) {
            Ty::Named(n, args) => match n.as_str() {
                "range" | "vec" | "slice" | "array" | "buf" | "items" => vec![args[0].clone()],
                "map" => args.clone(),
                "channel.receiver" if across == Across::Turn => {
                    self.unmarked(binds[0].name.at, "a loop over a receiver waits for each item".into());
                    vec![args[0].clone()]
                }
                _ => vec![],
            },
            _ => vec![],
        };
        // What a list lends has a place. The items of a range are numbers already, an `iter fn` counts nothing, and what a
        // list gives away leaves it.
        let counted = seq.opens().is_none() && !matches!(seq.kind, ExKind::Move(_)) && matches!(peel(&seq.ty), Ty::Named(n, _) if ["vec", "slice", "array", "buf", "items"].contains(&n.as_str()));
        let (place, own) = if counted && binds.len() == 2 { binds.split_at(1) } else { binds.split_at(0) };
        if types.len() != own.len() && seq.ty != Ty::Never {
            let what = match types.len() {
                0 => format!("a `{}` cannot be looped over", seq.ty),
                _ if counted => format!("looping over a `{}` binds the item, or its place and the item", seq.ty),
                n => format!("looping over a `{}` binds {n} name{}", seq.ty, if n == 1 { "" } else { "s" }),
            };
            self.say("E0114", seq.at, what);
        }
        if let [Bind { mutable: true, name, .. }] = place {
            self.say("E0205", name.at, "the place of an item is only read, so it takes no `mut`".into());
        }
        if matches!(seq.kind, ExKind::Move(_)) {
            let n = if let Ty::Named(n, _) = peel(&seq.ty) { n.as_str() } else { "" };
            let empties = self.w.fns.contains_key(&(n.into(), "drain".into()));
            let (what, way) = match across {
                Across::Turn if n == "vec" => ("", ""),
                Across::Turn if empties => ("a loop gives away the items of a `vec` only", "leave `move` out, or take them out one by one with `drain(move c, fn(x: move t) { … })`"),
                Across::Turn => ("a loop gives away the items of a `vec` only", "leave `move` out, and `copy` what has to stay"),
                Across::Par | Across::Await | Across::AwaitPar => ("a `par for` lends each item and gives none away", "leave `move` out, and `copy` what has to stay"),
            };
            if !what.is_empty() {
                self.say("E0213", seq.at, what.into()).hint(way);
            }
        } else if binds.iter().any(|b| b.mutable) {
            self.writable(&seq);
        }
        let origin = |b: &Bind| if seq.ty.is("range") { Origin::Owned { mutable: false } } else { Origin::Ref { mutable: b.mutable } };
        let types = types.into_iter().chain(std::iter::repeat(Ty::Never));
        let places = place.iter().map(|b| (&b.name, Ty::named("i64"), Origin::Owned { mutable: b.mutable }));
        let items = places.chain(own.iter().zip(types).map(|(b, ty)| (&b.name, ty, origin(b)))).collect();
        (seq, items)
    }

    fn leaves_items(&mut self, word: &str, at: Span) -> Ex {
        let bad = self.bad("E0713", at, format!("`{word}` would leave the other items of this `par for`, which may be running"));
        self.diags.last_mut().unwrap().hint("`continue` ends this item; `fail` ends the loop once the items under way are done");
        bad
    }

    fn loop_body(&mut self, body: &ast::Block) -> hir::Block {
        self.frame().loops.push(false);
        let body = self.block(body, Some(&unit()));
        self.left_loop = self.frame().loops.pop().unwrap();
        body
    }

    // ---- fitting types together

    /// Whether a `got` can stand where a `want` is read, with the implicit steps the spec allows.
    fn fits(&self, got: &Ty, want: &Ty) -> bool {
        let list = |t: &Ty| matches!(t, Ty::Named(n, _) if n == "vec" || n == "array" || n == "slice");
        match (got, want) {
            (Ty::Never, _) | (_, Ty::Never) => true,
            _ if agree(got, want) => true,
            (Ty::Fn(g), Ty::Fn(w)) => g.params == w.params && (g.ret == w.ret || g.ret == Ty::Never) && (g.pointer || !w.pointer) && (g.mode == w.mode || g.mode == Mode::Read || w.mode == Mode::Move),
            (Ty::Named(..), Ty::Named(w, args)) if w == "slice" && list(got) => matches!(got, Ty::Named(_, a) if agree(&a[0], &args[0])),
            (Ty::Named(g, _), Ty::Named(w, _)) if g == "string" && (w == "str" || w == "cstr") => true,
            (_, Ty::Named(w, args)) if w == "map.view" => *got == args[0],
            (_, Ty::Named(w, args)) if w == "one_of" => args.contains(got),
            (Ty::Named(g, args), _) if g == "box" => self.fits(&args[0], want),
            _ => false,
        }
    }

    fn fit(&mut self, got: &Ty, want: &Ty, at: Span) -> bool {
        let ok = self.fits(got, want);
        // `vec[never]` comes from the name of a type that was refused already.
        let known = !(got.holds_never() || want.holds_never()) || !self.diags.iter().any(Diag::refuses);
        let opened = self.diags.iter().any(|d| d.code == "E0114" && d.at == at);
        if !ok && known && !opened {
            // A list is an `array` where nothing says otherwise, so where the variable begins is the place to say it.
            let own_text = self.w.source.text.get(at.start..at.end);
            let made = self.locals.iter().rfind(|l| own_text == Some(&l.name) && self.lets.contains_key(&l.at.start)).map(|l| (l.name.clone(), l.at));
            let fix = match (got, want) {
                (Ty::Named(g, of), Ty::Named(w, a)) if g == "array" && w == "vec" && of[0] == a[0] && made.is_some() => {
                    made.map(|(name, at)| (format!("a list is an `array` where nothing says otherwise; say it where it is made: `{name}: {want} = …`"), vec![Edit::after(at, &format!(": {want}"))]))
                }
                (Ty::Named(g, _), Ty::Named(w, a)) if ["string", "str", "blob"].contains(&g.as_str()) && w == "slice" && a[0].is("u8") => Some(("`bytes(…)` lends what is in it".into(), Edit::around(at, "bytes(", ")"))),
                (Ty::Named(g, _), Ty::Named(w, _)) if (g == "str" && (w == "string" || w == "cstr")) || (g == "slice" && w == "vec") => Some(("write `copy` in front to own the data".to_string(), vec![Edit::before(at, "copy ")])),
                (Ty::Named(g, _), Ty::Named(w, a)) if g == "items" && w == "vec" && a[0].is("string") => Some((PIECES.to_string(), Edit::around(at, "collect(", ")"))),
                _ if got.is("unit") => Some((format!("this gives no value: end it with a `{want}`, or leave with `return` or `fail`"), vec![])),
                _ if is_number(got) && is_number(want) => Some((format!("convert it with `{want}(…)`"), Edit::around(at, &format!("{want}("), ")"))),
                (Ty::Named(g, _), Ty::Named(w, _)) if g == "maybe" && w == "option" => Some(("open it, and give away a copy: `with x = … { some(copy x) } else { none }`".into(), vec![])),
                (_, Ty::Named(w, a)) if w == "option" && a[0] == *got => Some(("wrap it in `some(…)`".into(), Edit::around(at, "some(", ")"))),
                (_, Ty::Named(w, a)) if w == "box" && a[0] == *got => Some(("write `box` in front".into(), Edit::around(at, "box (", ")"))),
                _ => None,
            };
            let d = self.say("E0110", at, format!("expected `{want}`, found `{got}`"));
            fix.map(|(note, edits)| d.fix(Fixer::Semantic, note, edits));
        }
        ok
    }

    fn expr_as(&mut self, e: &Expr, want: &Ty) -> Ex {
        let e = self.expr(e, Some(want));
        if self.fit(&e.ty, want, e.at) { e } else { Ex { ty: Ty::Never, ..e } }
    }

    /// Like `expr_as`, for a value that is stored: no implicit view.
    fn stored_as(&mut self, e: &Expr, want: &Ty) -> Ex {
        let e = self.expr_as(e, want);
        if e.ty != Ty::Never && !want.holds_never() && e.ty != *want && !pointers(&e.ty, want) && self.w.class(want) != Class::View && !want.is("one_of") {
            self.say("E0110", e.at, format!("expected `{want}`, found `{}`", e.ty));
        } else {
            self.only(&e, want);
        }
        e
    }

    /// The same for a new owner: a named value must be moved or copied.
    fn owned_as(&mut self, e: &Expr, want: &Ty) -> Ex {
        let mut e = self.stored_as(e, want);
        self.own(&mut e, false);
        e
    }

    /// Checks that a value may be taken from where it is. `tail` means it leaves its block, which moves a local.
    fn own(&mut self, e: &mut Ex, tail: bool) {
        match &mut e.kind {
            ExKind::Block(b) | ExKind::Nursery { body: b, .. } => return self.own_block(b),
            ExKind::Try(inner) if matches!(inner.kind, ExKind::Nursery { .. }) => return self.own(inner, tail),
            ExKind::If(_, then, other) => {
                self.own_block(then);
                return other.iter_mut().for_each(|o| self.own(o, true));
            }
            ExKind::Match { arms, .. } => return arms.iter_mut().for_each(|a| self.own(&mut a.body, true)),
            ExKind::With { body, other, .. } => {
                self.own_block(body);
                return other.iter_mut().for_each(|o| self.own_block(o));
            }
            ExKind::CatchBlock(_, _, body) => self.own_block(body),
            _ => {}
        }
        if !matches!(self.w.class(&e.ty), Class::Owned | Class::Linear) && !e.ty.changes_hands() {
            return;
        }
        let once = !self.w.copyable(&e.ty, &self.generics);
        let ExKind::Local(i) = e.kind else {
            if matches!(e.kind, ExKind::Field(..) | ExKind::Index(..)) {
                let d = self.say("E0212", e.at, format!("a `{}` cannot be taken out of where it is stored", e.ty));
                let note = "`copy` it, lend it with `with x = … { }`, or swap it out with `replace`";
                if once { d.hint(note) } else { d.put(e.at, "copy ", note) };
            } else if e.lends(self.w).is_some() {
                let d = self.say("E0212", e.at, format!("this call only lends its `{}`, so it cannot be given away", e.ty));
                if once { d } else { d.put(e.at, "copy ", "`copy` it") };
            }
            return;
        };
        match self.locals[i].origin {
            Origin::Owned { .. } if tail => {
                let at = e.at;
                let whole = std::mem::replace(e, Ex { at, ty: Ty::Never, kind: ExKind::Bad });
                *e = Ex { at, ty: whole.ty.clone(), kind: ExKind::Move(Box::new(whole)) };
            }
            Origin::Owned { .. } => {
                let name = self.locals[i].name.clone();
                let d = self.say("E0212", e.at, format!("`{name}` is a `{}`, which is not copied silently", e.ty)).put(e.at, "move ", format!("`move {name}`"));
                if once { d } else { d.put(e.at, "copy ", format!("`copy {name}`")) };
            }
            Origin::Ref { .. } => {
                let name = self.locals[i].name.clone();
                // No program has the name of what an `else` takes out, which stands for the value in front of it.
                let (what, copy) = if name == "else" { ("what this option holds".to_string(), "`copy` it".to_string()) } else { (format!("`{name}`"), format!("`copy {name}`")) };
                let d = self.say("E0212", e.at, format!("{what} is only lent here, so it cannot be given away"));
                if !once {
                    d.put(e.at, "copy ", copy);
                }
                self.owning(i);
            }
        }
    }

    /// Adds to the last message what would let the local `i` own its value.
    fn owning(&mut self, i: usize) {
        let front = self.matched.get(&self.locals[i].at.start).copied();
        let d = self.diags.last_mut().unwrap();
        match front {
            Some(at) => drop(d.put(at, "move ", if self.locals[i].name == "else" { "write `move` in front, and `else` takes what it holds" } else { "take what is matched apart with `match move …`" })),
            None if i < self.params => drop(d.hint("take the parameter by `move`")),
            None => {}
        }
    }

    /// Checks that every value a function may end with is written as a `mut` place.
    fn lent_mut(&mut self, e: &Ex) {
        for e in e.tails() {
            let passed_on = e.ty.is("maybe") && e.lends(self.w) == Some(true);
            if e.ty != Ty::Never && !passed_on && !matches!(e.kind, ExKind::MutRef(_) | ExKind::SomeRef(_) | ExKind::NoRef) {
                self.say("E0210", e.at, "this function lends its result to be changed, so say so".into()).put(e.at, "mut ", "write `mut` in front");
            }
        }
    }

    fn own_block(&mut self, b: &mut hir::Block) {
        if let Some(v) = &mut b.value {
            self.own(v, true);
        }
    }

    /// Whether the place may be changed: it starts at a `var`, a `mut` reference or a call that lends one.
    fn writable(&mut self, e: &Ex) {
        if self.w.keeps_texts(peel(&e.ty)) {
            // A list written in place holds references wherever it is; what else does is a table of a constant.
            let mut base = e;
            while let ExKind::Index(of, _) | ExKind::Field(of, ..) = &base.kind {
                base = of;
            }
            let what = if peel(&e.ty).is("array") && !matches!(base.kind, ExKind::Const(..)) { "references" } else { "texts of a constant" };
            self.say("E0201", e.at, format!("a `{}` holds {what}, and nothing changes what holds a reference", e.ty)).hint("keep a `copy` of each text in a list of your own");
            return;
        }
        match &e.kind {
            ExKind::Index(base, _) if peel(&base.ty).is("string") || peel(&base.ty).is("str") => {
                self.say("E0205", e.at, "text is not changed byte by byte, since it could stop being UTF-8".into());
            }
            // The free place still shows an element that lies elsewhere by now, and a change would free it a second time.
            ExKind::Index(base, _) if peel(&base.ty).is("slice.gap") => {
                self.say("E0205", e.at, "while an element is lifted out, `pull` alone changes the list".into()).hint("change it before `lift`, or after the block");
            }
            ExKind::Field(base, _) | ExKind::Index(base, _) => self.writable(base),
            ExKind::Local(i) => {
                let l = &self.locals[*i];
                if let Origin::Owned { mutable: false } | Origin::Ref { mutable: false } = l.origin {
                    let (name, first) = (l.name.clone(), l.at);
                    let (origin, start) = (l.origin, self.lets.get(&first.start).copied());
                    let changing = matches!(&l.ty, Ty::Fn(f) if f.mode == Mode::Mut);
                    let d = self.say("E0205", e.at, format!("`{name}` cannot be changed"));
                    d.because.push((first, "it is declared here".into()));
                    match (origin, start) {
                        (_, Some(start)) if changing || matches!(origin, Origin::Owned { .. }) => d.fix(Fixer::Semantic, format!("declare it with `var {name}`"), vec![Edit::Replace(start, "var".into())]),
                        (Origin::Owned { .. }, _) => d.hint(format!("declare it with `var {name}`")),
                        (Origin::Ref { .. }, _) => d.hint(format!("take it as `mut`: `{name}: mut …`, or `mut {name}` in a `with`, `for` or `match mut`")),
                    };
                }
            }
            ExKind::Call { .. } | ExKind::Try(_) | ExKind::CatchBlock(..) if e.lends(self.w) == Some(true) || e.ty.is("slice.two") => {}
            ExKind::Bad => {}
            _ => drop(self.say("E0205", e.at, "this is not a place that can be changed".into())),
        }
    }

    // ---- expressions

    /// Names keep types, so they could double with each statement. That ends here, before anyone has to look at them.
    fn expr(&mut self, e: &Expr, want: Option<&Ty>) -> Ex {
        let x = self.expression(e, want);
        if count(&x.ty) > MOST_TYPES { self.bad("E0104", e.at, crate::size::why(self.w, &x.ty)) } else { x }
    }

    fn expression(&mut self, e: &Expr, want: Option<&Ty>) -> Ex {
        let at = e.at;
        let ex = |ty: Ty, kind: ExKind| Ex { at, ty, kind };
        match &e.kind {
            ExprKind::Int(n) => self.int(*n, want.filter(|w| int_range(w).is_some()).cloned().unwrap_or_else(|| Ty::named("i64")), at),
            ExprKind::Char(c) => {
                self.int((*c).into(), want.filter(|w| int_range(w).is_some()).cloned().unwrap_or_else(|| plain(e).unwrap()), at)
            }
            ExprKind::Float(x) => self.float(*x, want.filter(|w| is_float(w)).cloned().unwrap_or_else(|| Ty::named("f64")), at),
            ExprKind::Bool(b) => ex(Ty::named("bool"), ExKind::Bool(*b)),
            ExprKind::Str(parts) => self.string(parts, at),
            ExprKind::Hole => {
                let takes = want.map_or("a value whose type is not fixed yet".into(), |w| format!("a `{w}`"));
                let fits = |ty: &Ty| want.is_none_or(|w| self.fits(ty, w));
                let names: Vec<String> = self.scopes.iter().flatten().map(|(n, i)| (n, &self.locals[*i].ty)).filter(|(_, ty)| fits(ty)).map(|(n, ty)| format!("`{n}: {ty}`")).collect();
                let names = if names.is_empty() { "nothing in scope fits".into() } else { format!("in scope: {}", names.join(", ")) };
                let mut types = Vec::new();
                want.iter().for_each(|w| w.names(&mut types));
                let because = types.iter().filter_map(|n| Some((*self.types.get(n)?, format!("`{n}` is defined here")))).collect();
                let bad = self.bad("E0190", at, format!("this hole takes {takes}; {names}"));
                self.diags.last_mut().unwrap().because = because;
                bad
            }
            ExprKind::Name(n) => self.name(n, want, at),
            ExprKind::Field(base, name) => {
                if let Some(of) = self.type_named(base) {
                    match self.enum_named(&of, &name.text, at, false) {
                        Err(bad) => return bad,
                        Ok(false) => {}
                        Ok(true) => return self.plain_variant(Some(&of), &name.text, want, at).expect("the enum has it"),
                    }
                }
                // Next to its module a type looks like something that the module has.
                if let Some((of, ShapeTy::Enum(vs))) = self.type_named(e).and_then(|of| Some((of.clone(), &self.w.types.get(&of)?.shape))) {
                    let text = format!("`{of}` is an enum, and not one of its values; it has {}", vs.iter().map(|v| format!("`{}`", v.0)).collect::<Vec<_>>().join(", "));
                    return self.bad("E0101", at, text);
                }
                if let ExprKind::Name(m) = &base.kind && let Some(module) = self.module(m, base.at).filter(|m| self.w.source.has(m) || !self.w.fns.contains_key(&(m.clone(), name.text.clone()))) {
                    return self.member(&module, name, at);
                }
                let base = self.expr(base, None);
                let Some(fields) = self.w.fields(peel(&base.ty)).filter(|f| !f.is_empty() || self.w.sealed(peel(&base.ty)).is_none()) else {
                    if base.ty == Ty::Never {
                        return ex(Ty::Never, ExKind::Bad);
                    }
                    return self.bad("E0117", name.at, format!("a `{}` has no fields to read", base.ty));
                };
                match fields.iter().position(|(n, _)| *n == name.text) {
                    Some(i) => {
                        let private = if let Ty::Named(of, _) = peel(&base.ty) { self.w.private_field(of, &name.text, name.at) } else { None };
                        match self.allowed(private) {
                            Ok(()) => ex(fields[i].1.clone(), ExKind::Field(Box::new(base), i)),
                            Err(bad) => bad,
                        }
                    }
                    None => {
                        let has: Vec<&str> = fields.iter().map(|f| f.0.as_str()).collect();
                        self.bad("E0117", name.at, format!("`{}` has no field `{}`; it has {}", base.ty, name.text, has.join(", ")))
                    }
                }
            }
            ExprKind::Index(base, items) => self.index(base, items, at),
            ExprKind::Call(callee, args) => self.call(callee, args, want, at, Marks { handled: false, wait: Wait::No, front: at }),
            ExprKind::Unary(op, inner) => self.unary(*op, e, inner, want, at),
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b, want, at),
            ExprKind::Between(a, first, x, second, b) => self.between((a, *first), x, (*second, b), at),
            ExprKind::Catch(inner, name, body) => {
                let (mut wait, mut call) = awaited(inner);
                if let ExprKind::Unary(UnOp::Try, rest) = &call.kind {
                    self.say("E0120", inner.at, "`try` hands the failure on, so nothing is left for `catch`".into()).fix(Fixer::Mechanical, "leave `try` out", vec![Edit::up_to(call.at, rest.at, "")]);
                    (wait, call) = awaited(rest);
                }
                self.caught_in_test(at, inner, name, body);
                let Some(mut value) = self.marked(call, want, Marks { handled: true, wait, front: at }) else {
                    return self.bad("E0120", inner.at, "`catch` handles the failure of one call".into());
                };
                if !matches!(self.w.class(&value.ty), Class::View) && value.lends(self.w).is_none() {
                    self.own(&mut value, false);
                }
                let error = self.error_of(&value, Some((Fixer::Semantic, Edit::Replace(Span { start: inner.at.end, ..at }, String::new()))));
                self.scopes.push(Vec::new());
                let local = self.declare(name, error, Origin::Owned { mutable: false });
                // A nursery that ends only by failing gives nothing, and what comes after `catch` still runs.
                let ty = if value.ty == Ty::Never { want.cloned().unwrap_or_else(unit) } else { value.ty.clone() };
                if ty.is("unit") && body.stmts.is_empty() && name.text != "_" {
                    self.say("E0115", name.at, format!("nothing uses `{}`, so this failure is lost", name.text))
                        .hint("handle it here, or hand it on with `try`. Only `catch _ { }` ignores it, and says so");
                }
                let body = self.block(body, Some(&beside(&ty)));
                self.scopes.pop();
                let ty = if value.ty == Ty::Never { body.ty.clone() } else { ty };
                self.chosen(ex(ty, ExKind::CatchBlock(Box::new(value), local, body)))
            }
            ExprKind::Else(inner, body) => self.otherwise(inner, body, want, at),
            ExprKind::Block(b) => {
                let b = self.block(b, want);
                ex(b.ty.clone(), ExKind::Block(b))
            }
            ExprKind::If(cond, then, other) => {
                let cond = Box::new(self.expr_as(cond, &Ty::named("bool")));
                let nothing = unit();
                let then = self.block(then, if other.is_none() { Some(&nothing) } else { want });
                let Some(other) = other else { return ex(nothing, ExKind::If(cond, then, None)) };
                let hint = for_next(want, &then.ty);
                let other = self.expr(other, hint.as_ref());
                if let (None, Some(hint)) = (want.filter(|w| !w.holds_never()), &hint) {
                    self.fit(&other.ty, hint, other.at);
                }
                let ty = if then.ty == Ty::Never { other.ty.clone() } else { then.ty.clone() };
                self.chosen(ex(ty, ExKind::If(cond, then, Some(Box::new(other)))))
            }
            ExprKind::With { binds, value, body, other } => self.with(binds, value, body, other.as_ref(), want, at),
            ExprKind::Match { mode, value, arms } => self.matching(*mode, value, arms, want, at),
            ExprKind::Closure { captures, params, body } => self.closure(captures, params, body, want, at),
            ExprKind::Array(items) => {
                let mut inner = match want {
                    Some(Ty::Named(n, args)) if n == "array" || n == "slice" || n == "vec" => Some(args[0].clone()).filter(|t| *t != Ty::Never),
                    _ => None,
                };
                let grows = want.is_some_and(|w| w.is("vec"));
                if grows {
                    self.need("alloc", at, "a list that becomes a `vec`");
                }
                let mut out = Vec::new();
                for item in items {
                    let mut e = match &inner {
                        Some(t) => self.owned_as(item, t),
                        None => self.expr(item, None),
                    };
                    self.only(&e, &e.ty.clone());
                    if inner.is_none() {
                        self.own(&mut e, false);
                    }
                    inner = inner.filter(|t| !t.holds_never()).or(Some(e.ty.clone()));
                    out.push(e);
                }
                match inner {
                    Some(t) if grows => ex(Ty::of("vec", t), ExKind::Array(out)),
                    Some(t) => ex(Ty::Named("array".into(), vec![t, Ty::Int(out.len() as i128)]), ExKind::Array(out)),
                    None => self.bad("E0116", at, "an empty list needs a type: `let v: vec[t] = []`".into()),
                }
            }
            ExprKind::Quant { all, name, range, body } => {
                let bool = Ty::named("bool");
                if !self.in_audit {
                    let word = if *all { "all" } else { "any" };
                    self.say("E0607", at, format!("`{word}` walks a range, so it stands in an `audit` clause only"));
                }
                let range = self.expr(range, None);
                let ty = match &range.ty {
                    Ty::Named(n, of) if n == "range" => of[0].clone(),
                    Ty::Never => Ty::Never,
                    ty => self.bad("E0110", range.at, format!("this goes over a range such as `0..len(v)`, not a `{ty}`")).ty,
                };
                self.scopes.push(Vec::new());
                let bind = self.declare(name, ty, Origin::Owned { mutable: false });
                let value = self.expr_as(body, &bool);
                self.scopes.pop();
                let body = hir::Block { at: value.at, end: value.at, stmts: vec![], ty: bool.clone(), value: Some(Box::new(value)) };
                ex(bool, ExKind::Quant { all: *all, bind, range: Box::new(range), body })
            }
            ExprKind::Nursery { .. } => self.marked(e, want, Marks { handled: false, wait: Wait::No, front: at }).unwrap(),
        }
    }

    fn int(&mut self, n: i128, ty: Ty, at: Span) -> Ex {
        let (lo, hi) = int_range(&ty).unwrap();
        if n < lo || n > hi {
            return self.bad("E0106", at, format!("{n} does not fit in `{ty}`, which holds {lo} to {hi}"));
        }
        Ex { at, ty, kind: ExKind::Int(n) }
    }

    /// A fraction becomes the nearest that its type has, but neither infinity nor zero.
    fn float(&mut self, x: f64, ty: Ty, at: Span) -> Ex {
        let (near, least, most) = if ty.is("f32") { (f64::from(x as f32), "1e-45", "3.4028235e38") } else { (x, "5e-324", "1.7976931348623157e308") };
        let written = &self.w.source.text[at.start..at.end];
        let digits = written.split(['e', 'E']).next().unwrap();
        if near.is_infinite() || near == 0.0 && digits.contains(|c: char| ('1'..='9').contains(&c)) {
            return self.bad("E0106", at, format!("this number does not fit in `{ty}`, whose numbers above zero go from {least} to {most}"));
        }
        Ex { at, ty, kind: ExKind::Float(x) }
    }

    fn string(&mut self, parts: &[Part], at: Span) -> Ex {
        let ty = Ty::named("string");
        let mut out = Vec::new();
        for p in parts {
            match p {
                Part::Text(t) => out.push(Ex { at, ty: ty.clone(), kind: ExKind::Str(t.clone()) }),
                Part::Expr(e) => {
                    let e = self.expr(e, None);
                    if !self.w.meets(&e.ty, "show", &self.generics) {
                        self.say("E0113", e.at, format!("a `{}` cannot be shown", e.ty)).hint("add `derives show` to its type, or say with `impl show for` it how it looks");
                    }
                    self.need("alloc", at, "building this string");
                    out.push(e);
                }
            }
        }
        match out.len() {
            0 => Ex { at, ty, kind: ExKind::Str(String::new()) },
            1 if matches!(out[0].kind, ExKind::Str(_)) => out.pop().unwrap(),
            _ => Ex { at, ty, kind: ExKind::Join(out) },
        }
    }

    fn name(&mut self, n: &str, want: Option<&Ty>, at: Span) -> Ex {
        if let Some(i) = self.find(n) {
            if self.locals[i].ty.is("nursery") {
                return self.no_value(n, at);
            }
            if self.moved_in.as_ref().is_some_and(|m| m.contains(&i)) {
                self.say("E0214", at, format!("`{n}` was moved in, so it is gone when the function returns")).fix(Fixer::Semantic, "look at it on entry: `old(…)`", Edit::around(at, "old(", ")"));
            }
            return Ex { at, ty: self.locals[i].ty.clone(), kind: ExKind::Local(i) };
        }
        let module = self.w.source.module(at);
        if let Some(e) = self.constant(whole(module, n), at) {
            _ = want.is_some_and(|w| self.goes_first(n, w, at));
            return e;
        }
        if n == "none" && want.is_some_and(|w| w.is("maybe")) {
            return Ex { at, ty: want.unwrap().clone(), kind: ExKind::NoRef };
        }
        if let Some(e) = self.plain_variant(None, n, want, at) {
            return e;
        }
        if let Some(e) = self.function(module, n, at) {
            return e;
        }
        self.unknown(n, at)
    }

    fn constant(&self, name: String, at: Span) -> Option<Ex> {
        Some(Ex { at, ty: self.w.consts.get(&name)?.clone(), kind: ExKind::Const(name) })
    }

    /// The function `n` of the program's `module` as a value, or why it is none.
    fn function(&mut self, module: &str, n: &str, at: Span) -> Option<Ex> {
        let sig = self.w.fns.get(&(module.into(), n.into()))?;
        let for_c = std::mem::take(&mut self.for_c);
        if sig.kind.called_back() && !for_c {
            let d = self.bad("E0806", at, format!("`{n}` is for C to call, so its name is only given to C"));
            self.diags.last_mut().unwrap().hint("pass it right in the call of an `extern \"c\"` or of `hook.new`; Wave can call it by its name, as any other function");
            return Some(d);
        }
        if for_c && !sig.kind.called_back() {
            let d = self.bad("E0806", at, format!("C cannot call `{n}`"));
            self.diags.last_mut().unwrap().hint("C calls an `extern fn` without `pub`, which captures nothing and takes what C can give");
            return Some(d);
        }
        if !sig.generics.is_empty() || sig.kind.opens() || sig.lends.is_some() || !sig.fails_like.is_empty() {
            return Some(self.bad("E0116", at, format!("`{n}` is generic or lends its result, so it cannot be used as a value; wrap it in a closure")));
        }
        // Its type as a value would not say that a call holds them.
        if sig.params.iter().any(|p| p.1 == Mode::Read && self.w.held_by_c(&(module.into(), n.into()), &p.2)) {
            let d = self.bad("E0806", at, format!("`{n}` waits in C and holds what it is lent, so it is no value"));
            self.diags.last_mut().unwrap().hint("call it by its name, or pass a function that takes the object as `mut` and calls it");
            return Some(d);
        }
        let mut params: Vec<_> = sig.params.iter().map(|p| (p.1, p.2.clone())).collect();
        // C has the number of the hook where the handler has its state.
        if let (FnKind::Handler, Some(state)) = (sig.kind, params.first_mut()) {
            *state = (Mode::Read, Ty::of("hook.id", state.1.clone()));
        }
        // Its parameters have no names there, and one here may have the same.
        let limit = |n: &str| sig.params.iter().find(|p| p.0 == passed(n)).and_then(|p| if let Ty::Fn(f) = &p.2 { f.needs.clone() } else { None });
        let mut needs: Vec<String> = vec![];
        for n in sig.needs.iter().flat_map(|n| limit(n).unwrap_or(vec![n.clone()])) {
            if !needs.contains(&n) {
                needs.push(n);
            }
        }
        let ty = FnTy { pointer: true, mode: Mode::Read, params, ret: sig.ret.clone(), fails: sig.fails.clone(), needs: Some(widest(needs)) };
        Some(Ex { at, ty: Ty::Fn(Arc::new(ty)), kind: ExKind::FnName(whole(module, n)) })
    }

    /// `limit` or `twice` in `b.limit` and `b.twice`, where `b` is a module of the program.
    fn member(&mut self, module: &str, name: &Name, at: Span) -> Ex {
        let full = whole(module, &name.text);
        if let Err(bad) = self.allowed(self.w.private(&full, name.at)) {
            return bad;
        }
        let found = self.constant(full, at).or_else(|| self.function(module, &name.text, at));
        found.unwrap_or_else(|| {
            let bad = self.bad("E0101", name.at, format!("`{module}` has no constant or function `{}`", name.text));
            self.in_an_enum(module, name, at, None);
            bad
        })
    }

    /// Says how to write a variant whose enum was left out, where only the module stands before it. It is `at`, and one of
    /// `ty` if that is known.
    fn in_an_enum(&mut self, module: &str, name: &Name, at: Span, ty: Option<&Ty>) {
        let fits = |of: &str| ty.is_none_or(|ty| self.w.variants(ty).iter().any(|v| v.0 == of));
        let there = |of: &&String| (apart(of).0 == module || self.w.home(of).is_none() && leads(module, of)) && fits(of) && self.w.private(of, at).is_none();
        let full: Vec<String> = self.w.owners(&name.text).map(|o| o.0).filter(there).map(|of| format!("{}.{}", self.w.spelled(of, at), name.text)).collect();
        let at = Span { end: name.at.end, ..at };
        let class = if full.len() == 1 { Fixer::Mechanical } else { Fixer::Semantic };
        for one in full {
            self.diags.last_mut().unwrap().fix(class, format!("write `{one}`"), vec![Edit::Replace(at, one)]);
        }
    }

    /// The module that is called `m` at `at`, where no variable is.
    fn module(&self, m: &str, at: Span) -> Option<String> {
        if self.find(m).is_some() {
            return None;
        }
        self.w.modules.iter().find(|have| *have == m).or_else(|| self.w.source.part(at)?.names.get(m)).cloned()
    }

    /// Reports why something is out of reach here, if it is.
    fn allowed(&mut self, private: Option<Diag>) -> Result<(), Ex> {
        let Some(d) = private else { return Ok(()) };
        let at = d.at;
        self.diags.push(Diag { def: self.def.clone(), ..d });
        Err(Ex { at, ty: Ty::Never, kind: ExKind::Bad })
    }

    /// A variant without values, or `None` when nothing is called `n`.
    fn plain_variant(&mut self, of: Option<&str>, n: &str, want: Option<&Ty>, at: Span) -> Option<Ex> {
        match self.constructor(of, n, want, at) {
            Ok(Some((sig, make))) if sig.params.is_empty() => Some(self.through(&sig, make, vec![], &[], None, want, at, Marks { handled: false, wait: Wait::No, front: at })),
            Ok(Some((sig, _))) => {
                let bad = self.bad("E0105", at, format!("`{n}` carries {} values: `{n}(…)`", sig.params.len()));
                self.namesake(n, &sig.ret);
                Some(bad)
            }
            Err(bad) => Some(bad),
            Ok(None) => None,
        }
    }

    /// The full name of a type that `e` may be, which can have a module in front.
    fn type_named(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Name(n) => self.w.whole(n, e.at),
            ExprKind::Field(module, own) => match &module.kind {
                ExprKind::Name(m) if self.find(m).is_none() => self.w.whole(&format!("{m}.{}", own.text), e.at).filter(|n| self.w.types.contains_key(n)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether a variant of this enum may be written alone at `at`: it is of this module or of the language.
    fn near(&self, enum_: &str, at: Span) -> bool {
        if self.types.contains_key(enum_) { apart(enum_).0 == self.w.source.module(at) } else { !enum_.contains('.') }
    }

    /// Whether `of.n` is the variant `n` of the enum `of`. Only a type can stand in front of it in a pattern.
    fn enum_named(&mut self, of: &str, n: &str, at: Span, pattern: bool) -> Result<bool, Ex> {
        let Some(ShapeTy::Enum(vs)) = self.w.types.get(of).map(|t| &t.shape) else { return Ok(false) };
        let names: Vec<&str> = vs.iter().map(|v| v.0.as_str()).collect();
        let has = names.contains(&n);
        let written = self.w.spelled(of, at);
        let module = self.module(&written, at).filter(|m| {
            let full = whole(m, n);
            !has || self.w.fns.contains_key(&(m.clone(), n.into())) || self.w.source.has(m) && self.w.consts.contains_key(&full)
        });
        let other = [
            (self.generics.iter().any(|g| g.name.text == written), "a type parameter"),
            (!pattern && self.find(&written).is_some(), "a variable"),
            (!pattern && module.is_some(), "a module"),
        ].into_iter().find(|o| o.0);
        match other {
            Some((_, what)) if has => Err(self.bad("E0107", at, format!("`{of}` is an enum with a variant `{n}`, and also {what} here; rename one of them"))),
            Some(_) => Ok(false),
            None if has => self.allowed(self.w.private(of, at)).map(|()| true),
            None => {
                let text = format!("`{of}` has no variant `{n}`; it has {}", names.join(", "));
                Err(self.bad("E0101", at, text))
            }
        }
    }

    /// Reports a variant that several enums have, with each way to say which one.
    fn which(&mut self, n: &str, owners: &[String], at: Span) -> Ex {
        let bad = self.bad("E0107", at, format!("`{n}` is a variant of {}, and the type here does not decide", owners.join(" and ")));
        for of in owners.iter().map(|of| self.w.spelled(of, at)).collect::<Vec<_>>() {
            self.diags.last_mut().unwrap().put(at, &format!("{of}."), format!("say which one: `{of}.{n}`"));
        }
        bad
    }

    fn unknown(&mut self, n: &str, at: Span) -> Ex {
        let bad = self.bad("E0101", at, format!("there is no `{n}` here"));
        let shape = |name: &str| self.w.types.get(name).map(|t| &t.shape);
        let made = self.w.one_of_a_module(at, |name, own| own == n && matches!(shape(name), Some(ShapeTy::Struct(_))));
        let imported = |name: &str| self.types.contains_key(name) || self.w.source.imports(apart(name).0, at);
        let owner = self.w.one_of_a_module(at, |name, _| imported(name) && matches!(shape(name), Some(ShapeTy::Enum(vs)) if vs.iter().any(|v| v.0 == n)));
        let told = |found: Option<&str>| found.map(|name| (self.w.whose(name), self.w.spelled(name, at)));
        let (made, owner) = (told(made), told(owner));
        let names = self.w.source.part(at).into_iter().flat_map(|p| &p.names);
        let mut lent: Vec<&String> = names.filter(|(_, m)| self.w.items.get(&whole(m, n)) == Some(&Known { public: true, meaning: Meaning::Value })).map(|(m, _)| m).collect();
        lent.sort();
        let d = self.diags.last_mut().unwrap();
        d.habit(n);
        for m in &lent {
            let class = if lent.len() == 1 { Fixer::Mechanical } else { Fixer::Semantic };
            d.fix(class, format!("the module `{m}` has `{m}.{n}`"), vec![Edit::before(at, &format!("{m}."))]);
        }
        if let Some((whose, near)) = made {
            d.fix(Fixer::Mechanical, format!("{whose} has `{near}`"), vec![Edit::before(at, near.strip_suffix(n).unwrap())]);
        }
        if let Some((whose, of)) = owner {
            d.put(at, &format!("{of}."), format!("{whose} has a variant of that name: `{of}.{n}`"));
        }
        bad
    }

    /// Whether `n`, which this file defines, stands where the variant `n` of an enum from elsewhere would fit. The file's own is
    /// meant: whoever has that enum may add a variant at any time, and that changes nothing here.
    fn goes_first(&mut self, n: &str, want: &Ty, at: Span) -> bool {
        let here = Some(self.w.source.module(at));
        let owners: Vec<String> = self.w.variants(want).into_iter().filter(|v| v.2 == n).map(|v| v.0).collect();
        let first = !owners.is_empty() && owners.iter().all(|o| self.w.home(o) != here);
        if first {
            self.meant = Some((Span { end: at.start + n.len(), ..at }, owners.iter().map(|o| self.w.spelled(o, at)).collect()));
        }
        first
    }

    /// The signature of a struct or variant called `n`, or of the variant of the enum `of`. A variant of the wanted type
    /// wins over others.
    fn constructor(&mut self, of: Option<&str>, n: &str, want: Option<&Ty>, at: Span) -> Result<Option<(Sig, Make)>, Ex> {
        let owned = |name: &str, generics: Vec<Generic>, parts: Vec<(String, Ty)>, ret: Ty| Sig {
            kind: FnKind::Plain,
            name: name.into(),
            generics,
            params: parts.into_iter().map(|(l, t)| (l, Mode::Move, t)).collect(),
            ret,
            lends: None,
            from: vec![],
            fails: vec![],
            fails_like: vec![],
            needs: vec![],
        };
        let unnamed = |tys: Vec<Ty>| tys.into_iter().map(|t| (String::new(), t)).collect::<Vec<_>>();
        let own = of.is_none() && self.w.makes(&whole(self.w.source.module(at), n));
        let want = want.filter(|w| !own || !self.goes_first(n, w, at));
        let found = want.map(|w| self.variant_of(w, of, n, at)).transpose()?.flatten();
        // Of a type with open parts only this much is known: which one it is.
        let open = found.as_ref().filter(|f| want.is_some_and(Ty::holds_never) && self.types.contains_key(&f.0)).map(|f| f.0.clone());
        let of = of.or(open.as_deref());
        if let (Some(want), Some((owner, i, _, tys))) = (want.filter(|w| !w.holds_never()), found) {
            let ret = match want {
                Ty::Named(o, all) if o == "one_of" => all.iter().find(|t| t.is(&owner)).unwrap().clone(),
                _ => want.clone(),
            };
            return Ok(Some((owned(n, vec![], unnamed(tys), ret), Make::Variant(i))));
        }
        let generic = |g: &str| Generic { name: Name { at, text: g.into() }, bounds: vec![ast::Path { at, parts: vec!["any".into()] }] };
        let param = |g: &str| Ty::Param(g.into());
        match n {
            _ if of.is_some() => {}
            "some" => return Ok(Some((owned(n, vec![generic("t")], unnamed(vec![param("t")]), Ty::of("option", param("t"))), Make::Variant(1)))),
            "none" => return Ok(Some((owned(n, vec![generic("t")], vec![], Ty::of("option", param("t"))), Make::Variant(0)))),
            "ok" | "err" => {
                let (g, i) = if n == "ok" { ("t", 0) } else { ("e", 1) };
                let ret = Ty::Named("result".into(), vec![param("t"), param("e")]);
                return Ok(Some((owned(n, vec![generic("t"), generic("e")], unnamed(vec![param(g)]), ret), Make::Variant(i))));
            }
            _ => {}
        }
        let this = |name: &str, info: &TypeInfo| Ty::Named(name.into(), info.generics.iter().map(|g| param(&g.name.text)).collect());
        let any = |info: &TypeInfo| info.generics.iter().map(|g| if is_int(g) { g.clone() } else { generic(&g.name.text) }).collect::<Vec<_>>();
        let full = self.w.whole(n, at).filter(|_| of.is_none());
        if let Some((full, info, fields)) = full.and_then(|full| {
            let info = self.w.types.get(&full)?;
            if let ShapeTy::Struct(fields) = &info.shape { Some((full, info, fields)) } else { None }
        }) {
            if self.w.opaque(&Ty::named(&full)) {
                return Err(self.bad("E0801", at, format!("only C knows what a `{n}` is, so only C makes one")));
            }
            if let Some(module) = self.w.sealed(&Ty::named(&full)) {
                return Err(self.bad("E0117", at, format!("only `{module}` makes a `{n}`, by opening or creating one")));
            }
            self.allowed(self.w.private(&full, at).or_else(|| fields.iter().find_map(|f| self.w.private_field(&full, &f.0, at))))?;
            return Ok(Some((owned(n, any(info), fields.clone(), this(&full, info)), Make::Struct)));
        }
        if own {
            return Ok(None);
        }
        // Where nothing asks for one of the library's own, it takes no short name from the program.
        let mut owners: Vec<_> = self.w.owners(n).filter(|o| of.map_or_else(|| self.near(o.0, at), |of| o.0 == of)).collect();
        // The library may gain a type at any time, and what the program means by its own name stays.
        if owners.iter().any(|o| self.types.contains_key(o.0)) {
            owners.retain(|o| self.types.contains_key(o.0));
        }
        match owners.as_slice() {
            [] => Ok(None),
            [(name, info, i, tys)] => Ok(Some((owned(n, any(info), unnamed((*tys).clone()), this(name, info)), Make::Variant(*i)))),
            many => {
                let owners: Vec<String> = many.iter().map(|o| o.0.clone()).collect();
                Err(self.which(n, &owners, at))
            }
        }
    }

    fn index(&mut self, base: &Expr, items: &[Bracket], at: Span) -> Ex {
        let base = self.expr(base, None);
        let ([item @ (Bracket::Expr(key) | Bracket::From(key))], Ty::Named(n, args)) = (items, peel(&base.ty)) else {
            if base.ty == Ty::Never {
                return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
            }
            return self.bad("E0114", at, format!("a `{}` is not indexed like this", base.ty));
        };
        let int = Ty::named("i64");
        let (key_ty, elem, slice) = match n.as_str() {
            "vec" | "slice" | "array" | "buf" => (int, args[0].clone(), Some(Ty::of("slice", args[0].clone()))),
            // Its elements need not lie side by side.
            "ringbuf" | "slice.gap" => (int, args[0].clone(), None),
            "string" | "str" => (int, Ty::named("u8"), Some(Ty::named("str"))),
            "store" => (args[0].clone(), args[1].clone(), None),
            "pool" => (Ty::of("handle", args[0].clone()), args[0].clone(), None),
            "map" => return self.bad("E0114", at, "a map is not indexed; use `lookup(m, key)` or `entry(mut m, key, init)` with `with`".into()),
            _ => {
                let bad = self.bad("E0114", at, format!("a `{}` cannot be indexed", base.ty));
                if of_text(&base.ty) {
                    self.diags.last_mut().unwrap().hint(PIECES);
                }
                return bad;
            }
        };
        let ends = match (item, &key.kind) {
            (Bracket::From(_), _) => Some((key, None)),
            (_, ExprKind::Binary(BinOp::Range, a, b)) => Some((&**a, Some(b))),
            _ => None,
        };
        if matches!(item, Bracket::From(_)) && slice.is_none() {
            return self.bad("E0114", at, format!("a `{}` cannot be sliced", base.ty));
        }
        if let (Some((a, b)), Some(slice)) = (ends, slice) {
            let a = self.expr_as(a, &key_ty);
            let b = match b {
                Some(b) => self.expr_as(b, &key_ty),
                None => Ex { at: key.at, ty: key_ty.clone(), kind: ExKind::End },
            };
            let range = Ex { at: key.at, ty: Ty::of("range", key_ty), kind: ExKind::Range(Box::new(a), Box::new(b)) };
            return Ex { at, ty: slice, kind: ExKind::Index(Box::new(base), Box::new(range)) };
        }
        let key = self.expr_as(key, &key_ty);
        Ex { at, ty: elem, kind: ExKind::Index(Box::new(base), Box::new(key)) }
    }

    fn unary(&mut self, op: UnOp, whole: &Expr, inner: &Expr, want: Option<&Ty>, at: Span) -> Ex {
        let ex = |ty: Ty, kind: ExKind| Ex { at, ty, kind };
        match op {
            UnOp::Neg => {
                if let ExprKind::Int(n) = inner.kind {
                    return self.int(-n, want.filter(|w| int_range(w).is_some()).cloned().unwrap_or_else(|| Ty::named("i64")), at);
                }
                let e = self.expr(inner, want);
                self.operands(BinOp::Sub, &e.ty, e.at);
                ex(e.ty.clone(), ExKind::Neg(Box::new(e)))
            }
            UnOp::Not => ex(Ty::named("bool"), ExKind::Not(Box::new(self.expr_as(inner, &Ty::named("bool"))))),
            UnOp::BitNot => {
                let e = self.expr(inner, want);
                self.operands(BinOp::BitAnd, &e.ty, e.at);
                ex(e.ty.clone(), ExKind::BitNot(Box::new(e)))
            }
            UnOp::Try | UnOp::Catch => {
                let word = if op == UnOp::Try { "try" } else { "catch" };
                let (wait, call) = awaited(inner);
                let hint = match want {
                    Some(Ty::Named(n, args)) if op == UnOp::Catch => args.first().cloned().filter(|_| n == "result"),
                    Some(w) if op == UnOp::Try => Some(w.clone()),
                    _ => None,
                };
                let Some(mut call) = self.marked(call, hint.as_ref(), Marks { handled: true, wait, front: at }) else {
                    return self.bad("E0120", inner.at, format!("`{word}` goes in front of one call that can fail"));
                };
                if op == UnOp::Catch {
                    self.own(&mut call, false);
                    let error = self.error_of(&call, None);
                    let ty = if call.ty == Ty::Never { unit() } else { call.ty.clone() };
                    return ex(Ty::Named("result".into(), vec![ty, error]), ExKind::CatchResult(Box::new(call)));
                }
                let error = self.error_of(&call, Some((Fixer::Mechanical, Edit::up_to(at, inner.at, ""))));
                if self.ends_test() && error != Ty::Never {
                    let error = self.hidden(error, Origin::Owned { mutable: false }, at);
                    let ends = self.test_ends(error, at);
                    return self.chosen(ex(call.ty.clone(), ExKind::CatchBlock(Box::new(call), error, ends)));
                }
                if let ExKind::Call { fails, .. } | ExKind::Nursery { fails, .. } = &call.kind {
                    fails.clone().iter().for_each(|f| self.may_fail(f, at));
                }
                ex(call.ty.clone(), ExKind::Try(Box::new(call)))
            }
            UnOp::Box => {
                let hint = want.and_then(|w| if let Ty::Named(n, a) = w { (n == "box").then(|| a[0].clone()) } else { None });
                let mut e = self.expr(inner, hint.as_ref());
                self.own(&mut e, false);
                // Nothing drops a reference, so what the box holds would never be freed.
                if self.w.class(&e.ty) == Class::View {
                    self.say("E0201", e.at, format!("`{}` is a reference, and a `box` owns what is in it", e.ty)).hint("give the box a value of its own, such as a `copy`");
                }
                self.need("alloc", at, "`box`");
                ex(Ty::of("box", e.ty.clone()), ExKind::Box(Box::new(e)))
            }
            UnOp::Copy => {
                let e = self.expr(inner, want);
                self.present(&e);
                if e.ty.is("maybe") {
                    return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
                }
                let class = self.w.class_in(&e.ty, &self.generics);
                let ty = match &e.ty {
                    Ty::Named(n, _) if n == "str" => Ty::named("string"),
                    Ty::Named(n, a) if n == "slice" => Ty::Named("vec".into(), a.clone()),
                    t if class == Class::View || !self.w.copyable(t, &self.generics) => {
                        let t = t.clone();
                        return self.bad("E0204", at, format!("a `{t}` cannot be copied"));
                    }
                    t => t.clone(),
                };
                if !self.w.copies_at_once(&e.ty) && e.ty != Ty::Never {
                    self.need("alloc", at, "`copy`");
                }
                ex(ty, ExKind::Copy(Box::new(e)))
            }
            UnOp::Move => {
                let e = self.expr(inner, want);
                match e.kind {
                    ExKind::Local(i) => self.moved(i, e, at),
                    ExKind::Bad => e,
                    ExKind::Field(..) | ExKind::Index(..) => {
                        let whole = if let ExKind::Field(of, _) = &e.kind && let Ty::Named(name, _) = peel(&of.ty) { self.w.fields(peel(&of.ty)).map(|f| (self.w.spelled(name, at), f)) } else { None };
                        let how = whole.map(|(name, fields)| format!("take it apart with `let {name}({}) = move …`, or ", fields.into_iter().map(|f| f.0).collect::<Vec<_>>().join(", ")));
                        self.say("E0213", at, "part of a value cannot be moved out".into()).hint(format!("{}swap it with `replace`", how.unwrap_or_default()));
                        ex(Ty::Never, ExKind::Bad)
                    }
                    // A loop says with it that each item is given away, whoever had the list.
                    _ if self.opened == Some((at, FnKind::Iter)) => {
                        let mut e = e;
                        self.own(&mut e, false);
                        ex(e.ty.clone(), ExKind::Move(Box::new(e)))
                    }
                    _ => {
                        self.free_to_take(at, "", &e);
                        ex(Ty::Never, ExKind::Bad)
                    }
                }
            }
            UnOp::Await => {
                let (wait, call) = awaited(whole);
                let Some(done) = self.marked(call, want, Marks { handled: false, wait, front: at }) else {
                    let tries = matches!(call.kind, ExprKind::Unary(UnOp::Try, _));
                    let bad = self.bad("E0702", inner.at, "`await` goes in front of one call that can pause".into());
                    if let (true, ExprKind::Unary(_, rest)) = (tries, &call.kind) {
                        self.diags.last_mut().unwrap().fix(Fixer::Mechanical, "write `try await`, in this order", vec![Edit::up_to(at, rest.at, "try await ")]);
                    }
                    return bad;
                };
                done
            }
        }
    }

    /// The type a failing call fails with. Reports a call that cannot fail.
    fn error_of(&mut self, call: &Ex, without: Option<(Fixer, Edit)>) -> Ty {
        match &call.kind {
            ExKind::Call { fails, .. } | ExKind::Nursery { fails, .. } if !fails.is_empty() => {
                // Two type parameters may stand for one error.
                let mut all: Vec<Ty> = vec![];
                fails.iter().for_each(|f| if !all.contains(f) { all.push(f.clone()) });
                // Its variants are known by the name of the enum.
                let twice = all.iter().enumerate().find_map(|(i, a)| match a {
                    Ty::Named(n, _) => all[..i].iter().find(|b| b.is(n)).map(|b| (b, a, n)),
                    _ => None,
                });
                match twice {
                    Some((a, b, n)) => self.bad("E0107", call.at, format!("this can fail with `{a}` and with `{b}`, and a `{n}` would be either")).ty,
                    None if all.len() == 1 => all.remove(0),
                    None => Ty::Named("one_of".into(), all),
                }
            }
            ExKind::Bad => Ty::Never,
            ExKind::Spawn { .. } => {
                let bad = self.bad("E0120", call.at, "`spawn` only starts a task, and cannot fail".into()).ty;
                self.diags.last_mut().unwrap().hint("a task that fails ends its nursery, so mark that: `try await nursery n { … }`");
                bad
            }
            _ => {
                let d = self.say("E0120", call.at, "this cannot fail, so it takes no `try` or `catch`".into());
                if let Some((class, edit)) = without {
                    d.fix(class, "leave it out", vec![edit]);
                }
                Ty::Never
            }
        }
    }

    /// Checks that `op` works on `ty`.
    fn operands(&mut self, op: BinOp, ty: &Ty, at: Span) {
        let int = int_range(ty).is_some();
        let ok = *ty == Ty::Never || match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => is_number(ty) || self.w.meets(ty, "number", &self.generics),
            BinOp::Rem | BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap | BinOp::Shl | BinOp::Shr => int,
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => int || ty.is("bool"),
            BinOp::Eq | BinOp::Ne => is_float(ty) || self.w.meets(ty, "eq", &self.generics),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => is_float(ty) || self.w.meets(ty, "order", &self.generics),
            BinOp::And | BinOp::Or => ty.is("bool"),
            BinOp::Range => int,
        };
        if !ok {
            let derive = match op {
                BinOp::Eq | BinOp::Ne => Some("add `derives eq` to its type"),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Some("add `derives order` to its type"),
                BinOp::Add if ty.is("string") || ty.is("str") => Some("join text with \"{a}{b}\" or `append(mut a, b)`"),
                _ => None,
            };
            let d = self.say("E0113", at, format!("a `{ty}` does not work with this operator"));
            derive.map(|note| d.hint(note));
        }
    }

    /// `a <= x < b` is `a <= x and x < b`. A variable, a constant, a number or a field of one is read again, which nothing
    /// can tell from reading it once. What else stands in the middle is held, as an arm of a `match` holds it, and `a` before it.
    fn between(&mut self, (a, first): (&Expr, BinOp), x: &Expr, (second, b): (BinOp, &Expr), at: Span) -> Ex {
        let bool = Ty::named("bool");
        let left = self.binary(first, a, x, None, at);
        let ExKind::Binary(_, a, middle) = left.kind else { return left };
        let both = |l: Ex, r: Ex| Ex { at, ty: Ty::named("bool"), kind: ExKind::Binary(BinOp::And, Box::new(l), Box::new(r)) };
        let compared = |l: Ex, r: Ex| Ex { at, ty: Ty::named("bool"), kind: ExKind::Binary(first, Box::new(l), Box::new(r)) };
        if read_again(x) {
            let right = self.binary(second, x, b, Some(&bool), at);
            return both(compared(*a, *middle), right);
        }
        self.once(*a, |cx, l| {
            cx.once(*middle, |cx, m| {
                // A word of the language, so no program has this name.
                cx.scopes.push(vec![("in".into(), m)]);
                let held = Expr { at: x.at, kind: ExprKind::Name("in".into()) };
                let right = cx.binary(second, &held, b, Some(&bool), at);
                cx.scopes.pop();
                let read = |cx: &Self, i: usize| Ex { at, ty: cx.locals[i].ty.clone(), kind: ExKind::Local(i) };
                both(compared(read(cx, l), read(cx, m)), right)
            })
        })
    }

    /// `match value { held => body }`, with a local that no program names.
    fn once(&mut self, mut value: Ex, body: impl FnOnce(&mut Self, usize) -> Ex) -> Ex {
        let (mode, origin) = if value.fresh(self.w) && self.w.class(&value.ty) != Class::Copy {
            self.own(&mut value, false);
            (Mode::Move, Origin::Owned { mutable: false })
        } else {
            (Mode::Read, Origin::Ref { mutable: false })
        };
        let local = self.hidden(peel(&value.ty).clone(), origin, value.at);
        let body = body(self, local);
        let arms = vec![hir::Arm { patterns: vec![Pat::Bind(local)], body }];
        Ex { at: value.at, ty: Ty::named("bool"), kind: ExKind::Match { mode, value: Box::new(value), arms } }
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr, want: Option<&Ty>, at: Span) -> Ex {
        let bool = Ty::named("bool");
        let compares = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        let (a, b) = if matches!(op, BinOp::And | BinOp::Or) {
            (self.expr_as(a, &bool), self.expr_as(b, &bool))
        } else {
            let hint = if compares || op == BinOp::Range { None } else { want.filter(|w| is_number(w)).cloned() };
            let shift = matches!(op, BinOp::Shl | BinOp::Shr);
            // The side that knows its type goes first and tells the other. How far a shift goes has nothing to tell.
            let (a, b) = if loose(a) && !loose(b) && !shift {
                let b = self.expr(b, hint.as_ref());
                (self.expr(a, Some(&b.ty).filter(|t| **t != Ty::Never)), b)
            } else {
                let a = self.expr(a, hint.as_ref());
                let ty = Some(&a.ty).filter(|t| **t != Ty::Never && !shift);
                let b = self.expr(b, ty);
                (a, b)
            };
            let shift = shift && int_range(&b.ty).is_some();
            if !shift && !self.fits(&b.ty, &a.ty) && !self.fits(&a.ty, &b.ty) {
                let (x, y) = (a.ty.clone(), b.ty.clone());
                let d = self.say("E0110", at, format!("the two sides differ: `{x}` and `{y}`"));
                if is_number(&x) && is_number(&y) {
                    d.fix(Fixer::Semantic, format!("convert the right side: `{x}(…)`"), Edit::around(b.at, &format!("{x}("), ")"));
                    d.fix(Fixer::Semantic, format!("convert the left side: `{y}(…)`"), Edit::around(a.at, &format!("{y}("), ")"));
                }
                return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
            }
            (a, b)
        };
        let ty = if a.ty == Ty::Never { b.ty.clone() } else { a.ty.clone() };
        self.operands(op, &ty, at);
        let ty = match op {
            BinOp::Range => Ty::of("range", ty),
            _ if compares => bool,
            _ => ty,
        };
        let (a, b) = (Box::new(a), Box::new(b));
        Ex { at, ty, kind: if op == BinOp::Range { ExKind::Range(a, b) } else { ExKind::Binary(op, a, b) } }
    }

    fn with(&mut self, binds: &[Bind], value: &Expr, body: &ast::Block, other: Option<&ast::Block>, want: Option<&Ty>, at: Span) -> Ex {
        let value = match &value.kind {
            ExprKind::Call(callee, args) if matches!(&callee.kind, ExprKind::Name(n) if n == "lock" && !self.has_own(n, value.at)) => self.lock(args, value.at),
            _ => self.opening(value, FnKind::Access),
        };
        let locks = matches!(value.kind, ExKind::Lock(_));
        let (types, may_miss) = match &value.ty {
            // Two may be the same mutex, and then nothing is taken.
            _ if let ExKind::Lock(all) = &value.kind => {
                let held = |m: &Ex| match peel(&m.ty) {
                    Ty::Named(n, of) if n == "mutex" => of[0].clone(),
                    _ => Ty::Never,
                };
                (all.iter().map(held).collect(), all.len() > 1)
            }
            // The halves of a `split` are always there; a `pair` may be the same element twice.
            Ty::Named(n, args) if n == "slice.two" => (vec![args[0].clone(), args[0].clone()], other.is_some() && !args[0].is("slice")),
            Ty::Named(n, args) if n == "maybe" => (vec![args[0].clone()], true),
            // It is meant as one that may be absent, and what follows is read that way.
            Ty::Named(n, args) if n == "option" && other.is_some() => {
                self.say("E0114", value.at, "`with … else` opens what is lent, and an `option` is a value".into()).hint("write `match x { some(y) => …, none => … }`");
                (vec![args[0].clone()], true)
            }
            ty => (vec![ty.clone()], matches!(&value.kind, ExKind::Index(base, _) if peel(&base.ty).is("pool")) && other.is_some()),
        };
        if types.len() != binds.len() {
            self.say("E0114", at, format!("this `with` binds {} names, and here are {}", types.len(), binds.len()));
        }
        if value.ty != Ty::Never && may_miss != other.is_some() {
            if may_miss {
                self.say("E0114", value.at, "this may be absent, so `with` needs an `else`".into()).hint("say what happens then: `else { }` if that is nothing");
            } else {
                self.say("E0114", value.at, "this is always there, so `else` never runs".into());
            }
        }
        // What a mutex holds changes although the mutex is only read.
        if binds.iter().any(|b| b.mutable) && !locks {
            self.writable(&value);
        }
        self.scopes.push(Vec::new());
        let types = types.into_iter().chain(std::iter::repeat(Ty::Never));
        let origin = |b: &Bind, ty: &Ty| if ty.changes_hands() { Origin::Owned { mutable: false } } else { Origin::Ref { mutable: b.mutable } };
        let binds = binds.iter().zip(types).map(|(b, ty)| {
            let origin = origin(b, &ty);
            self.declare(&b.name, ty, origin)
        }).collect();
        let outer = self.frame().locked;
        self.frame().locked |= locks;
        let body = self.block(body, want);
        self.frame().locked = outer;
        self.scopes.pop();
        let hint = for_next(want, &body.ty);
        let other = other.map(|o| self.block(o, hint.as_ref()));
        let ty = match &other {
            Some(o) if body.ty == Ty::Never => o.ty.clone(),
            _ => body.ty.clone(),
        };
        self.chosen(Ex { at, ty, kind: ExKind::With { binds, value: Box::new(value), body, other } })
    }

    /// `lock(m)` or `lock(a, b, …)` behind a `with`. It is a form of its own, since it takes as many as it likes.
    fn lock(&mut self, args: &[ast::Arg], at: Span) -> Ex {
        self.need("lock", at, "`lock`");
        if args.is_empty() {
            return self.bad("E0105", at, "`lock` takes the mutexes to hold, such as `lock(m)`".into());
        }
        let all = args.iter().map(|a| {
            let m = self.expr(&a.value, None);
            let stays = a.label.is_none() && !a.mutable && !matches!(m.kind, ExKind::Move(_));
            if m.ty != Ty::Never && !(stays && matches!(peel(&m.ty), Ty::Named(n, _) if n == "mutex")) {
                self.say("E0110", m.at, format!("`lock` takes mutexes that stay where they are, as `lock(m)`, and this is a `{}`", m.ty));
            }
            m
        }).collect();
        Ex { at, ty: unit(), kind: ExKind::Lock(all) }
    }

    // ---- nurseries

    /// A call or a nursery, with what is written in front of it. Nothing else takes a mark.
    fn marked(&mut self, e: &Expr, want: Option<&Ty>, marks: Marks) -> Option<Ex> {
        match &e.kind {
            ExprKind::Call(callee, args) => Some(self.call(callee, args, want, e.at, marks)),
            ExprKind::Nursery { name, size, within, body } => {
                let within = within.as_ref().map(|d| {
                    let d = self.expr_as(d, &Ty::named("clock.duration"));
                    self.need("io.clock", d.at, "`within`");
                    Box::new(d)
                });
                Some(self.nursery(name, *size, within, body, want, e.at, marks))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn nursery(&mut self, name: &Name, size: Option<i128>, within: Option<Box<Ex>>, body: &ast::Block, want: Option<&Ty>, at: Span, marks: Marks) -> Ex {
        let size = size.map(|n| {
            if !(1..=PLACES).contains(&n) {
                self.say("E0106", at, format!("a nursery of a fixed size has room for 1 to {PLACES} tasks, and not {n}")).hint("its tasks lie in the frame of the function; for any number of them write `nursery n`, which needs `alloc`");
            }
            n.clamp(1, PLACES) as usize
        });
        self.scopes.push(Vec::new());
        let local = self.declare(name, Ty::named("nursery"), Origin::Ref { mutable: false });
        self.nurseries.push(Nursery { local, grows: size.is_none(), fails: Vec::new() });
        let f = self.frame();
        let (declared, gathers) = (std::mem::take(&mut f.fails), f.gathers);
        if matches!(gathers, Gathers::Nothing | Gathers::Test) {
            f.gathers = Gathers::Failures;
        }
        let body = self.block(body, want);
        let f = self.frame();
        f.gathers = gathers;
        let mut fails = std::mem::replace(&mut f.fails, declared);
        self.scopes.pop();
        let tasks = self.nurseries.pop().unwrap().fails;
        for ty in tasks.into_iter().chain(within.is_some().then(|| Ty::named("timed_out"))) {
            if !fails.contains(&ty) {
                fails.push(ty);
            }
        }
        self.need("suspend", at, "a nursery, which waits for its tasks,");
        match marks.wait {
            Wait::No => self.unmarked(at, "a nursery waits for its tasks when its block ends".into()),
            Wait::Inside => {}
            Wait::Boxed => drop(self.say("E0702", at, "a nursery is no call, so it takes `await` without `box`".into())),
        }
        if !marks.handled && !fails.is_empty() {
            let why = fails.iter().map(Ty::to_string).collect::<Vec<_>>().join(" | ");
            self.unhandled(at, marks.front, format!("this nursery can fail with `{why}`"));
        }
        let e = Ex { at, ty: body.ty.clone(), kind: ExKind::Nursery { name: local, size, within, body, fails } };
        self.kept(&e);
        e
    }

    /// Checks that `e` does not leave a nursery as something that must be used up.
    fn kept(&mut self, e: &Ex) {
        if self.w.class_in(&e.ty, &self.generics) == Class::Linear {
            self.say("E0706", e.at, format!("a `{}` must be used up, and would be lost if a task failed while the nursery waits", e.ty)).hint("use it up inside, or keep it in a variable from outside the nursery");
        }
    }

    /// The same for what a `return` gives, if it leaves one.
    fn stays(&mut self, e: &Ex) {
        if !self.nurseries.is_empty() {
            self.kept(e);
        }
    }

    /// The name of a nursery stands in one place.
    fn no_value(&mut self, n: &str, at: Span) -> Ex {
        let bad = self.bad("E0705", at, format!("`{n}` is a nursery, and only `spawn({n}, …)` in its own block may name it"));
        self.diags.last_mut().unwrap().hint("what is called from there starts tasks in a nursery of its own, or sends what is to do through a `channel.sender`");
        bad
    }

    fn spawn(&mut self, args: &[ast::Arg], at: Span, marks: Marks) -> Ex {
        let named = args.first().and_then(|a| if let ExprKind::Name(n) = &a.value.kind { Some((n, self.find(n)?, a.value.at)) } else { None });
        let named = named.filter(|(_, i, _)| self.locals[*i].ty.is("nursery"));
        let Some((name, local, named_at)) = named else {
            let bad = self.bad("E0705", at, "`spawn` starts a task in a nursery that is open here, and takes its name first".into());
            self.diags.last_mut().unwrap().hint(format!("open one around it: {SPAWN}"));
            return bad;
        };
        let Some(i) = self.nurseries.iter().position(|n| n.local == local) else { return self.no_value(name, named_at) };
        let [_, ast::Arg { label: None, mutable: false, value: task @ Expr { kind: ExprKind::Closure { params, .. }, .. } }] = args else {
            let bad = self.bad("E0105", at, format!("`spawn({name}, …)` takes a closure, which is written here"));
            self.diags.last_mut().unwrap().hint(format!("write `spawn({name}, fn[…]() {{ … }})`, with what the task takes along or changes between the brackets"));
            return bad;
        };
        if !params.is_empty() {
            self.say("E0105", task.at, "nobody gives a task any arguments".into()).hint("list what it takes along: `fn[move x]() { … }`");
        }
        // Its own `fails` and `needs` are taken over below.
        let ty = Ty::Fn(Arc::new(FnTy { pointer: false, mode: Mode::Move, params: vec![], ret: unit(), fails: vec![], needs: None }));
        let task = self.expr(task, Some(&ty));
        self.room_for_each([&task]);
        if let Ty::Fn(f) = &task.ty {
            // The task runs later, when nothing is held.
            let locked = std::mem::take(&mut self.frame().locked);
            for n in f.needs.iter().flatten() {
                self.need(n, at, "this task");
            }
            self.frame().locked = locked;
            let fails = &mut self.nurseries[i].fails;
            let new: Vec<Ty> = f.fails.iter().filter(|t| !fails.contains(t)).cloned().collect();
            fails.extend(new);
        }
        match (self.nurseries[i].grows, marks.wait) {
            (true, Wait::No) => self.need("alloc", at, "`spawn` in a nursery that grows"),
            (true, Wait::Inside | Wait::Boxed) => drop(self.say("E0702", at, format!("`{name}` grows, so `spawn` never waits and takes no `await`"))),
            (false, Wait::No) => drop(self.say("E0701", at, format!("`{name}` has room for so many tasks, so `spawn` may wait for one to end")).put(at, "await ", "put `await` in front")),
            (false, Wait::Inside) => self.need("suspend", at, "`await spawn`"),
            (false, Wait::Boxed) => drop(self.say("E0702", at, "`spawn` takes `await` without `box`".into())),
        }
        Ex { at, ty: unit(), kind: ExKind::Spawn { nursery: local, task: Box::new(task), wait: marks.wait, times: 1 } }
    }

    // ---- calls

    /// `dyn[shape](x)`.
    fn boxed(&mut self, ty: Ty, args: &[ast::Arg], at: Span) -> Ex {
        let ([ast::Arg { value, .. }], Ty::Named(_, of)) = (args, &ty) else {
            return self.bad("E0105", at, format!("`{ty}(…)` boxes one value, and here are {}", args.len()));
        };
        let interface = of[0].to_string();
        let gone = HashMap::from([("self".to_string(), Ty::Never)]);
        let mentions = |t: &Ty| t.with(&gone) != *t;
        let fixed = |s: &Arc<Sig>| s.generics.len() == 1 && s.params.first().is_some_and(|p| p.2 == Ty::Param("self".into())) && !s.params[1..].iter().any(|p| mentions(&p.2)) && !mentions(&s.ret);
        if let Some(open) = self.w.interfaces.get(&interface).and_then(|sigs| sigs.iter().find(|s| !fixed(s))).cloned() {
            self.say("E0125", at, format!("`{interface}` cannot be a `dyn`: `{}` must take `self` first, mention it nowhere else, and have no type parameters", open.name));
        }
        let mut e = self.expr(value, None);
        self.own(&mut e, false);
        if e.ty != Ty::Never && !self.w.meets(&e.ty, &interface, &self.generics) {
            self.say("E0113", e.at, format!("`{}` does not implement `{interface}`", e.ty));
        } else if !self.w.copyable(&e.ty, &self.generics) {
            self.say("E0203", e.at, format!("a `dyn` may be dropped and copied, and a `{}` may not", e.ty));
        }
        self.need("alloc", at, "`dyn`");
        Ex { at, ty, kind: ExKind::Dyn(Box::new(e)) }
    }

    fn call(&mut self, callee: &Expr, args: &[ast::Arg], want: Option<&Ty>, at: Span, marks: Marks) -> Ex {
        if let Some(t) = expr_type(callee).filter(|t| matches!(&t.kind, TypeKind::Path(p, of) if p[0] == "dyn" && !of.is_empty())) {
            let ty = self.w.ty(&t, &self.generics, &mut self.diags);
            return self.boxed(ty, args, at);
        }
        let (head, types) = match &callee.kind {
            ExprKind::Index(base, items) if matches!(base.kind, ExprKind::Name(_) | ExprKind::Field(..)) => {
                let as_type = |b: &Bracket| match b {
                    Bracket::Type(t) => Some(t.clone()),
                    Bracket::Expr(e) => expr_type(e),
                    Bracket::From(_) => None,
                };
                let types: Option<Vec<Type>> = items.iter().map(as_type).collect();
                let types = types.map(|ts| ts.iter().map(|t| self.w.argument(t, &self.generics, &mut self.diags)).collect::<Vec<Ty>>());
                (&**base, types.unwrap_or_default())
            }
            _ => (callee, vec![]),
        };
        if let ExprKind::Field(module, name) = &head.kind {
            if let Some(of) = self.type_named(module) {
                match self.enum_named(&of, &name.text, head.at, false).and_then(|is| if is { self.constructor(Some(&of), &name.text, want, at) } else { Ok(None) }) {
                    Err(bad) => return bad,
                    Ok(None) => {}
                    Ok(Some((sig, make))) => return self.through(&sig, make, types, args, None, want, at, marks),
                }
            }
            if let ExprKind::Name(m) = &module.kind {
                if let Some(home) = self.module(m, module.at) {
                    if self.w.modules.contains(m) && !ALWAYS.contains(&m.as_str()) && !self.w.source.imports(m, module.at) {
                        self.say("E0101", module.at, format!("`{m}` is not imported")).fix(Fixer::Mechanical, format!("add `import {m}`"), vec![Edit::AddImport(module.at, m.clone())]);
                    }
                    if self.w.source.has(&home) && let Err(bad) = self.allowed(self.w.private(&whole(&home, &name.text), name.at)) {
                        return bad;
                    }
                    let made = self.type_named(head).and_then(|t| self.w.types.get(&t));
                    return match self.w.fns.get(&(home.clone(), name.text.clone())).cloned() {
                        Some(sig) if (home.as_str(), &*name.text) == ("isolate", "run") => self.isolate(&sig, types, args, want, at, marks),
                        Some(_) if (home.as_str(), &*name.text) == ("isolate", "outside") => self.outside(args, want, at),
                        Some(sig) => self.through(&sig, Make::Fn(home), types, args, None, want, at, marks),
                        // Where the library has a function and a type of one name, the function is what makes one.
                        None if matches!(made, Some(TypeInfo { shape: ShapeTy::Struct(_), .. })) => {
                            match self.constructor(None, &format!("{m}.{}", name.text), want, at) {
                                Err(bad) => bad,
                                Ok(made) => {
                                    let (sig, make) = made.expect("the type is there");
                                    self.through(&sig, make, types, args, None, want, at, marks)
                                }
                            }
                        }
                        None => {
                            let e = self.bad("E0101", name.at, format!("`{home}` has no function `{}`", name.text));
                            let d = self.diags.last_mut().unwrap();
                            if self.w.fns.contains_key(&("core".into(), name.text.clone())) {
                                d.hint(format!("write `{}(…)`, with no module in front", name.text));
                            } else {
                                d.habit(&format!("{m}.{}", name.text));
                            }
                            self.in_an_enum(&home, name, at, None);
                            let d = self.diags.last_mut().unwrap();
                            if d.fixes.is_empty() && self.w.modules.contains(&home) {
                                let mut has: Vec<&str> = self.w.fns.keys().filter(|f| f.0 == home).map(|f| f.1.as_str()).collect();
                                has.sort();
                                d.hint(format!("it has `{}`; `wave explain {home}` shows each", has.join("`, `")));
                            }
                            e
                        }
                    };
                }
            }
            if let ExprKind::Name(m) = &module.kind && self.find(m).is_none() && let Err(bad) = self.allowed(self.w.unimported(m, module.at)) {
                return bad;
            }
            let bad = self.bad("E0105", name.at, format!("there are no methods; write `{}(…)` with the value as its first argument", name.text));
            let rest = match args.first() {
                None => Some(Edit::Replace(Span { start: module.at.end, end: at.end, ..name.at }, ")".into())),
                Some(a) if !a.mutable && a.label.is_none() => Some(Edit::Replace(Span { start: module.at.end, end: a.value.at.start, ..name.at }, ", ".into())),
                Some(_) => None,
            };
            if let Some(rest) = rest {
                self.diags.last_mut().unwrap().fix(Fixer::Semantic, format!("write `{}(…)`", name.text), vec![Edit::before(module.at, &format!("{}(", name.text)), rest]);
            }
            return bad;
        }
        let ExprKind::Name(n) = &head.kind else {
            return self.bad("E0105", callee.at, "only a named function can be called".into());
        };
        if let Some(i) = self.find(n) {
            return self.call_value(i, args, head.at, at, marks);
        }
        // A function of the program's own may have the name too, but takes no nursery.
        let here = self.w.source.module(at).to_string();
        let own = self.w.fns.contains_key(&(here.clone(), n.clone())) && !args.first().is_some_and(|a| matches!(&a.value.kind, ExprKind::Name(n) if self.find(n).is_some_and(|i| self.locals[i].ty.is("nursery"))));
        if n == "spawn" && !own {
            return self.spawn(args, at, marks);
        }
        if n == "lock" && !self.has_own(n, at) {
            return self.bad("E0308", at, "`lock` holds a mutex for a block, so only `with` can use it".into());
        }
        match (n.as_str(), args) {
            ("old", [a]) if !own && self.moved_in.is_some() => {
                // Evaluated on entry, where parameters are whole and nothing else exists.
                let later = self.scopes.split_off(1);
                let moved_in = self.moved_in.take();
                let e = self.expr(&a.value, want);
                self.moved_in = moved_in;
                self.scopes.extend(later);
                let text = e.ty.is("str") || e.ty.is("slice");
                if !self.w.copyable(&e.ty, &self.generics) && !text {
                    return self.bad("E0204", at, format!("`old` keeps a copy, and a `{}` cannot be copied", e.ty));
                }
                return Ex { at, ty: e.ty.clone(), kind: ExKind::Old(Box::new(e)) };
            }
            ("some", [a]) if want.is_some_and(|w| w.is("maybe")) => {
                let Some(Ty::Named(_, inner)) = want else { unreachable!() };
                let place = self.expr_as(&a.value, &inner[0]);
                let lends_mut = matches!(self.frame().lends, Some((true, _)));
                if a.mutable != lends_mut {
                    self.say("E0210", at, format!("this function lends its result as `{}`", if lends_mut { "some(mut …)" } else { "some(…)" }));
                }
                if a.mutable {
                    self.writable(&place);
                }
                return Ex { at, ty: want.unwrap().clone(), kind: ExKind::SomeRef(Box::new(place)) };
            }
            (_, [a]) if is_number(&Ty::named(n)) || (!own && n == "trunc" && types.len() == 1) => {
                let to = if n == "trunc" { types[0].clone() } else { Ty::named(n) };
                let e = if loose(&a.value) && !matches!(a.value.kind, ExprKind::Float(_)) && !is_float(&to) && n != "trunc" { self.expr(&a.value, Some(&to)) } else { self.expr(&a.value, None) };
                if e.ty != Ty::Never && (!is_number(&e.ty) || (n == "trunc" && (int_range(&e.ty).is_none() || int_range(&to).is_none()))) {
                    return self.bad("E0110", at, format!("a `{}` does not convert to `{to}`", e.ty));
                }
                if e.ty != to && (varies(&e.ty) || varies(&to)) {
                    self.sized(at);
                }
                if let ExKind::Float(x) = e.kind && is_float(&to) {
                    return self.float(x, to, e.at);
                }
                let e = Box::new(e);
                return Ex { at, ty: to, kind: if n == "trunc" { ExKind::Truncate(e) } else { ExKind::Convert(e) } };
            }
            _ => {}
        }
        match self.constructor(None, n, want, at) {
            Ok(Some((sig, make))) => {
                let before = self.diags.len();
                let built = self.through(&sig, make, types, args, None, want, at, marks);
                let hides = || self.w.fns.iter().any(|((m, f), s)| self.w.modules.contains(m) && f == n && s.params.len() == args.len());
                if let Some(d) = self.diags[before..].iter_mut().find(|d| matches!(d.code, "E0105" | "E0117" | "E0211")).filter(|_| hides()) {
                    d.hint(format!("this `{n}` hides the function `{n}` of the library; rename yours to call that one"));
                }
                return built;
            }
            Err(bad) => return bad,
            Ok(None) => {}
        }
        // The first argument's type opens its namespace.
        let of = self.w.fns.get(&(here.clone(), n.clone())).cloned();
        let of = of.as_ref();
        // `none` and a list in brackets open one too, and wait for what else says of what they are.
        let waits = |a: &&ast::Arg| of.is_none_or(|s| !s.generics.is_empty()) && (matches!(a.value.kind, ExprKind::Array(_)) || self.turn_of(&a.value) == Turn::Empty);
        let waiting = args.first().filter(waits).map(|a| Ty::of(match &a.value.kind {
            ExprKind::Array(items) if items.is_empty() => "slice",
            ExprKind::Array(_) => "array",
            _ => "option",
        }, Ty::Never));
        // So does a plain number, unless the function here says which number it takes. 
        let number = args.first().filter(|_| of.and_then(|s| s.params.first()).is_none_or(|p| !is_number(&p.2))).and_then(|a| plain(&a.value));
        let waiting = waiting.or(number.clone());
        let first = args.first().filter(|a| self.turn_of(&a.value) != Turn::Closures).filter(|_| waiting.is_none()).map(|a| {
            self.for_c = of.is_some_and(|s| gives_to_c(s, 0)) && named(&a.value);
            let own = of.and_then(|s| outline(&s.params.first()?.2.with(&fresh(s))));
            self.expr(&a.value, own.as_ref())
        });
        let mut found: Vec<(Arc<Sig>, Make)> = Vec::new();
        let mut private = None;
        for m in [here.as_str(), "core"] {
            found.extend(self.w.fns.get(&(m.into(), n.clone())).map(|s| (s.clone(), Make::Fn(m.into()))));
        }
        match first.as_ref().map(|f| peel(&f.ty)).or(waiting.as_ref()) {
            Some(Ty::Never) if found.is_empty() => return Ex { at, ty: Ty::Never, kind: ExKind::Bad },
            Some(Ty::Named(t, of)) if t == "dyn" => {
                let i = of[0].to_string();
                let method = self.w.interfaces.get(&i).and_then(|sigs| sigs.iter().find(|s| s.name == *n));
                found.extend(method.map(|s| (s.clone(), Make::Method(i))));
            }
            Some(Ty::Named(t, _)) => {
                // A type of this module has the functions of this module, which are there already.
                let home = [apart(t).0];
                let spaces = if self.types.contains_key(t) { &home[..usize::from(home[0] != here)] } else { NAMESPACES.iter().find(|s| s.0 == t).map_or(&[][..], |s| s.1) };
                let hit = spaces.iter().find_map(|m| Some((self.w.fns.get(&(m.to_string(), n.clone()))?.clone(), m)));
                private = hit.as_ref().and_then(|(_, m)| self.w.private(&whole(m, n), head.at));
                let hit = hit.filter(|_| private.is_none()).map(|(sig, m)| (sig, Make::Fn(m.to_string())));
                // `max` of an `atomic` is another one than that of two numbers, which takes no `atomic`.
                if hit.is_some() {
                    found.retain(|f| !matches!(&f.1, Make::Fn(m) if m == "core"));
                }
                found.extend(hit);
                // The text it is given has to be empty, so only `"{x}"` calls a `show`.
                for (i, _) in self.w.impls.iter().filter(|i| i.1 == *t && i.0 != "show" && self.w.private(&i.0, at).is_none()) {
                    let m = impl_module(i, t);
                    let Some(sig) = self.w.fns.get(&(m.clone(), n.clone())) else { continue };
                    if self.w.in_reach(i, t, at) {
                        found.push((sig.clone(), Make::Fn(m)));
                    } else {
                        private = private.or_else(|| self.w.unimported(short(apart(i).0), head.at));
                    }
                }
            }
            Some(Ty::Param(p)) => {
                let bounds = self.generics.iter().filter(|g| g.name.text == *p).flat_map(|g| &g.bounds);
                for b in bounds.map(ast::Path::text).filter(|b| b != "show") {
                    let method = self.w.interfaces.get(&b).and_then(|sigs| sigs.iter().find(|s| s.name == *n));
                    found.extend(method.map(|s| (s.clone(), Make::Method(b.clone()))));
                }
            }
            _ => {}
        }
        // The type found what is in its namespace. One from here or from `core` is only meant if it takes such a thing.
        if let Some(ty) = first.as_ref().map(|e| &e.ty).or(number.as_ref()).filter(|_| found.len() > 1) {
            let (mut meant, other): (Vec<_>, Vec<_>) = found.into_iter().partition(|(sig, m)| !matches!(m, Make::Fn(home) if *home == here || home == "core") || self.takes(sig, ty));
            if meant.is_empty() {
                meant.extend(other.into_iter().next());
            }
            found = meant;
        }
        if found.len() > 1 {
            let homes: Vec<&str> = found.iter().filter_map(|(_, m)| if let Make::Fn(home) | Make::Method(home) = m { Some(home.split(" for ").next().unwrap()) } else { None }).collect();
            if homes.contains(&here.as_str()) {
                let library = homes.iter().find(|h| self.w.modules.iter().any(|m| m == *h)).map(|h| format!(", or write `{h}.{n}(…)` for the other")).unwrap_or_default();
                return self.bad("E0107", head.at, format!("`{n}` is both a function here and one of the argument's type; rename yours{library}"));
            }
            let bad = self.bad("E0107", head.at, format!("`{}` each have a `{n}` for this argument, and the call does not say which", homes.join("` and `")));
            let one = homes.iter().find(|h| self.w.interfaces.contains_key(**h));
            one.map(|i| self.diags.last_mut().unwrap().hint(format!("rename one of them, or call it in a function of its own that knows only one: `fn {n}_of[s: {i}](x: s)`")));
            return bad;
        }
        if found.is_empty() && let Err(bad) = self.allowed(private) {
            return bad;
        }
        match found.pop() {
            Some((sig, make)) => self.through(&sig, make, types, args, first.map(|e| (0, e)), want, at, marks),
            None if first.as_ref().is_some_and(|f| f.ty.is("maybe")) => {
                self.present(&first.unwrap());
                Ex { at, ty: Ty::Never, kind: ExKind::Bad }
            }
            // An array has no room to grow, so what a `vec` alone does is a matter of the type.
            None if first.as_ref().is_some_and(|f| matches!(peel(&f.ty), Ty::Named(t, _) if t == "array")) && self.w.fns.contains_key(&("vec".into(), n.clone())) => {
                let first = first.unwrap();
                let Ty::Named(_, of) = peel(&first.ty) else { unreachable!() };
                self.fit(&first.ty, &Ty::of("vec", of[0].clone()), first.at);
                Ex { at, ty: Ty::Never, kind: ExKind::Bad }
            }
            None => {
                let bad = self.unknown(n, head.at);
                if n == "show" {
                    self.diags.last_mut().unwrap().hint("`\"{x}\"` calls the `show` of `x`, as in `append(mut out, \"{x}\")`");
                } else if first.is_some_and(|f| of_text(&f.ty)) {
                    self.diags.last_mut().unwrap().hint(PIECES);
                }
                bad
            }
        }
    }

    /// Calls a function held in a parameter.
    fn call_value(&mut self, i: usize, args: &[ast::Arg], name_at: Span, at: Span, marks: Marks) -> Ex {
        let Local { name, ty, .. } = self.locals[i].clone();
        let Ty::Fn(f) = &ty else {
            if ty == Ty::Never {
                return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
            }
            return self.bad("E0105", name_at, format!("`{name}` is a `{ty}`, not a function"));
        };
        let sig = Sig {
            kind: FnKind::Plain,
            name: name.clone(),
            generics: vec![],
            params: f.params.iter().map(|(m, t)| (String::new(), *m, t.clone())).collect(),
            ret: f.ret.clone(),
            lends: None,
            from: vec![],
            fails: f.fails.clone(),
            fails_like: vec![],
            needs: self.asks_for(i, f),
        };
        let mut call = self.through(&sig, Make::Fn(String::new()), vec![], args, None, None, at, Marks { handled: true, ..marks });
        if f.pointer {
            self.unsized_frame(&call, "this goes through a `fnptr`");
        }
        if let ExKind::Call { callee, fails, .. } = &mut call.kind {
            let held = Ex { at: name_at, ty: ty.clone(), kind: ExKind::Local(i) };
            // The one call uses it up.
            let held = if ty.runs_once() { Ex { at: name_at, ty: ty.clone(), kind: ExKind::Move(Box::new(held)) } } else { held };
            *callee = Callee::Value(Box::new(held));
            let open = Ty::Param(name.clone());
            if self.fails_like.contains(&open) {
                fails.push(open);
            }
            if !marks.handled && !fails.is_empty() {
                self.unhandled(at, marks.front, format!("`{name}` can fail"));
            }
        }
        // What it is given may lead back to it.
        if let ExKind::Call { callee: Callee::Value(f), args, heap, .. } = &mut call.kind && self.waits(i) && matches!(&ty, Ty::Fn(f) if f.mode == Mode::Read) {
            let back = args.iter().map(|a| self.held(&a.1)).any(|h| !h.names.is_empty() || !h.inside.is_empty());
            if back {
                *heap = true;
                self.need("alloc", at, &format!("`{name}` may be called again by what it is given, and the frame of that call"));
                self.room_for_each([&**f].into_iter().chain(args.iter().map(|a| &a.1)));
            }
        }
        call
    }

    /// Tells in the last finding whose variant `n` was taken for, when another type has one of that name.
    fn namesake(&mut self, n: &str, taken: &Ty) {
        let Ty::Named(taken, _) = taken else { return };
        let has = |t: &TypeInfo| matches!(&t.shape, ShapeTy::Enum(vs) if vs.iter().any(|v| v.0 == n));
        let other = self.w.types.iter().filter(|(name, t)| *name != taken && has(t)).map(|(name, _)| name).min();
        if let Some(other) = other {
            let at = self.diags.last().unwrap().at;
            let note = format!("this `{n}` is the one of `{taken}`, and that of `{other}` is written `{}.{n}`", self.w.spelled(other, at));
            self.diags.last_mut().unwrap().hint(note);
        }
    }

    fn turn_of(&self, e: &Expr) -> Turn {
        match &e.kind {
            // A variable may have that name too.
            ExprKind::Name(n) if n == "none" && self.find(n).is_none() => Turn::Empty,
            ExprKind::Array(items) if items.is_empty() => Turn::Empty,
            ExprKind::Array(_) => Turn::Literals,
            ExprKind::Closure { .. } => Turn::Closures,
            // What is asked outside of an isolate is a closure too, and its type may name what the others decide.
            ExprKind::Call(callee, _) if matches!(&callee.kind, ExprKind::Field(module, name) if name.text == "outside" && matches!(&module.kind, ExprKind::Name(m) if m == "isolate")) => Turn::Closures,
            _ if loose(e) => Turn::Literals,
            _ => Turn::First,
        }
    }

    /// Whether the first parameter of a function can be a `got`.
    fn takes(&self, sig: &Sig, got: &Ty) -> bool {
        match sig.params.first().map(|p| &p.2) {
            None => false,
            Some(Ty::Param(p)) => sig.generics.iter().filter(|g| g.name.text == *p).flat_map(|g| &g.bounds).all(|b| self.w.meets(got, &b.text(), &self.generics)),
            Some(want) => outline(&want.with(&fresh(sig))).is_none_or(|w| self.fits(got, &w)),
        }
    }

    /// Checks a call against a signature, working out its type parameters on the way. One argument may be `known` already.
    #[allow(clippy::too_many_arguments)]
    fn through(&mut self, sig: &Sig, make: Make, types: Vec<Ty>, args: &[ast::Arg], known: Option<(usize, Ex)>, want: Option<&Ty>, at: Span, marks: Marks) -> Ex {
        let name = &sig.name;
        if sig.kind.opens() && self.opened.take() != Some((at, sig.kind)) {
            let how = if sig.kind == FnKind::Access { "an `access fn`, so only `with` can open it" } else { "an `iter fn`, so only `for` can run it" };
            return self.bad("E0308", at, format!("`{name}` is {how}"));
        }
        let fresh = fresh(sig);
        let mut solved: HashMap<String, Ty> = HashMap::new();
        if !types.is_empty() {
            if types.len() != sig.generics.len() {
                return self.bad("E0103", at, format!("`{name}` takes {} type arguments, and here are {}", sig.generics.len(), types.len()));
            }
            solved.extend(sig.generics.iter().map(|g| format!("${}", g.name.text)).zip(types));
        }
        if args.len() != sig.params.len() {
            let params: Vec<String> = sig.params.iter().map(|p| if p.0.is_empty() { p.2.to_string() } else { format!("{}: {}", p.0, p.2) }).collect();
            let bad = self.bad("E0105", at, format!("`{name}({})` takes {} arguments, and here are {}", params.join(", "), sig.params.len(), args.len()));
            if matches!(&make, Make::Fn(m) if self.w.modules.contains(m)) {
                self.diags.last_mut().unwrap().habit(&format!("{name}/{}", args.len()));
            }
            if matches!(make, Make::Variant(_)) {
                self.namesake(name, &sig.ret);
            }
            return bad;
        }
        for (a, p) in args.iter().zip(&sig.params) {
            let label = a.label.as_ref().map(|l| l.text.as_str());
            let named = matches!(make, Make::Struct);
            if (named && label != Some(&p.0)) || (!named && label.is_some_and(|l| l != p.0)) {
                let how = if named { format!("`{name}` is built with its fields named, in order; `{}:` comes here", p.0) } else { format!("this parameter is called `{}`", p.0) };
                let bad = self.bad("E0117", a.value.at, how);
                if named && args.iter().all(|a| a.label.is_none()) {
                    // With one field there is nothing to mix up.
                    let class = if args.len() == 1 { Fixer::Mechanical } else { Fixer::Semantic };
                    let names = args.iter().zip(&sig.params).map(|(a, p)| Edit::before(a.value.at, &format!("{}: ", p.0))).collect();
                    self.diags.last_mut().unwrap().fix(class, "name what each is for", names);
                }
                return bad;
            }
        }
        // Counting is all that a generic function may do with a table of texts: whatever else is given `str` for its
        // type could keep one that does not live long enough.
        let counts = name == "len" && matches!(&make, Make::Fn(m) if self.w.modules.contains(m));
        let kept = self.constant || counts;
        let ret = sig.ret.with(&fresh);
        // `t?` is wanted as `maybe[t]`, and only a call that may lend nothing gives one.
        let want = match want {
            Some(Ty::Named(n, of)) if n == "maybe" => matches!(sig.lends, Some((_, true))).then(|| &of[0]),
            // An `option` is no lent part, so it says nothing about what is lent.
            Some(w) if w.is("option") && matches!(sig.lends, Some((_, true))) => None,
            want => want,
        };
        // Where a `fn` is wanted, any function will do that does no more, and where the type leaves that open, any at all. So the
        // arguments say which it is, and what is asked for is only a hint. Any other `fnptr` must be the very one.
        let (mut asked, mut learned) = (HashMap::new(), HashMap::new());
        // Where nothing is wanted, the arguments still decide the type, and the value is reported as unused.
        if let Some(want) = want.filter(|w| !w.is("unit")) {
            let mut all = HashMap::new();
            solve(&ret, want, &mut all, kept);
            for (name, ty) in all {
                if ty.holds_never() || matches!(&ty, Ty::Fn(f) if !f.pointer || f.needs.is_none()) { &mut asked } else { &mut solved }.entry(name).or_insert(ty);
            }
        }
        let mut done: Vec<Option<Ex>> = args.iter().map(|_| None).collect();
        if let Some((i, mut e)) = known {
            if args[i].mutable {
                e = self.held_place(e);
            }
            solve(&sig.params[i].2.with(&fresh).with(&solved), &e.ty, &mut learned, kept);
            done[i] = Some(e);
        }
        // Only a function has a head.
        if self.head.is_some() && matches!(&make, Make::Fn(m) if IN_TESTS.contains(&(m, name))) {
            self.say("E0616", at, format!("only the block of a `test` can call `{name}`, which makes up what the program finds")).hint("call it in each `test` before what it is for");
        }
        // What learns its type from the other arguments waits for them.
        for turn in [Turn::First, Turn::Literals, Turn::Closures, Turn::Empty] {
            for (i, a) in args.iter().enumerate() {
                if done[i].is_some() || turn != self.turn_of(&a.value) {
                    continue;
                }
                // One empty argument that nothing tells its type is one mistake, however many follow.
                if turn == Turn::Empty && done.iter().flatten().any(|e| matches!(e.kind, ExKind::Bad)) {
                    done[i] = Some(Ex { at: a.value.at, ty: Ty::Never, kind: ExKind::Bad });
                    continue;
                }
                let open = sig.params[i].2.with(&fresh).with(&solved);
                let param = open.with(&learned);
                let hint = if turn == Turn::Closures { param } else { param.with(&asked) };
                self.for_c = named(&a.value) && (gives_to_c(sig, i) || i == 1 && makes_hook(&make, name));
                let hint = if let Ty::Fn(_) = hint { Some(hint) } else { outline(&hint).filter(|t| *t != Ty::Never) };
                let mut e = self.expr(&a.value, hint.as_ref());
                if a.mutable {
                    e = self.held_place(e);
                }
                solve(&open, &e.ty, &mut learned, kept);
                done[i] = Some(e);
            }
        }
        solved.extend(learned);
        // A method is that of what is in the `box`, as with any function of it.
        if let (Make::Method(_), Some(own)) = (&make, solved.get_mut("$self")) {
            *own = peel(own).clone();
        }
        for (name, ty) in asked {
            // It comes from the name of a type that was refused already.
            if ty.holds_never() && self.diags.iter().any(Diag::refuses) {
                solved.entry(name).or_insert(ty);
                continue;
            }
            // Only an `fnptr` can be a type argument.
            if let Ty::Fn(f) = ty {
                solved.entry(name).or_insert_with(|| Ty::Fn(Arc::new(FnTy { pointer: true, mode: Mode::Read, ..(*f).clone() })));
            }
        }
        for g in &sig.generics {
            let Some(ty) = solved.get(&format!("${}", g.name.text)).cloned() else {
                let refused = |e: &Ex| e.ty.holds_never() || matches!(&e.ty, Ty::Fn(f) if f.ret.holds_never());
                if done.iter().flatten().any(refused) && self.diags.iter().any(Diag::refuses) {
                    return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
                }
                let how = match &make {
                    Make::Variant(_) => format!("give the variable a type: `let x: {} = {name}{}`", sig.ret, if sig.params.is_empty() { "" } else { "(…)" }),
                    // Without an argument its module is written in front.
                    Make::Fn(m) if m != self.w.source.module(at) && sig.params.is_empty() => format!("write it: `{}.{name}[…]()`", short(m)),
                    Make::Fn(_) | Make::Method(_) | Make::Struct => format!("write it: `{name}[…](…)`"),
                };
                return self.bad("E0116", at, format!("nothing here decides `{}`; {how}", g.name.text));
            };
            if ty != Ty::Never && is_size(&ty, &self.generics) != is_int(g) {
                let d = mistaken(name, &ty, is_int(g), at);
                self.diags.push(d);
                return Ex { at, ty: Ty::Never, kind: ExKind::Bad };
            }
            let unmet: Vec<String> = g.bounds.iter().map(ast::Path::text).filter(|b| !self.w.meets(&ty, b, &self.generics)).collect();
            for b in unmet {
                // A rule of its own, which says why and not only that.
                if b == "mutex.value" && !matches!(ty, Ty::Param(_)) {
                    let why = crate::callback::stays(&self.w, &ty).expect("it does not meet that");
                    self.say("E0717", at, format!("a `{ty}` cannot be in a `mutex`, which threads share: {why}"));
                    continue;
                }
                let hint = if let Some(c) = closed_bound(&b) {
                    c.2.into()
                } else if let Some(way) = orderless(&ty, &b) {
                    way.into()
                } else if b == CROSSES && !matches!(ty, Ty::Param(_)) {
                    format!("no value of it crosses the border of an isolate: {}", self.w.stays_out(&ty, &self.generics).expect("it does not meet that"))
                } else if matches!(&ty, Ty::Named(d, of) if d == "dyn" && of[0].is(&b)) {
                    format!("a call through a `dyn` takes its frame from the heap, so each method of `{b}` that may pause has to say `alloc`")
                } else {
                    // Only what has an interface can be written by hand, and that beside the type.
                    let by_hand = self.w.interfaces.contains_key(&b);
                    match &ty {
                        Ty::Param(p) => format!("ask for it where `{p}` is declared: `[{p}: {b}]`"),
                        Ty::Named(n, _) if DERIVES.contains(&b.as_str()) && self.types.contains_key(n) => format!("add `derives {b}` to `{n}`{}", if by_hand { format!(" or an `impl {b} for {ty}`") } else { String::new() }),
                        _ if DERIVES.contains(&b.as_str()) => format!("nothing gives `{ty}` that; use a part of it that has `{b}`"),
                        _ => format!("add an `impl {b} for {ty}`"),
                    }
                };
                self.say("E0113", at, format!("`{name}` needs a type with `{b}`, and `{ty}` has none")).hint(hint);
            }
            let class = self.w.class_in(&ty, &self.generics);
            // As an argument for C, `some(text)` only lends it.
            let lent = want.is_some_and(|w| w.absent_view() == Some(&ty));
            // A table of texts is built of them.
            let table = (self.constant && matches!(make, Make::Variant(_) | Make::Struct) || counts) && self.w.is_text(&ty);
            if !table && (class == Class::View && !lent || (!self.w.copyable(&ty, &self.generics) && !g.bounds.iter().any(|b| b.text() == "any"))) {
                let d = self.say("E0203", at, format!("`{ty}` cannot be a type argument of `{name}`, which might drop, copy or store it"));
                if name == "send" && matches!(&make, Make::Fn(m) if m == "channel") {
                    d.hint("what must be used up goes in two steps: `with slot = try await reserve(tx) { put(move slot, move x) }`");
                }
            }
        }
        let mut fails: Vec<Ty> = sig.fails.iter().map(|f| f.with(&fresh).with(&solved)).collect();
        let mut needs: Vec<String> = sig.own_needs().cloned().collect();
        // Through a type parameter, `s.area` stands for whatever the real type does. What this call hands over does what
        // it does wherever it goes, so that is counted below.
        if let (Make::Method(_), Some(Ty::Param(p))) = (&make, solved.get("$self")) {
            let like = Ty::Param(format!("{p}.{name}"));
            if sig.own_fails().next().is_some() && self.fails_like.contains(&like) {
                let decided = sig.fails.iter().filter(|f| !sig.own_fails().any(|o| o == *f));
                fails = decided.map(|f| f.with(&fresh).with(&solved)).chain([like]).collect();
            }
            if !needs.iter().all(|n| self.frames[0].needs.iter().any(|have| covers(have, n))) {
                needs = vec![self.as_declared(p, name)];
            }
        }
        // A function that needs no `alloc` starts no task, nor does anything it calls. Work of an isolate never starts any.
        let mut shares = sig.needs.iter().any(|n| n == "alloc") && !matches!(&make, Make::Fn(m) if m == "isolate");
        for n in sig.needs.iter().filter(|n| sig.given(n)) {
            let like = passed(n);
            // One that may not pause here is reported where it is passed.
            let does = self.borrowed(sig, like, &done, &solved).1;
            shares |= like.contains('.') && does.iter().any(|x| x == "alloc" || passed(x).ends_with(&like[like.find('.').unwrap()..]));
            // `await g` stays: it also stands for all else that `g` does.
            needs.extend(does.into_iter().filter(|x| n.starts_with(WAITS) || x != "suspend"));
        }
        for n in &sig.fails_like {
            for f in self.borrowed(sig, n, &done, &solved).0 {
                if !fails.contains(&f) {
                    fails.push(f);
                }
            }
        }
        match (needs.iter().any(|n| pauses(n)), marks.wait) {
            (true, Wait::No) => self.unmarked(at, format!("`{name}` can pause")),
            (false, Wait::Inside | Wait::Boxed) => {
                let given = self.frames[0].needs.contains(name);
                let d = self.say("E0702", at, format!("`{name}` cannot pause, so it takes no `await`"));
                if given {
                    d.hint(format!("leave the `await` out, or say `needs {{ await {name} }}` if it may pause"));
                }
            }
            (true, Wait::Boxed) => self.need("alloc", at, "`await box`"),
            (true, Wait::Inside) | (false, Wait::No) => {}
        }
        for n in &needs {
            let before = self.diags.len();
            self.need(n, at, &if n == name { format!("calling `{name}`") } else { format!("`{name}`") });
            if vouched(n) && self.diags.len() > before {
                // By itself, or by a function that it is given.
                let own = if let Make::Fn(m) = &make { self.w.reach.get(&(m.to_string(), name.to_string())) } else { None };
                let way = own.map_or_else(|| done.iter().flatten().map(|e| self.leads_of(e, n)).find(|w| !w.is_empty()).unwrap_or_default(), |p| format!(": {}", p.join(" -> ")));
                self.diags.last_mut().unwrap().message.push_str(&way);
            }
        }
        let (mut out, mut heap) = (Vec::new(), false);
        for ((mut e, a), (pname, mode, ty)) in done.into_iter().flatten().zip(args).zip(&sig.params) {
            self.present(&e);
            let ty = ty.with(&fresh).with(&solved);
            let stores = matches!(make, Make::Struct | Make::Variant(_));
            if !self.fit(&e.ty, &ty, e.at) {
                e.ty = Ty::Never;
            }
            match (peel(&e.ty), &ty) {
                (Ty::Fn(_), _) if sig.kind == FnKind::C || makes_hook(&make, name) => self.given_to_c(&e, solved.get("$s").filter(|_| makes_hook(&make, name))),
                // The callee may put another function there, so what it may do has to be the same on both sides.
                (got @ Ty::Fn(_), Ty::Fn(f)) if *mode == Mode::Mut && f.pointer && *got != ty => self.fit_exact(&e, &ty),
                (Ty::Fn(_), Ty::Fn(declared)) => {
                    self.closure_allowed(sig, pname, &e, declared);
                    // Below, what is moved in has to be of the very type.
                    if *mode != Mode::Move || e.ty == ty || pointers(&e.ty, &ty) {
                        self.no_step(&e, declared);
                    }
                    // The emitter lends room for the frame of a function that is named in a call whose own frame lies here.
                    if !(marks.wait == Wait::Inside && matches!(e.kind, ExKind::FnName(_))) {
                        heap |= self.no_room(&e, &ty, (declared.needs.is_none() && sig.needs.iter().any(|n| passed(n) == pname)).then_some(name));
                    }
                }
                _ => {}
            }
            match (mode, a.mutable) {
                (Mode::Mut, true) => self.writable(&e),
                // What changes nothing goes wherever something that may is wanted.
                (Mode::Mut, false) if matches!(&ty, Ty::Fn(f) if !f.pointer) && (matches!(e.kind, ExKind::Closure { .. }) || matches!(peel(&e.ty), Ty::Fn(f) if f.pointer || f.mode == Mode::Read)) => {}
                (Mode::Mut, false) => drop(self.say("E0210", e.at, format!("`{name}` changes this argument, so say so")).put(e.at, "mut ", "write `mut` in front")),
                (Mode::Read | Mode::Move, true) => drop(self.say("E0211", e.at, format!("`{name}` does not change this argument, so it takes no `mut`"))),
                (Mode::Move, false) => {
                    if e.ty != Ty::Never && self.w.class(&ty) != Class::View && e.ty.said() != ty && !pointers(&e.ty, &ty) {
                        self.fit_exact(&e, &ty);
                    }
                    if !matches!(make, Make::Variant(_)) || self.w.class(&ty) != Class::View {
                        self.own(&mut e, false);
                    }
                }
                (Mode::Read, false) if matches!(e.kind, ExKind::Move(_)) => {
                    let ExKind::Move(inner) = &e.kind else { unreachable!() };
                    self.say("E0211", e.at, format!("`{name}` only reads this argument, so it takes no `move`")).fix(Fixer::Mechanical, "leave the `move` out", vec![Edit::up_to(e.at, inner.at, "")]);
                }
                (Mode::Read, false) => {
                    if let Make::Fn(m) = &make
                        && self.w.held_by_c(&(m.to_string(), name.to_string()), &ty)
                    {
                        let before = self.diags.len();
                        self.writable(&e);
                        if let Some(d) = self.diags.get_mut(before) {
                            d.message.push_str(&format!(": `{name}` waits in C, and holds what it is lent as if it changed it"));
                        }
                    }
                }
            }
            debug_assert!(!stores || *mode == Mode::Move);
            out.push((*mode, e));
        }
        if !marks.handled && !fails.is_empty() {
            self.unhandled(at, marks.front, format!("`{name}` can fail"));
        }
        if shares {
            self.room_for_each(out.iter().map(|a| &a.1));
        }
        let ty = ret.with(&solved);
        // A clause that is checked or left out must not make a difference. The library's `len` and the like only look.
        let changes = match &make {
            Make::Fn(module) => !self.w.modules.contains(module) || sig.params.iter().any(|p| self.w.holds_shared(&p.2)),
            Make::Method(_) => true,
            Make::Variant(_) | Make::Struct => false,
        };
        if changes && matches!(self.frames[0].ret, Returns::Clause) {
            if let Some((_, e)) = out.iter().find(|a| self.w.holds_shared(&a.1.ty)) {
                let (at, ty) = (e.at, e.ty.clone());
                self.say("E0707", at, format!("`{name}` could change this `{ty}`, and a clause or a constant changes nothing")).hint("write a `test` for it");
            }
        }
        let ty = if matches!(sig.lends, Some((_, true))) { Ty::of("maybe", ty) } else { ty };
        let ty = if sig.kind == FnKind::Iter { Ty::of("items", ty) } else { ty };
        let values = |out: Vec<(Mode, Ex)>| out.into_iter().map(|a| a.1).collect();
        let types = sig.generics.iter().map(|g| solved[&format!("${}", g.name.text)].clone()).collect();
        let kind = match make {
            Make::Struct => ExKind::Struct(values(out)),
            Make::Variant(i) => ExKind::Variant(i, values(out)),
            Make::Fn(m) if m == "embed" => self.embedded(name, at, &values(out)),
            Make::Fn(m) => ExKind::Call { callee: Callee::Fn(m, name.clone(), Arc::new(sig.clone())), types, args: out, fails, wait: marks.wait, heap },
            Make::Method(i) => ExKind::Call { callee: Callee::Method(i, name.clone(), Arc::new(sig.clone())), types, args: out, fails, wait: marks.wait, heap },
        };
        let call = Ex { at, ty, kind };
        if matches!(solved.get("$self"), Some(t) if t.is("dyn")) {
            self.unsized_frame(&call, "this goes through a `dyn`");
        }
        call
    }

    /// The file that a call of `embed` names, where it stands as it may.
    fn embedded(&mut self, name: &str, at: Span, args: &[Ex]) -> ExKind {
        let [Ex { kind: ExKind::Str(path), at: written, .. }] = args else {
            self.say("E0904", at, format!("`embed.{name}` takes the path as a text that is written there, so that it is known which file the program holds")).hint("write it in quotes");
            return ExKind::Bad;
        };
        if self.whole_value != Some(at) {
            self.say("E0904", at, format!("`embed.{name}` stands only as the whole value of a `const`")).hint("give the file a constant of its own, and use that");
            return ExKind::Bad;
        }
        let package = &self.w.source.project.packages[self.w.source.part(at).expect("it is in a file").package];
        let read = match &package.real {
            Some(real) => embed::read(&package.folder, real, path),
            None => Err("there is no folder of a package here".into()),
        };
        let held = read.and_then(|bytes| match name {
            "bytes" => Ok(Embedded::Bytes(bytes.into())),
            _ => String::from_utf8(bytes).map(|text| Embedded::Text(text.into())).map_err(|e| {
                format!("`{}` is no UTF-8 from byte {} on, and `embed.bytes` takes a file as it is", content::harmless(path), e.utf8_error().valid_up_to())
            }),
        });
        match held {
            Ok(held) => ExKind::File(held),
            Err(why) => {
                self.say("E0905", *written, why);
                ExKind::Bad
            }
        }
    }

    /// C runs `e` during this call, or from now on for the hook that is made. Either way it does so in the name of whoever
    /// allows it here, so that needs what `e` does.
    fn given_to_c(&mut self, e: &Ex, state: Option<&Ty>) {
        let (ExKind::FnName(f), Ty::Fn(ty)) = (&e.kind, &e.ty) else {
            if e.ty != Ty::Never {
                self.say("E0806", e.at, "C is given a function by its name, so that what it may do is known here".into()).hint("write the name of an `extern fn`");
            }
            return;
        };
        for n in ty.needs.iter().flatten() {
            self.need(n, e.at, &format!("`{f}`, which C calls,"));
        }
        let Some(state) = state else { return };
        match ty.params.first() {
            Some((_, Ty::Named(id, of))) if id == "hook.id" && of[0] != *state => {
                let of = of[0].clone();
                _ = self.say("E0110", e.at, format!("`{f}` works on a `{of}`, and the state of this hook is a `{state}`"));
            }
            Some((_, Ty::Named(id, _))) if id == "hook.id" => {}
            _ => _ = self.say("E0806", e.at, format!("`{f}` has no `else`, so it says nothing of what C gets when the hook is closed or in use")).hint("write `else` and the answer behind its head"),
        }
    }

    /// What a function passed to this one may do here: `await f` if the signature lets it pause.
    fn as_allowed(&self, name: &str) -> String {
        let waits = format!("{WAITS}{name}");
        if self.frames[0].needs.contains(&waits) { waits } else { name.into() }
    }

    /// What the local `i` needs, whose type leaves that open: only a parameter can be named in `needs`.
    fn stands_for(&self, i: usize) -> String {
        if i < self.params { self.as_allowed(&self.locals[i].name) } else { OPEN.into() }
    }

    /// What a call of the function in the local `i` needs. An open type stands for whatever the caller passes in, and so does
    /// one with a limit if the signature names the parameter. Whether that pauses is then up to the limit, since a pointer is
    /// called in one way whatever it leads to.
    fn asks_for(&self, i: usize, f: &FnTy) -> Vec<String> {
        let Some(limit) = &f.needs else { return vec![self.stands_for(i)] };
        let own = self.as_allowed(&self.locals[i].name);
        if i >= self.params || !self.frames[0].needs.contains(&own) {
            return limit.clone();
        }
        let paused: Vec<String> = limit.iter().filter(|n| pauses(n)).cloned().collect();
        let own = if paused.is_empty() { passed(&own).to_string() } else { own };
        paused.into_iter().chain([own]).collect()
    }

    /// What a parameter that `need` names may do at most, if its type says so.
    fn limit(&self, need: &str) -> Option<&Vec<String>> {
        let given = self.locals[..self.params].iter().find(|l| l.name == passed(need))?;
        if let Ty::Fn(f) = &given.ty { f.needs.as_ref() } else { None }
    }

    /// What of `needs` a type that allows only `allowed` leaves out.
    fn beyond(&self, needs: &[String], allowed: &[String]) -> Vec<String> {
        let beyond = |n: &&String| !allowed.iter().any(|a| covers(a, n));
        needs.iter().filter(beyond).flat_map(|n| self.limit(n).map_or(std::slice::from_ref(n), |l| l)).filter(beyond).cloned().collect()
    }

    /// What a method of a type parameter may do: whether it pauses is up to its interface, not to who calls it.
    fn as_declared(&self, param: &str, method: &str) -> String {
        let mut bounds = self.generics.iter().filter(|g| g.name.text == param).flat_map(|g| &g.bounds);
        let waits = bounds.any(|b| self.w.interfaces.get(&b.text()).into_iter().flatten().any(|s| s.name == method && s.own_needs().any(|n| pauses(n))));
        format!("{}{param}.{method}", if waits { WAITS } else { "" })
    }

    /// A frame of unknown size cannot lie inside the caller's.
    fn unsized_frame(&mut self, call: &Ex, why: &str) {
        if matches!(call.kind, ExKind::Call { wait: Wait::Inside, .. }) {
            self.say("E0703", call.at, format!("{why}, so the size of its frame is not known")).put(call.at, "box ", "write `await box`");
        }
    }

    fn fit_exact(&mut self, e: &Ex, ty: &Ty) {
        if !ty.is("one_of") {
            self.say("E0110", e.at, format!("expected `{ty}`, found `{}`", e.ty));
        }
    }

    /// The failures and effects that `f`, or `s.get`, stands for in this call.
    fn borrowed(&self, sig: &Sig, like: &str, args: &[Option<Ex>], solved: &HashMap<String, Ty>) -> (Vec<Ty>, Vec<String>) {
        if let Some((g, method)) = like.split_once('.') {
            return match solved.get(&format!("${g}")) {
                Some(Ty::Param(p)) => (vec![Ty::Param(format!("{p}.{method}"))], vec![self.as_declared(p, method)]),
                Some(ty) => self.w.behind(sig, ty, g, method).map_or((vec![], vec![]), |s| (s.own_fails().cloned().collect(), s.own_needs().cloned().collect())),
                None => (vec![], vec![]),
            };
        }
        let i = sig.params.iter().position(|p| p.0 == like).unwrap();
        args[i].as_ref().map_or((vec![], vec![]), |e| self.does(e))
    }

    /// How the function that `e` gives may fail, and what it needs. A type without `needs` leaves open what the function does.
    fn does(&self, e: &Ex) -> (Vec<Ty>, Vec<String>) {
        let (mut fails, mut needs) = (vec![], vec![]);
        for from in e.origins() {
            let Ty::Fn(f) = peel(&from.ty) else { continue };
            let local = if let ExKind::Local(i) = from.kind { Some(i) } else { None };
            let own = local.map(|i| Ty::Param(self.locals[i].name.clone())).filter(|f| self.fails_like.contains(f));
            fails.extend(f.fails.iter().cloned().chain(own).filter(|f| !fails.contains(f)).collect::<Vec<_>>());
            let own = local.map_or_else(|| f.needs.clone().unwrap_or(vec![OPEN.into()]), |i| self.asks_for(i, f));
            needs.extend(own.into_iter().filter(|n| !needs.contains(n)).collect::<Vec<_>>());
        }
        (fails, needs)
    }

    /// A parameter that `needs` or `fails` names, as a place that changes: it has the type of a variable that holds it. A caller
    /// is charged for what it gave, so only what was got from that may be put there.
    fn held_place(&mut self, e: Ex) -> Ex {
        let ExKind::Local(i) = e.kind else { return e };
        let name = &self.locals[i].name;
        let named = self.frames[0].needs.iter().any(|n| passed(n) == name) || self.fails_like.iter().any(|f| *f == Ty::Param(name.clone()));
        if i < self.params && named { self.chosen(e) } else { e }
    }

    /// A function that one of several branches gives does what any of them may do, and is held and called like the strictest.
    fn chosen(&self, mut e: Ex) -> Ex {
        if let Ty::Fn(f) = &e.ty {
            let (fails, needs) = self.does(&e);
            let all: Vec<&FnTy> = e.origins().into_iter().filter_map(|o| if let Ty::Fn(f) = peel(&o.ty) { Some(&**f) } else { None }).collect();
            let pointer = all.iter().all(|f| f.pointer);
            let mode = [Mode::Move, Mode::Mut].into_iter().find(|m| all.iter().any(|f| f.mode == *m)).unwrap_or(Mode::Read);
            let needs = Some(widest(needs)).filter(|n| !n.iter().any(|n| n == OPEN));
            e.ty = Ty::Fn(Arc::new(FnTy { pointer, mode, fails, needs, ..(**f).clone() }));
        }
        e
    }

    /// Reports a `fnptr` that waits and goes on as an `fn`. Nobody lends it room, so its frame comes from the heap. With
    /// `open` that is the business of whoever calls the function of this name, and else of the type `to`. The answer is
    /// whether it was the caller's.
    fn no_room(&mut self, e: &Ex, to: &Ty, open: Option<&str>) -> bool {
        let Ty::Fn(to) = to else { return false };
        let bare = e.origins().into_iter().any(|o| matches!(peel(&o.ty), Ty::Fn(f) if f.pointer && f.needs.iter().flatten().any(|n| pauses(n))));
        if to.pointer || !bare {
            return false;
        }
        if let Some(name) = open {
            self.need("alloc", e.at, &format!("the frame of this function, for which `{name}` has no room,"));
        } else if !to.needs.iter().flatten().any(|n| n == "alloc") {
            self.say("E0503", e.at, "the frame of this function comes from the heap, and the type it is given as does not allow `alloc`".into())
                .hint("write the name of a function right in the call, or let the type say `alloc`");
        }
        open.is_some()
    }

    /// A pointer holds nothing but which function it is. To go on as one that may fail or pause in another way, it would need
    /// code that knows which one it was. There is some for a function that is named here, and none for a value.
    fn no_step(&mut self, e: &Ex, to: &FnTy) {
        let alike = |f: &FnTy| {
            let waits = |f: &FnTy| f.needs.iter().flatten().any(|n| pauses(n));
            f.fails.len() == to.fails.len() && f.fails.iter().all(|x| to.fails.contains(x)) && waits(f) == waits(to)
        };
        // An open type is that of whatever is given.
        if !to.pointer || to.needs.is_none() {
            return;
        }
        for o in e.origins() {
            match peel(&o.ty) {
                Ty::Fn(f) if f.pointer && !matches!(o.kind, ExKind::FnName(_)) && !alike(f) => {
                    let want = Ty::Fn(Arc::new(to.clone()));
                    self.say("E0110", o.at, format!("expected `{want}`, found `{}`", o.ty))
                        .hint("only a function that is named here becomes a `fnptr` that may fail or pause in another way; name it, or let what takes it ask for a `fn`");
                }
                _ => {}
            }
        }
    }

    /// Checks that the function that `e` gives does no more than the type under which it goes on says.
    fn only(&mut self, e: &Ex, ty: &Ty) {
        let (Ty::Fn(f), (fails, needs)) = (ty, self.does(e)) else { return };
        self.no_room(e, ty, None);
        self.no_step(e, f);
        let Some(allowed) = &f.needs else { return };
        for f in fails.iter().filter(|x| !f.fails.contains(x)) {
            self.say("E0122", e.at, format!("this function can fail with `{f}`, which the type `{ty}` does not allow"));
        }
        for n in &self.beyond(&needs, allowed) {
            self.say("E0503", e.at, format!("this function needs {}, which the type `{ty}` does not allow{}", quoted(n), self.leads_of(e, n)));
        }
    }

    /// Whether the local `i` is a function that may pause when it is called.
    fn waits(&self, i: usize) -> bool {
        matches!(&self.locals[i].ty, Ty::Fn(f) if !f.pointer && f.needs.as_ref().map_or_else(|| pauses(&self.as_allowed(&self.locals[i].name)), |n| n.iter().any(|n| pauses(n))))
    }

    fn held(&self, e: &Ex) -> Held {
        let known = |i: usize| self.held.get(&i).cloned().unwrap_or(Held { names: vec![i], inside: vec![] });
        let mut out = Held::default();
        // While the work asks one function outside it goes on nowhere else.
        for from in e.origins().into_iter().filter(|from| isolate::asks(from).is_none()) {
            if let ExKind::Local(i) = from.kind && self.waits(i) {
                let of = known(i);
                out.names.extend(of.names);
                out.inside.extend(of.inside);
            }
            out.inside.extend(from.outside().into_iter().filter(|i| self.waits(*i)).map(known).flat_map(|h| [h.names, h.inside].concat()));
        }
        out
    }

    /// Checks functions that go to where tasks may call them at the same time, or that may lead back to each other. Whoever
    /// calls one of these by its name must know that its frame may come from the heap.
    fn room_for_each<'e>(&mut self, given: impl IntoIterator<Item = &'e Ex>) {
        let mut seen: Vec<usize> = vec![];
        for e in given {
            let Held { names, inside } = self.held(e);
            let mut twice: Vec<usize> = names.iter().filter(|i| seen.contains(i)).copied().chain(inside).collect();
            seen.extend(names);
            twice.sort();
            twice.dedup();
            for i in twice {
                // One that changes something is called once at a time. One with an open type does what this function's
                // caller lets it, and this function has `alloc`.
                let Local { name, ty: Ty::Fn(f), .. } = self.locals[i].clone() else { unreachable!("it waits") };
                if f.mode != Mode::Read || f.needs.iter().all(|n| n.iter().any(|n| n == "alloc")) {
                    continue;
                }
                let written = self.head.as_ref().filter(|_| i < self.params).and_then(|(_, h)| match &h.params[i].ty.kind {
                    TypeKind::Fn(t) => t.needs.as_ref()?.last().map(|n| Edit::after(n.path.at, ", alloc")),
                    TypeKind::Path(..) | TypeKind::Int(_) => None,
                });
                self.say("E0503", e.at, format!("`{name}` may be called here while another call of it waits. The frame of the second one comes from the heap, and the type of `{name}` does not allow `alloc`"))
                    .fix(Fixer::Semantic, format!("add `alloc` to the `needs` in the type of `{name}`"), written.into_iter().collect());
            }
        }
    }

    /// A function passed down may do what its parameter's type says. Where that leaves the effects open, it may do anything
    /// the callee takes on as its own.
    fn closure_allowed(&mut self, sig: &Sig, param: &str, e: &Ex, declared: &FnTy) {
        let (fails, needs) = self.does(e);
        if !sig.fails_like.iter().any(|f| f == param) {
            for f in fails.iter().filter(|f| !declared.fails.contains(f)) {
                self.say("E0122", e.at, format!("this function can fail with `{f}`, which `{}` does not allow", sig.name));
            }
        }
        if let (Some(own), None) = (sig.needs.iter().find(|n| passed(n) == param), &declared.needs) {
            if own == param && needs.iter().any(|n| pauses(n)) {
                self.say("E0503", e.at, format!("this function can pause, which `{}` does not allow", sig.name)).hint(format!("only one that says `needs {{ await {param} }}` takes a function that pauses"));
            }
        } else {
            let allowed = declared.needs.clone().unwrap_or_default();
            for n in &self.beyond(&needs, &allowed) {
                self.say("E0503", e.at, format!("this function needs {}, which `{}` does not allow{}", quoted(n), sig.name, self.leads_of(e, n)));
            }
        }
    }

    /// The local `i` as one of the closure that takes it by `move`.
    fn take_along(&mut self, i: usize) -> usize {
        let Local { name, at, ty, origin } = self.locals[i].clone();
        if self.w.class(&ty) == Class::View {
            self.say("E0201", at, format!("`{name}` is a `{ty}`, and a reference is never captured by `move`"));
        } else if let Origin::Ref { .. } = origin {
            self.say("E0213", at, format!("`{name}` is only lent here, so a closure cannot take it"));
        }
        self.locals.push(Local { name: name.clone(), at, ty, origin: Origin::Owned { mutable: true } });
        self.scopes.last_mut().unwrap().push((name, self.locals.len() - 1));
        self.locals.len() - 1
    }

    fn closure(&mut self, captures: &[(Mode, Name)], params: &[Param], body: &ast::Block, want: Option<&Ty>, at: Span) -> Ex {
        let Some(Ty::Fn(f)) = want else {
            return self.bad("E0116", at, "a closure is written where a function is expected, as an argument".into());
        };
        let f = f.clone();
        let mut listed = Vec::new();
        for (mode, name) in captures {
            match self.find(&name.text) {
                Some(i) if self.locals[i].ty.is("nursery") => drop(self.no_value(&name.text, name.at)),
                Some(i) => listed.push((*mode, i)),
                None => drop(self.unknown(&name.text, name.at)),
            }
        }
        let ret = if unsolved(&f.ret) { Returns::Undecided(outline(&f.ret)) } else { Returns::Value(f.ret.clone()) };
        self.frames.push(Frame { ret, lends: None, fails: vec![], needs: vec![], gathers: Gathers::Everything, loops: vec![], yields: None, locked: false });
        self.scopes.push(Vec::new());
        let first = self.locals.len();
        let mut locals = Vec::new();
        for p in params {
            let ty = self.w.ty(&p.ty, &self.generics, &mut self.diags).passed(p.mode);
            let origin = match p.mode {
                Mode::Read => Origin::Ref { mutable: false },
                Mode::Mut => Origin::Ref { mutable: true },
                Mode::Move => Origin::Owned { mutable: true },
            };
            locals.push(self.declare(&p.name, ty, origin));
        }
        // What is moved in belongs to the closure, under the same name.
        for (_, i) in listed.iter().filter(|c| c.0 == Mode::Move) {
            locals.push(self.take_along(*i));
        }
        let nurseries = std::mem::take(&mut self.nurseries);
        let before = self.diags.len();
        let given = |cx: &Self| if let Returns::Value(ret) = &cx.frames.last().unwrap().ret { Some(ret.clone()) } else { None };
        let mut body = self.block_for(body, |cx| given(cx).or_else(|| outline(&f.ret)));
        self.nurseries = nurseries;
        let mut ret = given(self).unwrap_or_else(|| body.ty.clone());
        if unsolved(&f.ret) {
            // A `return` inside the final value came too late for it.
            let refused = self.diags[before..].iter().any(Diag::refuses);
            if refused || !self.fit(&body.ty, &ret, body.value.as_ref().map_or(body.end, |e| e.at)) {
                // What was refused may have been meant to decide it.
                ret = Ty::Never;
            }
        }
        body.value.iter().for_each(|e| self.only(e, &ret));
        self.own_block(&mut body);
        body.value.iter_mut().for_each(|v| v.leaves_by_arms());
        self.scopes.pop();
        let frame = self.frames.pop().unwrap();
        let captures = |mode| listed.iter().any(|c| c.0 == mode);
        let ty = FnTy {
            pointer: false,
            mode: [Mode::Move, Mode::Mut].into_iter().find(|m| captures(*m)).unwrap_or(Mode::Read),
            params: params.iter().zip(&locals).map(|(p, l)| (p.mode, self.locals[*l].ty.clone())).collect(),
            ret,
            fails: frame.fails,
            needs: Some(frame.needs),
        };
        Ex { at, ty: Ty::Fn(Arc::new(ty)), kind: ExKind::Closure { captures: listed, params: locals, locals: (first, self.locals.len()), body } }
    }

    // ---- match

    /// `e` is the local `i`, which is moved.
    fn moved(&mut self, i: usize, e: Ex, at: Span) -> Ex {
        if !matches!(self.locals[i].origin, Origin::Ref { .. }) {
            return Ex { at, ty: e.ty.clone(), kind: ExKind::Move(Box::new(e)) };
        }
        let bad = self.bad("E0213", at, format!("`{}` is only lent here, so it cannot be moved", self.locals[i].name));
        self.owning(i);
        bad
    }

    /// Nobody has `e`, and `front`, which starts at `at`, is followed by a `move`.
    fn free_to_take(&mut self, at: Span, front: &str, e: &Ex) {
        let d = self.say("E0213", at, "`move` names a variable; this value is already free to take".into());
        d.fix(Fixer::Mechanical, "leave the `move` out", vec![Edit::up_to(at, e.at, front)]);
    }

    /// A reference that may be absent has one way in: `with`, which says what happens without it.
    fn present(&mut self, e: &Ex) {
        if e.ty.is("maybe") {
            self.say("E0114", e.at, "what this lends may be absent, so only `with` can open it".into()).hint("write `with x = … { … } else { … }`");
        }
    }

    /// `e else { … }`. A call that can fail is a `catch` whose error has no name. An `option` is a `match` of two arms.
    fn otherwise(&mut self, inner: &Expr, body: &ast::Block, want: Option<&Ty>, at: Span) -> Ex {
        let (wait, call) = awaited(inner);
        // Of an `option` it is the `match`, so `move x else { … }` takes `x` as `match move x` does.
        let (mode, inner) = match &inner.kind {
            ExprKind::Unary(UnOp::Move, taken) => (Mode::Move, &**taken),
            _ => (Mode::Read, inner),
        };
        let value = match self.marked(call, want, Marks { handled: true, wait, front: at }) {
            Some(mut value) if matches!(&value.kind, ExKind::Call { fails, .. } | ExKind::Nursery { fails, .. } if !fails.is_empty()) => {
                if !matches!(self.w.class(&value.ty), Class::View) && value.lends(self.w).is_none() {
                    self.own(&mut value, false);
                }
                let error = self.error_of(&value, None);
                let error = self.hidden(error, Origin::Owned { mutable: false }, at);
                let ty = if value.ty == Ty::Never { want.cloned().unwrap_or_else(unit) } else { value.ty.clone() };
                let body = self.block(body, Some(&beside(&ty)));
                let ty = if value.ty == Ty::Never { body.ty.clone() } else { ty };
                return self.chosen(Ex { at, ty, kind: ExKind::CatchBlock(Box::new(value), error, body) });
            }
            Some(value) => value,
            None => self.expr(inner, None),
        };
        if value.ty != Ty::Never && !peel(&value.ty).is("option") {
            return self.bad("E0120", inner.at, format!("`else` stands behind what gives an `option`, or a call that can fail, and this gives a `{}`", value.ty));
        }
        let mode = if mode == Mode::Move && value.fresh(self.w) {
            self.free_to_take(at, "", &value);
            Mode::Read
        } else {
            mode
        };
        // A word of the language, so no program has this name. It stands in the C, so it is one word.
        let held = Name { at: inner.at, text: "else".into() };
        let arm = |name: &str, parts, body| {
            let path = ast::Path { at: inner.at, parts: vec![name.into()] };
            ast::Arm { patterns: vec![ast::Pattern { at: inner.at, kind: PatternKind::Variant(path, parts) }], body: Stmt { at: inner.at, kind: StmtKind::Expr(body) } }
        };
        let arms = [
            arm("some", vec![ast::Pattern { at: inner.at, kind: PatternKind::Name(held.text.clone()) }], Expr { at: inner.at, kind: ExprKind::Name(held.text) }),
            arm("none", vec![], Expr { at: body.at, kind: ExprKind::Block(body.clone()) }),
        ];
        self.matched(mode, value, &arms, want, at)
    }

    fn matching(&mut self, mode: Mode, written: &Expr, arms: &[ast::Arm], want: Option<&Ty>, at: Span) -> Ex {
        let before = self.diags.len();
        let mut value = self.expr(written, None);
        let how = |p: &ast::Pattern| matches!(&p.kind, PatternKind::Variant(path, _) if ["ok", "err"].contains(&path.text().as_str()));
        let ends = arms.iter().flat_map(|a| &a.patterns).any(how);
        if let Some(d) = self.diags[before..].iter_mut().find(|d| d.code == "E0119" && d.at == value.at).filter(|_| ends) {
            d.fixes.clear();
            d.fix(Fixer::Mechanical, "put `catch` in front, which gives `ok(x)` or `err(e)` to match on", vec![Edit::before(written.at, "catch ")]);
            value.ty = Ty::Never;
        }
        if let ExprKind::Unary(UnOp::Try, call) = &written.kind && ends && value.ty != Ty::Never && !self.w.variants(&value.ty).iter().any(|v| ["ok", "err"].contains(&v.2.as_str())) {
            self.say("E0120", value.at, "`try` hands the failure on, so no `err(e)` is left to match on".into()).fix(Fixer::Mechanical, "write `catch` instead of `try`, which gives `ok(x)` or `err(e)`", vec![Edit::up_to(written.at, call.at, "catch ")]);
            value.ty = Ty::Never;
        }
        self.matched(mode, value, arms, want, at)
    }

    /// The arms of a `match`, for a value that is checked already.
    fn matched(&mut self, mode: Mode, mut value: Ex, arms: &[ast::Arm], want: Option<&Ty>, at: Span) -> Ex {
        self.present(&value);
        let fresh = value.fresh(self.w);
        if fresh && mode == Mode::Move {
            self.free_to_take(at, "match ", &value);
        }
        // Whoever only looks at a copy sees the same.
        let mode = if fresh && mode == Mode::Read && self.w.class(&value.ty) != Class::Copy { Mode::Move } else { mode };
        match mode {
            Mode::Read => {}
            Mode::Mut => {
                value = self.held_place(value);
                self.writable(&value);
            }
            Mode::Move => {
                if let ExKind::Local(i) = value.kind {
                    let (at, ty) = (value.at, value.ty.clone());
                    // Its parts keep their names, so that one mistake is one error.
                    value = Ex { ty, ..self.moved(i, value, at) };
                }
                self.own(&mut value, false);
            }
        }
        let origin = match mode {
            Mode::Read => Origin::Ref { mutable: false },
            Mode::Mut => Origin::Ref { mutable: true },
            Mode::Move => Origin::Owned { mutable: false },
        };
        let ty = peel(&value.ty).clone();
        let free = mode == Mode::Read && matches!(value.kind, ExKind::Local(i) if matches!(self.locals[i].origin, Origin::Owned { .. }));
        let mut hint = want.cloned();
        let mut out: Vec<hir::Arm> = Vec::new();
        // What a refused pattern was meant to cover is not known.
        let mut clear = ty != Ty::Never;
        for arm in arms {
            self.scopes.push(Vec::new());
            let (known, told) = (self.locals.len(), self.diags.len());
            let mut patterns = Vec::new();
            for (i, p) in arm.patterns.iter().enumerate() {
                let before = self.scopes.last().unwrap().len();
                patterns.push(self.pattern(p, &ty, origin, i > 0));
                if i > 0 && binds(&patterns[i]) != binds(&patterns[0]) || self.scopes.last().unwrap().len() != before && i > 0 {
                    self.say("E0109", p.at, "alternatives must bind the same names".into());
                }
            }
            clear &= !self.diags[told..].iter().any(Diag::refuses);
            if free {
                self.matched.extend(self.locals[known..].iter().map(|l| (l.at.start, value.at)));
            }
            let body = self.stmt_value(&arm.body, hint.as_ref());
            self.scopes.pop();
            hint = for_next(hint.as_ref(), &body.ty);
            out.push(hir::Arm { patterns, body });
        }
        if clear {
            let mut rows: Vec<Vec<&Pat>> = Vec::new();
            for (arm, src) in out.iter().zip(arms) {
                for (p, at) in arm.patterns.iter().zip(src.patterns.iter().map(|p| p.at)) {
                    if self.missing(&rows, std::slice::from_ref(&ty), Some(&[p])).is_none() {
                        self.say("E0112", at, "the arms above already cover this".into());
                    }
                    rows.push(vec![p]);
                }
            }
            if let Some(case) = self.missing(&rows, std::slice::from_ref(&ty), None) {
                let ends = |t: &&Ty| case[0].trim_end_matches(')').rsplit('(').next() == Some(&t.to_string());
                let inside = if let Ty::Named(_, all) = &ty { &all[..] } else { &[] };
                let why = std::iter::once(&ty).chain(inside).filter_map(|t| self.w.caseless(t)).find(ends).map(|t| match t {
                    Ty::Param(p) => format!("`{p}` may stand for any error, so only an arm `_` covers it"),
                    _ => format!("no pattern names the error `{t}`, which has no variants, so only an arm `_` covers it"),
                });
                let d = self.say("E0111", at, format!("this match does not cover `{}`", case[0]));
                why.map(|w| d.hint(w));
            }
        }
        let ty = out.iter().map(|a| &a.body.ty).find(|t| **t != Ty::Never).cloned().unwrap_or(Ty::Never);
        self.chosen(Ex { at, ty, kind: ExKind::Match { mode, value: Box::new(value), arms: out } })
    }

    fn pattern(&mut self, p: &Pattern, ty: &Ty, origin: Origin, again: bool) -> Pat {
        let ty = peel(ty);
        let wrong = |cx: &mut Self, what: &str| {
            if *ty != Ty::Never {
                cx.say("E0110", p.at, format!("{what} cannot match a `{ty}`"));
            }
            Pat::Any
        };
        match &p.kind {
            PatternKind::Any => Pat::Any,
            PatternKind::Int(n) => match int_range(ty) {
                Some(_) => {
                    self.int(*n, ty.clone(), p.at);
                    Pat::Int(*n)
                }
                None => wrong(self, "a number"),
            },
            PatternKind::Float => wrong(self, "a fraction"),
            PatternKind::Bool(b) if ty.is("bool") => Pat::Bool(*b),
            PatternKind::Bool(_) => wrong(self, "`true` or `false`"),
            PatternKind::Str(s) if ty.is("string") || ty.is("str") => Pat::Str(s.clone()),
            PatternKind::Str(_) => wrong(self, "text"),
            PatternKind::Name(n) => {
                if let Some((owner, i, _, tys)) = match self.variant_of(ty, None, n, p.at) {
                    Err(_) => return Pat::Any,
                    Ok(hit) => hit,
                } {
                    if !tys.is_empty() {
                        self.say("E0105", p.at, format!("`{n}` carries {} values: `{n}({})`", tys.len(), vec!["_"; tys.len()].join(", ")));
                        self.namesake(n, &Ty::named(&owner));
                    }
                    return Pat::Variant(owner, i, tys.iter().map(|_| Pat::Any).collect());
                }
                let constant = self.w.consts.contains_key(&whole(self.w.source.module(p.at), n));
                let owner = self.w.owners(n).find(|o| self.near(o.0, p.at)).map(|o| o.0.clone());
                let general = ["some", "none", "ok", "err"].contains(&n.as_str());
                let what = match &owner {
                    _ if constant => Some("a constant".to_string()),
                    Some(owner) => Some(format!("a variant of `{owner}` and not of `{ty}`")),
                    None => general.then(|| format!("not a variant of `{ty}`")),
                };
                if let Some(what) = what.filter(|_| *ty != Ty::Never) {
                    self.say("E0109", p.at, format!("`{n}` is {what}, and as a new name it would match everything")).hint("to name what is here, choose a name that nothing else has");
                }
                // One that was meant as a name is used as one further on.
                if general || constant {
                    return Pat::Any;
                }
                let known = self.scopes.last().unwrap().iter().find(|s| s.0 == *n).map(|s| s.1).filter(|_| again);
                if let Some(first) = known.map(|i| self.locals[i].ty.clone()).filter(|first| first != ty && ![first, ty].contains(&&Ty::Never)) {
                    self.say("E0110", p.at, format!("`{n}` is a `{first}` in the first alternative and a `{ty}` here")).hint("give each its own arm");
                }
                let local = known.unwrap_or_else(|| self.declare(&Name { at: p.at, text: n.clone() }, ty.clone(), origin));
                if origin == (Origin::Ref { mutable: false }) && self.w.copied(ty) { Pat::Copied(local) } else { Pat::Bind(local) }
            }
            PatternKind::Variant(path, parts) => {
                let hit = match path.parts.as_slice() {
                    [n] => self.variant_of(ty, None, n, p.at),
                    [of @ .., n] if *ty != Ty::Never => {
                        let of = of.join(".");
                        let of = self.w.whole(&of, p.at).unwrap_or(of);
                        self.enum_named(&of, n, p.at, true).and_then(|_| self.variant_of(ty, Some(&of), n, p.at))
                    }
                    _ => Ok(None),
                };
                let Ok(Some((owner, i, n, tys))) = hit else {
                    // The names inside are used further on.
                    parts.iter().for_each(|p| drop(self.pattern(p, &Ty::Never, origin, again)));
                    if let (Ok(_), true, Some(fields)) = (&hit, self.w.whole(&path.text(), p.at).is_some_and(|n| ty.is(&n)), self.w.fields(ty)) {
                        let names: Vec<String> = fields.into_iter().map(|f| f.0).collect();
                        let d = self.say("E0110", p.at, format!("a `{ty}` is a struct, and a pattern takes only variants apart"));
                        d.hint(format!("take it apart with `let {}({}) = …`", path.text(), names.join(", ")));
                        return Pat::Any;
                    }
                    if hit.is_ok() {
                        wrong(self, &format!("`{}`", path.text()));
                        if let [m, n] = path.parts.as_slice() && let Some(module) = self.module(m, p.at) && *ty != Ty::Never {
                            let at = Span { end: p.at.start + path.text().len(), ..p.at };
                            self.in_an_enum(&module, &Name { at, text: n.clone() }, at, Some(ty));
                        }
                    }
                    return Pat::Any;
                };
                if tys.len() != parts.len() {
                    self.say("E0105", p.at, format!("`{n}` carries {} values, and here are {}", tys.len(), parts.len()));
                    self.namesake(&n, &Ty::named(&owner));
                }
                let tys = tys.into_iter().chain(std::iter::repeat(Ty::Never));
                Pat::Variant(owner, i, parts.iter().zip(tys).map(|(p, t)| self.pattern(p, &t, origin, again)).collect())
            }
        }
    }

    /// The variant of `ty` that a pattern names, with the enum in front if there is one. An error was reported.
    fn variant_of(&mut self, ty: &Ty, of: Option<&str>, n: &str, at: Span) -> Result<Option<(String, usize, String, Vec<Ty>)>, Ex> {
        let mut hits: Vec<_> = self.w.variants(ty).into_iter().filter(|v| v.2 == n && of.is_none_or(|of| v.0 == of)).collect();
        if hits.len() > 1 {
            return Err(self.which(n, &hits.into_iter().map(|v| v.0).collect::<Vec<_>>(), at));
        }
        // Its values may be of another type there, and a pattern would take one for the other.
        let twin = ty.stands_open().filter(|_| hits.iter().any(|v| self.w.types.get(&v.0).is_some_and(|t| !t.generics.is_empty())));
        if let Some(p) = twin {
            return Err(self.bad("E0107", at, format!("`{p}` may stand for another `{}`, and this pattern would match that too", hits[0].0)));
        }
        Ok(hits.pop())
    }

    /// A case that no row covers, or `None`. With `only`, looks just inside that pattern.
    fn missing(&self, rows: &[Vec<&Pat>], tys: &[Ty], only: Option<&[&Pat]>) -> Option<Vec<String>> {
        let Some((ty, rest)) = tys.split_first() else { return rows.is_empty().then(Vec::new) };
        let ty = peel(ty);
        let ctors: Vec<(Pat, String, Vec<Ty>)> = if ty.is("bool") {
            [false, true].map(|b| (Pat::Bool(b), b.to_string(), vec![])).to_vec()
        } else {
            let all = self.w.variants(ty);
            let clash = |n: &str| all.iter().filter(|v| v.2 == n).count() > 1;
            let named = |o: &str, n: &str| if clash(n) { format!("{o}.{n}") } else { n.to_string() };
            // A type parameter, a struct or a number in a union has no case here, so only `_` covers it.
            let open = self.w.caseless(ty).map(|t| (Pat::Variant(String::new(), 0, vec![]), t.to_string(), vec![]));
            all.iter().map(|(o, i, n, tys)| (Pat::Variant(o.clone(), *i, vec![]), named(o, n), tys.clone())).chain(open).collect()
        };
        let head = only.map(|o| o[0]).filter(|p| !matches!(p, Pat::Any | Pat::Bind(_) | Pat::Copied(_)));
        // Cases that no row tells apart are one case. Going into them would never end for a type that holds itself.
        let ctors = if head.is_none() && rows.iter().all(|r| matches!(r[0], Pat::Any | Pat::Bind(_) | Pat::Copied(_))) { vec![] } else { ctors };
        // Numbers and text have no end of cases: a literal is one, and everything else is the other.
        let ctors = match head {
            Some(p) if ctors.is_empty() => vec![(p.clone(), String::new(), vec![])],
            Some(p) => ctors.into_iter().filter(|c| same_ctor(&c.0, p)).collect(),
            None => ctors,
        };
        if ctors.is_empty() {
            let open = rows.iter().filter(|r| matches!(r[0], Pat::Any | Pat::Bind(_) | Pat::Copied(_))).map(|r| r[1..].to_vec()).collect::<Vec<_>>();
            let mut found = self.missing(&open, rest, only.map(|o| &o[1..]))?;
            found.insert(0, "_".into());
            return Some(found);
        }
        let any = Pat::Any;
        ctors.iter().find_map(|(ctor, name, parts)| {
            let inside = |row: &[&'_ Pat]| -> Option<Vec<Pat>> {
                let mut out: Vec<Pat> = match row[0] {
                    Pat::Any | Pat::Bind(_) | Pat::Copied(_) => parts.iter().map(|_| any.clone()).collect(),
                    Pat::Variant(_, _, ps) if same_ctor(ctor, row[0]) => ps.clone(),
                    p if same_ctor(ctor, p) => vec![],
                    _ => return None,
                };
                out.resize(parts.len(), Pat::Any);
                out.extend(row[1..].iter().map(|p| (*p).clone()));
                Some(out)
            };
            let kept: Vec<Vec<Pat>> = rows.iter().filter_map(|r| inside(r)).collect();
            let kept: Vec<Vec<&Pat>> = kept.iter().map(|r| r.iter().collect()).collect();
            let only = only.and_then(inside);
            let only: Option<Vec<&Pat>> = only.as_ref().map(|o| o.iter().collect());
            let tys: Vec<Ty> = parts.iter().chain(rest).cloned().collect();
            let mut found = self.missing(&kept, &tys, only.as_deref())?;
            let tail = found.split_off(parts.len());
            let text = if found.is_empty() { name.clone() } else { format!("{name}({})", found.join(", ")) };
            Some([vec![text], tail].concat())
        })
    }
}

/// Whether a program can start here.
fn starts(sig: &Sig) -> bool {
    let args = Ty::Named("vec".into(), vec![Ty::named("string")]);
    let takes = sig.params.iter().all(|p| p.1 == Mode::Read && p.2 == args) && sig.params.len() < 2;
    takes && (sig.ret == unit() || int_range(&sig.ret).is_some()) && sig.lends.is_none() && sig.fails.is_empty() && sig.generics.is_empty()
}

fn same_ctor(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Variant(o, i, _), Pat::Variant(p, j, _)) => o == p && i == j,
        (Pat::Bool(x), Pat::Bool(y)) => x == y,
        (Pat::Int(x), Pat::Int(y)) => x == y,
        (Pat::Str(x), Pat::Str(y)) => x == y,
        _ => false,
    }
}

fn binds(p: &Pat) -> Vec<usize> {
    let mut out = match p {
        Pat::Bind(i) | Pat::Copied(i) => vec![*i],
        Pat::Variant(_, _, ps) => ps.iter().flat_map(binds).collect(),
        Pat::Any | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => vec![],
    };
    out.sort();
    out
}

/// The `e` in `Err(e)`, with the whole of it.
fn err_of(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::Call(f, args) if matches!(&f.kind, ExprKind::Name(n) if n == "Err") && args.len() == 1 => Some((e, &args[0].value)),
        _ => None,
    }
}

/// A literal has no type of its own until something asks for one.
fn loose(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Char(_) => true,
        ExprKind::Name(n) => n == "none",
        ExprKind::Unary(UnOp::Neg | UnOp::BitNot, e) => loose(e),
        ExprKind::Binary(BinOp::Shl | BinOp::Shr, a, _) => loose(a),
        ExprKind::Binary(op, a, b) => !matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or) && loose(a) && loose(b),
        _ => false,
    }
}

/// What a number that is written out is where nothing asks for another.
fn plain(e: &Expr) -> Option<Ty> {
    match &e.kind {
        ExprKind::Int(_) => Some(Ty::named("i64")),
        ExprKind::Float(_) => Some(Ty::named("f64")),
        ExprKind::Char(c) => Some(Ty::named(if *c < 128 { "u8" } else { "u32" })),
        ExprKind::Unary(UnOp::Neg | UnOp::BitNot, e) => plain(e),
        ExprKind::Binary(_, a, _) if loose(e) => plain(a),
        _ => None,
    }
}

/// When an argument is looked at, in this order. What comes later knows what the earlier ones decided.
#[derive(Clone, Copy, PartialEq)]
enum Turn {
    First,
    /// They have a type of their own where nothing else decides it.
    Literals,
    Closures,
    /// `none` and `[]` can only be told.
    Empty,
}

/// A box is read through.
pub fn peel(ty: &Ty) -> &Ty {
    match ty {
        Ty::Named(n, args) if n == "box" => peel(&args[0]),
        _ => ty,
    }
}

/// What several functions need together: `io` of one says `io.term` of another as well.
fn widest(needs: Vec<String>) -> Vec<String> {
    needs.iter().filter(|n| !needs.iter().any(|a| a != *n && covers(a, n))).cloned().collect()
}

/// What may stand beside a `ty` on another side of an `if`, a `match`, a `with` or a `catch`. Functions of one shape all go
/// together, whichever is written first, and `chosen` says what the whole is then.
/// Whether reading it a second time is the same: nothing is called, made or given away there.
fn read_again(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Char(_) | ExprKind::Name(_) => true,
        ExprKind::Field(of, _) => read_again(of),
        _ => false,
    }
}

fn beside(ty: &Ty) -> Ty {
    match ty {
        Ty::Fn(f) => Ty::Fn(Arc::new(FnTy { pointer: false, mode: Mode::Move, ..(**f).clone() })),
        Ty::Named(..) | Ty::Param(_) | Ty::Int(_) | Ty::Never => ty.clone(),
    }
}

/// What the next branch is told, after one that gave a `first`.
fn for_next(want: Option<&Ty>, first: &Ty) -> Option<Ty> {
    let known = want.filter(|w| !w.holds_never() || *first == Ty::Never).cloned();
    known.or_else(|| Some(beside(first)).filter(|t| *t != Ty::Never))
}

/// Whether two types are the same, as far as both are known.
fn agree(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Never, _) | (_, Ty::Never) => true,
        (Ty::Named(m, x), Ty::Named(n, y)) => m == n && x.len() == y.len() && x.iter().zip(y).all(|(x, y)| agree(x, y)),
        _ => a == b,
    }
}

/// Whether both are pointers to functions. One that does less than its place allows is stored there like any other.
fn pointers(got: &Ty, want: &Ty) -> bool {
    matches!((got, want), (Ty::Fn(got), Ty::Fn(want)) if got.pointer && want.pointer)
}

/// The type parameters of a function, as those that a call is to work out.
fn fresh(sig: &Sig) -> HashMap<String, Ty> {
    sig.generics.iter().map(|g| (g.name.text.clone(), Ty::Param(format!("${}", g.name.text)))).collect()
}

/// What is known of a type with open parts, which become `never`. It says which of its forms a literal takes, and nothing
/// more, so there is none where the whole type or a function in it is open.
fn outline(ty: &Ty) -> Option<Ty> {
    match ty {
        _ if !unsolved(ty) => Some(ty.clone()),
        Ty::Named(n, args) => Some(Ty::Named(n.clone(), args.iter().map(|a| outline(a).unwrap_or(Ty::Never)).collect())),
        Ty::Param(_) | Ty::Fn(_) | Ty::Int(_) | Ty::Never => None,
    }
}

fn unsolved(ty: &Ty) -> bool {
    match ty {
        Ty::Param(p) => p.starts_with('$'),
        Ty::Named(_, args) => args.iter().any(unsolved),
        Ty::Fn(f) => unsolved(&f.ret) || f.params.iter().any(|p| unsolved(&p.1)),
        Ty::Int(_) | Ty::Never => false,
    }
}

/// What an `impl` calls its own parameters is found by laying its method's types over the interface's. `None` when they
/// do not name each of them.
pub fn impl_types(declared: &Sig, types: &[Ty], mine: &Sig) -> Option<Vec<Ty>> {
    let map = declared.generics.iter().map(|g| g.name.text.clone()).zip(types.iter().cloned()).collect();
    let fresh = mine.generics.iter().map(|g| (g.name.text.clone(), Ty::Param(format!("${}", g.name.text)))).collect();
    let mut solved = HashMap::new();
    for (m, d) in mine.params.iter().zip(&declared.params) {
        solve(&m.2.with(&fresh), &d.2.with(&map), &mut solved, false);
    }
    mine.generics.iter().map(|g| solved.remove(&format!("${}", g.name.text))).collect()
}

/// Learns type parameters by laying the parameter's type over the argument's.
fn solve(param: &Ty, got: &Ty, map: &mut HashMap<String, Ty>, kept: bool) {
    match (param, got) {
        (_, Ty::Never) => {}
        (Ty::Param(p), _) if p.starts_with('$') => {
            // A view of text is learned as the text it views, since a view cannot be a type argument.
            // `kept` where the texts are those of a constant.
            let entry = map.entry(p.clone()).or_insert_with(|| if got.is("str") && !kept { Ty::named("string") } else { got.clone() });
            // Of several functions it does what any of them may do.
            if let (Ty::Fn(had), Ty::Fn(got)) = (&*entry, got) && (&had.params, &had.ret) == (&got.params, &got.ret) {
                let needs = had.needs.as_ref().zip(got.needs.as_ref()).map(|(a, b)| widest(a.iter().chain(b.iter().filter(|n| !a.contains(n))).cloned().collect()));
                let fails = had.fails.iter().chain(got.fails.iter().filter(|f| !had.fails.contains(f))).cloned().collect();
                *entry = Ty::Fn(Arc::new(FnTy { fails, needs, ..(**had).clone() }));
            }
        }
        (Ty::Named(p, a), _) if p == "map.view" => solve(&a[0], got, map, kept),
        (Ty::Named(p, a), Ty::Named(g, b)) if p == g || (p == "slice" && (g == "vec" || g == "array")) => a.iter().zip(b).for_each(|(x, y)| solve(x, y, map, kept)),
        (_, Ty::Named(g, b)) if g == "box" => solve(param, &b[0], map, kept),
        (Ty::Fn(p), Ty::Fn(g)) => {
            p.params.iter().zip(&g.params).for_each(|(x, y)| solve(&x.1, &y.1, map, kept));
            solve(&p.ret, &g.ret, map, kept);
        }
        _ => {}
    }
}

/// Whether an extern takes a function at place `i`.
fn gives_to_c(sig: &Sig, i: usize) -> bool {
    sig.kind == FnKind::C && matches!(sig.params.get(i), Some((_, _, Ty::Fn(_))))
}

fn makes_hook(make: &Make, name: &str) -> bool {
    matches!(make, Make::Fn(module) if module == "hook") && name == "new"
}

/// Whether `e` is a name, which may have a module in front.
fn named(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(_)) || matches!(&e.kind, ExprKind::Field(module, _) if matches!(module.kind, ExprKind::Name(_)))
}

/// What a function needs that is stored under a type without `needs`.
const OPEN: &str = "what its type leaves open";

/// An effect as a message names it. `OPEN` is none that anybody could write.
fn quoted(effect: &str) -> String {
    match effect {
        OPEN => effect.into(),
        VOUCHED | THREADS => "C that a package answers for".into(),
        _ => format!("`{effect}`"),
    }
}

/// `vec[i64]` between call brackets parses as an expression first.
fn expr_type(e: &Expr) -> Option<Type> {
    let kind = match &e.kind {
        ExprKind::Int(n) => TypeKind::Int(*n),
        ExprKind::Name(n) => TypeKind::Path(vec![n.clone()], vec![]),
        // One of a module, such as `clock.duration`.
        ExprKind::Field(module, name) if matches!(module.kind, ExprKind::Name(_)) => {
            let TypeKind::Path(module, _) = expr_type(module)?.kind else { return None };
            TypeKind::Path([module, vec![name.text.clone()]].concat(), vec![])
        }
        ExprKind::Index(base, items) => {
            let TypeKind::Path(name, _) = expr_type(base)?.kind else { return None };
            let args: Option<Vec<Type>> = items.iter().map(|b| match b {
                Bracket::Type(t) => Some(t.clone()),
                Bracket::Expr(e) => expr_type(e),
                Bracket::From(_) => None,
            }).collect();
            TypeKind::Path(name, args?)
        }
        _ => return None,
    };
    Some(Type { at: e.at, kind })
}
