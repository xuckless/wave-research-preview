//! What a signature leaves out: where a function may trap, which checks Clang left in it, what it costs in stack, how wide
//! its loops run, and through whom it uses each effect.
//!
//! The source says what might trap. Then the function is compiled with a number of its own for each check, and what is
//! gone from Clang's result cannot happen.

use crate::system;
use crate::ast::{BinOp, FnKind, Mode, Span, Wait};
use crate::check::{self, impl_types, peel};
use crate::defs::{self, Def};
use crate::emit::{self, Emitted, Root};
use crate::hir::{Callee, Ex, ExKind, Func, Local, Program, St, StKind};
use crate::json::{Json, list, map, text};
use crate::report::anchor;
use crate::source::{Source, apart};
use crate::types::{Class, Ty, World, bind_args, covers, impl_module, int_range, is_float, vouched};
use std::collections::{HashMap, HashSet};

/// Every kind of trap that a check can end in, in the order they are listed.
const TRAPS: &[&str] = &["overflow", "division", "shift", "conversion", "index", "length", "stale", "overlap", "assertion", "contract", "deadlock", "cleanup"];

/// How a library function traps, where its row in the C backend passes on a place. Fractions do not overflow.
const LIBRARY: &[(&str, &str, &str)] = &[
    ("core", "abs", "overflow"),
    ("core", "ms", "overflow"),
    ("core", "mb", "overflow"),
    ("isolate", "run", "length"),
    ("core", "sec", "overflow"),
    ("string", "from_c", "length"),
    ("vec", "pop", "length"),
    ("vec", "with_room", "length"),
    ("vec", "insert_at", "index"),
    ("vec", "remove_at", "index"),
    ("slice", "swap", "index"),
    ("slice", "lift", "index"),
    ("slice", "pull", "index"),
    ("slice", "sum", "overflow"),
    ("slice", "dot", "length"),
    ("slice", "dot", "overflow"),
    ("slice", "pair", "index"),
    ("slice", "split", "index"),
    ("slice", "chunks", "length"),
    ("str", "split", "length"),
    ("str", "replace_all", "length"),
    ("buf", "new", "length"),
    ("buf", "push", "length"),
    ("buf", "pop", "length"),
    ("buf", "swap", "index"),
    ("buf", "pair", "index"),
    ("ringbuf", "new", "length"),
    ("ringbuf", "push_back", "length"),
    ("ringbuf", "push_front", "length"),
    ("ringbuf", "pop_back", "length"),
    ("ringbuf", "pop_front", "length"),
    ("store", "add", "length"),
    ("pool", "add", "length"),
    ("pool", "remove", "stale"),
    ("pool", "pair", "stale"),
    ("env", "pretend", "conversion"),
    ("clock", "pretend", "conversion"),
    ("simd", "load", "index"),
    ("rand", "range", "length"),
    ("rand", "secret_range", "length"),
    ("rand", "secret_bytes", "length"),
    // In cleanup it may be what takes more than five seconds.
    ("clock", "sleep", "cleanup"),
    ("net", "listen", "cleanup"),
    ("net", "connect", "cleanup"),
    ("net", "accept", "cleanup"),
    ("net", "read", "length"),
    ("net", "read", "cleanup"),
    ("net", "read_all", "length"),
    ("net", "read_all", "cleanup"),
    ("net", "write", "cleanup"),
    ("term", "read", "length"),
    ("fs", "read", "length"),
    ("fs", "read_at", "length"),
    ("net", "finish", "cleanup"),
    ("proc", "run", "length"),
    ("proc", "run", "cleanup"),
    ("proc", "start", "length"),
    ("proc", "start", "cleanup"),
    ("proc", "read", "cleanup"),
    ("proc", "wait", "cleanup"),
    ("proc", "stop", "cleanup"),
    ("proc", "asked", "cleanup"),
    ("proc", "pretend", "length"),
    ("signal", "wait", "deadlock"),
    ("atomic", "add", "overflow"),
    ("channel", "new", "length"),
    ("channel", "reserve", "deadlock"),
    ("channel", "send", "deadlock"),
    ("channel", "recv", "deadlock"),
    ("channel", "drain", "deadlock"),
];

/// From where on the frame of a function that waits gets a warning.
const LARGE: i64 = 4096;

/// The second run of Clang only turns its own result into machine code, and says how large each frame is.
const MACHINE: &[&str] = &["-x", "ir", "-", "-O3", "-Xclang", "-disable-llvm-passes", "-S", "-o", "/dev/null", "-Rpass-analysis=prologepilog"];
const REMARKS: &[&str] = &["-S", "-emit-llvm", "-o", "-", "-Rpass=loop-(vectorize|idiom)", "-Rpass-missed=loop-vectorize", "-Rpass-analysis=loop-vectorize"];

/// The facts about `name`, or why there are none.
pub fn facts(w: &World, p: &Program, defs: &[Def], name: &str) -> Result<Json, String> {
    let (def, src) = (defs::named(defs, name)?, &w.source.text);
    let function = p.fns.iter().find(|f| defs::around(defs, f.at).is_some_and(|d| d.name == name));
    let own = &w.source.full(def);
    let found = match function {
        Some(f) => of_function(w, p, defs, def, f),
        None if w.types.contains_key(own) => of_type(w, p, defs, own),
        None => return Err(format!("`{name}` is neither a function with a body nor a type")),
    };
    let head = [("schema", Json::Int(1)), ("def", text(name)), ("hash", text(defs::hash(def.source(src))))];
    Ok(Json::Map(head.into_iter().chain(found).map(|(k, v)| (k.to_string(), v)).collect()))
}

/// The functions that a value which must be used up can be given to.
fn of_type(w: &World, p: &Program, defs: &[Def], name: &str) -> Vec<(&'static str, Json)> {
    let ty = Ty::Named(name.into(), w.types[name].generics.iter().map(|g| Ty::Param(g.name.text.clone())).collect());
    let linear = w.class(&ty) == Class::Linear;
    let takes = |f: &&Func| linear && f.sig.params.iter().any(|(_, mode, ty)| *mode == Mode::Move && mentions(ty, name));
    vec![("linear", Json::Bool(linear)), ("consumers", list(p.fns.iter().filter(takes).map(|f| text(name_at(defs, f)))))]
}

fn mentions(ty: &Ty, name: &str) -> bool {
    let mut names = Vec::new();
    ty.names(&mut names);
    names.iter().any(|n| n == name)
}

fn name_at<'a>(defs: &'a [Def], f: &Func) -> &'a str {
    &defs::around(defs, f.at).expect("a function is a definition").name
}

/// A place that may trap.
struct Site {
    trap: &'static str,
    at: Span,
}

fn of_function(w: &World, p: &Program, defs: &[Def], def: &Def, f: &Func) -> Vec<(&'static str, Json)> {
    let steps = reached(w, p, f);
    let measured = measure(w, p, f);
    let left = |s: &Site| measured.as_ref().map_or(true, |m| m.places.contains(&emit::place(s.at)));
    let sites: Vec<Vec<Site>> = steps.iter().map(|s| sites(w, p, s.f).into_iter().filter(left).collect()).collect();
    let path = |i: usize, last: Option<&str>| list(way(&steps, i).iter().map(|f| name_at(defs, f)).chain(last).map(text));
    let first_use = |effect: &str| first_use(&steps, effect);

    fn of_c(e: &str) -> &str {
        if vouched(e) { "ffi" } else { e }
    }
    let effects = f.sig.needs.iter().map(|e| {
        let used = first_use(of_c(e));
        let by = used.as_ref().filter(|_| vouched(e)).map(|(i, _)| ("vouched_by", text(w.source.project.packages[w.source.part(steps[*i].f.at).unwrap().package].name.as_str())));
        Json::Map([("effect", text(of_c(e))), ("path", used.map_or(Json::Null, |(i, last)| path(i, last)))].into_iter().chain(by).map(|(k, v)| (k.to_string(), v)).collect())
    });
    let mut traps: Vec<(String, Json)> = Vec::new();
    for trap in TRAPS {
        let hit = sites.iter().position(|s| s.iter().any(|s| s.trap == *trap));
        traps.extend(hit.map(|i| (trap.to_string(), path(i, None))));
    }
    traps.extend(first_use("alloc").map(|(i, last)| ("memory".into(), path(i, last))));
    let endless = steps.iter().position(|s| returns_to(&steps, s.f));
    traps.extend(endless.map(|i| ("stack".into(), path(i, None))));
    for (i, s) in steps.iter().enumerate() {
        for u in &s.unknown {
            let trap = format!("in {u}");
            if !traps.iter().any(|t| t.0 == trap) {
                traps.push((trap, path(i, None)));
            }
        }
    }

    let stack = match (&measured, steps.iter().find_map(|s| s.unknown.first()), endless) {
        (Err(why), ..) => Err(why.clone()),
        (_, _, Some(i)) => Err(format!("`{}` calls itself", steps[i].f.name)),
        (_, Some(u), None) => Err(format!("nothing is known of the stack under {u}")),
        (Ok(m), None, None) => m.stack.clone(),
    };
    let size = |bytes: Result<u64, String>| match bytes {
        Ok(n) => map([("bytes", Json::Int(n as i64))]),
        Err(why) => map([("why", text(why))]),
    };
    vec![
        ("effects", list(effects)),
        ("traps", list(traps.into_iter().map(|(trap, path)| map([("trap", text(trap)), ("path", path)])))),
        ("checks", checks(&w.source, defs, def, &sites[0])),
        ("frame", size(measured.as_ref().map_err(String::clone).and_then(|m| m.frame.clone()))),
        ("stack", size(stack)),
        ("task", measured.as_ref().ok().and_then(|m| m.task).map_or(Json::Null, |(bytes, states)| {
            let large = format!("a frame above {LARGE} bytes: a value that need not live across a wait can go into a function of its own, or into a `box`");
            let warning = (bytes > LARGE).then(|| ("warning", text(large)));
            Json::Map([("bytes", Json::Int(bytes)), ("states", Json::Int(states))].into_iter().chain(warning).map(|(k, v)| (k.to_string(), v)).collect())
        })),
        ("loops", loops(&w.source, def, f, &measured)),
        ("drops", drops(w, p, def, f)),
    ]
}

/// The checks that are left in the body. The same text with the same trap is one entry.
fn checks(source: &Source, defs: &[Def], def: &Def, sites: &[Site]) -> Json {
    let mut checks: Vec<(&str, &str, &str, Vec<Json>)> = Vec::new();
    for s in sites {
        // A type's invariant stands outside this definition.
        let home = defs::around(defs, s.at).unwrap_or(def);
        let (quoted, nth) = anchor(source, Some(home), s.at);
        let nth = Json::Int(nth as i64);
        match checks.iter_mut().find(|c| (c.0, c.1, c.2) == (s.trap, home.name.as_str(), quoted)) {
            Some(c) if c.3.contains(&nth) => {}
            Some(c) => c.3.push(nth),
            None => checks.push((s.trap, &home.name, quoted, vec![nth])),
        }
    }
    list(checks.into_iter().map(|(trap, home, quoted, nth)| {
        let mut entry = vec![("trap".to_string(), text(trap)), ("text".into(), text(quoted)), ("nth".into(), Json::List(nth))];
        if home != def.name {
            entry.insert(1, ("def".into(), text(home)));
        }
        Json::Map(entry)
    }))
}

/// What an arm drops because another one gave it away. Nothing in the text says so.
fn drops(w: &World, p: &Program, def: &Def, f: &Func) -> Json {
    let costs = |i: &usize| w.class_in(&f.locals[*i].ty, &f.sig.generics) != Class::Copy;
    list(f.body.exprs().into_iter().flat_map(|e| {
        let (quoted, nth) = anchor(&w.source, Some(def), e.at);
        // Arms count from 1, as the reader does.
        (1..=e.arms()).flat_map(move |arm| {
            let dropped = p.let_go(e.at, arm - 1).iter().flat_map(St::takes).filter(costs);
            dropped.map(move |i| map([("name", text(f.locals[i].name.as_str())), ("text", text(quoted)), ("nth", Json::Int(nth as i64)), ("arm", Json::Int(arm as i64))])).collect::<Vec<_>>()
        }).collect::<Vec<_>>()
    }))
}

fn loops(source: &Source, def: &Def, f: &Func, measured: &Result<Measured, String>) -> Json {
    let mut loops: Vec<(Span, Span, Option<String>, Vec<(&str, Json)>)> = Vec::new();
    for s in f.body.statements() {
        match &s.kind {
            // Its own statement speaks for it.
            StKind::For { turns: Some(_), .. } => {}
            StKind::For { seq, .. } => loops.push((s.at, seq.at, seq.opens().map(|o| o.name.clone()), vec![])),
            StKind::Par { seq, item } | StKind::AwaitPar { seq, run: item, .. } => loops.push((s.at, seq.at, None, on_cores(item))),
            StKind::While(cond, _) => loops.push((s.at, cond.at, None, vec![])),
            StKind::Let(..) | StKind::Destructure(..) | StKind::Assign(..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::Yield(_) => {}
        }
    }
    loops.sort_by_key(|l| l.0.start);
    list(loops.into_iter().map(|(at, over, opened, more)| {
        let (quoted, nth) = anchor(source, Some(def), at);
        let width = match (measured, opened) {
            (_, Some(name)) => Err(format!("`{name}` runs it, in loops of its own")),
            (Err(why), None) => Err(why.clone()),
            (Ok(m), None) => m.width(over),
        };
        let width = width.map_or_else(|why| ("why", text(why)), |n| ("width", Json::Int(n)));
        Json::Map([("text", text(quoted)), ("nth", Json::Int(nth as i64)), width].into_iter().chain(more).map(|(k, v)| (k.to_string(), v)).collect())
    }))
}

/// What there is to say of a loop whose items run on every core.
fn on_cores(item: &Ex) -> Vec<(&'static str, Json)> {
    let mut near = false;
    item.walk(&mut |x| near |= matches!(peel(&x.ty), Ty::Named(n, of) if ["vec", "slice", "array", "buf"].contains(&n.as_str()) && of[0].is("atomic")));
    let warning = near.then(|| ("warning", text("these atomics lie side by side, so cores that use neighbours wait for each other: make it a list of `atomic.padded[atomic[…]]`")));
    [("cores", Json::Bool(true))].into_iter().chain(warning).collect()
}

// ---- what a call may reach

/// A function that a call may reach, with what its type parameters stand for there.
struct Step<'a> {
    f: &'a Func,
    types: HashMap<String, Ty>,
    /// Whom it was first reached from.
    from: Option<usize>,
    calls: Vec<&'a Func>,
    /// Each effect it uses by itself, and the library function that needs it, if one does.
    uses: Vec<(String, Option<String>)>,
    /// What it calls that only its callers or a running program know.
    unknown: Vec<String>,
}

/// `f` and everything it may call, nearest first.
fn reached<'a>(w: &'a World, p: &'a Program, f: &'a Func) -> Vec<Step<'a>> {
    let step = |f, types, from| Step { f, types, from, calls: vec![], uses: vec![], unknown: vec![] };
    let mut steps = vec![step(f, HashMap::new(), None)];
    let mut i = 0;
    while i < steps.len() {
        let mut found: Vec<(&Func, HashMap<String, Ty>)> = Vec::new();
        if steps[i].f.sig.kind == FnKind::C {
            // What it claims to need is all that is known.
            let s = &mut steps[i];
            s.unknown.push(format!("the C function `{}`", s.f.name));
            s.uses.extend(s.f.sig.needs.iter().map(|n| (n.clone(), None)));
        }
        if steps[i].f.body.statements().iter().any(|s| matches!(s.kind, StKind::Par { .. } | StKind::AwaitPar { .. })) {
            steps[i].uses.push(("par".into(), None));
        }
        for (x, locals) in exprs(w, p, steps[i].f) {
            let s = &mut steps[i];
            let mut alloc = || s.uses.push(("alloc".into(), None));
            match &x.kind {
                ExKind::Join(parts) => {
                    alloc();
                    for own in parts.iter().flat_map(|p| w.shown(&p.ty.with(&s.types))) {
                        match &own {
                            Ty::Named(name, _) => found.extend(function(p, &impl_module("show", name), "show").and_then(|f| Some((f, bind_args(&f.sig.generics, &impl_types(&w.interfaces["show"][0], std::slice::from_ref(&own), &f.sig)?))))),
                            _ => s.unknown.push(format!("how a `{own}` is shown")),
                        }
                    }
                }
                ExKind::Box(_) | ExKind::Dyn(_) | ExKind::Spawn { wait: Wait::No, .. } => alloc(),
                ExKind::Copy(e) if !w.copies_at_once(&e.ty) => alloc(),
                ExKind::Array(parts) if x.ty.is("vec") && !parts.is_empty() => alloc(),
                ExKind::FnName(name) => found.extend(function(p, apart(name).0, apart(name).1).map(|f| (f, HashMap::new()))),
                // Its calls are done by now, but it may hold functions.
                ExKind::Const(name) => p.consts.iter().find(|c| c.0 == *name).unwrap().2.walk(&mut |x| if let ExKind::FnName(name) = &x.kind {
                    found.extend(function(p, apart(name).0, apart(name).1).map(|f| (f, HashMap::new())));
                }),
                // Whether it is called here or handed on, only the caller knows what it does. Further down it was seen
                // where it was written.
                ExKind::Local(n) if i == 0 && matches!(&x.ty, Ty::Fn(t) if !t.pointer) && *n < s.f.sig.params.len() => {
                    let name = &locals[*n].name;
                    s.uses.push((name.clone(), None));
                    s.unknown.push(format!("`{name}`"));
                }
                ExKind::Lock(_) => s.uses.push(("lock".into(), None)),
                ExKind::Call { callee, types, wait, heap, .. } => {
                    if *wait == Wait::Boxed || *heap {
                        alloc();
                    }
                    let types: Vec<Ty> = types.iter().map(|t| t.with(&s.types)).collect();
                    match callee {
                        Callee::Fn(module, name, sig) => match function(p, module, name) {
                            Some(f) => found.push((f, bind_args(&f.sig.generics, &types))),
                            None => {
                                let shown = format!("{module}.{name}");
                                s.uses.extend(sig.own_needs().map(|n| (n.clone(), Some(shown.clone()))));
                            }
                        },
                        Callee::Method(interface, name, sig) => match types.last() {
                            Some(Ty::Named(own, _)) if own != "dyn" => {
                                found.extend(function(p, &impl_module(interface, own), name).and_then(|f| Some((f, bind_args(&f.sig.generics, &impl_types(sig, &types, &f.sig)?)))));
                            }
                            Some(Ty::Param(own)) => {
                                s.uses.push((format!("{own}.{name}"), None));
                                s.unknown.push(format!("`{own}.{name}`"));
                            }
                            _ => {
                                s.uses.extend(sig.own_needs().map(|n| (n.clone(), Some(format!("{interface}.{name}")))));
                                s.unknown.push(format!("`{name}` of a `dyn[{interface}]`"));
                            }
                        },
                        Callee::Value(held) => {
                            let ExKind::Local(n) = held.moved().kind else { unreachable!("only a named function is called") };
                            let (Ty::Fn(t), name) = (&held.ty, &locals[n].name) else { continue };
                            s.uses.extend(t.needs.iter().flatten().map(|n| (n.clone(), Some(name.clone()))));
                            if t.pointer {
                                s.unknown.push(format!("`{name}`, a `fnptr`"));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for (f, types) in found {
            steps[i].calls.push(f);
            let known = steps.iter().any(|s| std::ptr::eq(s.f, f) && s.types == types);
            if !known {
                steps.push(step(f, types, Some(i)));
            }
        }
        i += 1;
    }
    steps
}

/// The first step that uses `effect` by itself, and the library function that needs it.
fn first_use<'s>(steps: &'s [Step], effect: &str) -> Option<(usize, Option<&'s str>)> {
    steps.iter().enumerate().find_map(|(i, s)| Some((i, s.uses.iter().find(|u| covers(effect, &u.0))?.1.as_deref())))
}

/// The calls that lead to step `i`.
fn way<'a>(steps: &[Step<'a>], i: usize) -> Vec<&'a Func> {
    let mut out: Vec<&Func> = std::iter::successors(Some(i), |i| steps[*i].from).map(|i| steps[i].f).collect();
    out.reverse();
    out
}

/// Through whom `f` uses `effect`: the functions of the program from `f` on, and that of the library. Only `f` where it does
/// not use what it asks for.
pub fn path_to<'a>(w: &'a World, p: &'a Program, f: &'a Func, effect: &str) -> (Vec<&'a Func>, Option<String>) {
    let steps = reached(w, p, f);
    first_use(&steps, effect).map_or((vec![f], None), |(i, last)| (way(&steps, i), last.map(String::from)))
}

/// The calls that lead from `f` to each function of C that it may call.
pub fn ways_to_c<'a>(w: &'a World, p: &'a Program, f: &'a Func) -> Vec<Vec<&'a Func>> {
    let steps = reached(w, p, f);
    steps.iter().enumerate().filter(|(_, s)| s.f.sig.kind == FnKind::C).map(|(i, _)| way(&steps, i)).collect()
}

/// Whether calling `f` may lead back to it.
fn returns_to(steps: &[Step], f: &Func) -> bool {
    let (mut todo, mut seen): (Vec<&Func>, Vec<&Func>) = (vec![f], vec![]);
    while let Some(next) = todo.pop() {
        for call in steps.iter().filter(|s| std::ptr::eq(s.f, next)).flat_map(|s| &s.calls) {
            if std::ptr::eq(*call, f) {
                return true;
            }
            if !seen.iter().any(|s| std::ptr::eq(*s, *call)) {
                seen.push(call);
                todo.push(call);
            }
        }
    }
    false
}

/// What a call of an export may come to.
#[derive(Clone, Copy, PartialEq)]
pub enum Uses {
    /// A check that may fail, or memory, a stack or whatever tasks need that may run out.
    Traps,
    /// Calls without a known end, among them those of C, which may call an export again.
    Stack,
    /// The runtime of tasks.
    Tasks,
    /// Several threads that have tasks.
    AwaitPar,
    Children,
}

/// What a call of `f` may use. Where it goes through a value, that may be anything in the program.
pub fn uses(w: &World, p: &Program, f: &Func) -> Vec<Uses> {
    let steps = reached(w, p, f);
    // C says of itself what it is. It may come back through an export, which counts its calls anew, but has less stack.
    let hidden = steps.iter().any(|s| s.f.sig.kind != FnKind::C && !s.unknown.is_empty());
    let fns: Vec<&Func> = if hidden { p.fns.iter().collect() } else { steps.iter().map(|s| s.f).collect() };
    let calls = |f: &Func, is: &dyn Fn(&Ex) -> bool| f.body.exprs().into_iter().any(is);
    let child = |e: &Ex| matches!(&e.kind, ExKind::Call { callee: Callee::Fn(module, ..), .. } if module == "proc");
    let stack = hidden || steps.iter().any(|s| s.f.sig.kind == FnKind::C || returns_to(&steps, s.f));
    let tasks = fns.iter().any(|f| check::on_tasks(w, &f.locals, &f.body) || p.tasks && calls(f, &check::goes_out));
    let traps = stack || tasks || steps.iter().any(|s| !s.unknown.is_empty() || s.uses.iter().any(|u| u.0 == "alloc")) || fns.iter().any(|f| !sites(w, p, f).is_empty() || f.locals.iter().map(|l| &l.ty).chain([&f.sig.ret]).any(|ty| w.nests(ty)));
    let found = [
        (Uses::Traps, traps),
        (Uses::Stack, stack),
        (Uses::Tasks, tasks),
        (Uses::AwaitPar, fns.iter().any(|f| f.body.statements().iter().any(|s| matches!(s.kind, StKind::AwaitPar { .. })))),
        (Uses::Children, fns.iter().any(|f| calls(f, &child))),
    ];
    found.into_iter().filter(|u| u.1).map(|u| u.0).collect()
}

fn function<'a>(p: &'a Program, module: &str, name: &str) -> Option<&'a Func> {
    p.fns.iter().find(|f| f.module == module && f.name == name)
}

/// What a release build checks around the body of `f`: its plain clauses, and the invariants of what it hands back. Each
/// comes with the locals it speaks of.
fn clauses<'a>(w: &World, p: &'a Program, f: &'a Func) -> Vec<(&'a Ex, &'a [Local])> {
    let handed = f.sig.params.iter().filter(|p| p.1 == Mode::Mut).map(|p| &p.2).chain([&f.sig.ret]);
    let checked: Vec<Ty> = handed.flat_map(|ty| f.guarded(w, p, ty, false)).collect();
    let kept = |i: &&(String, Vec<Local>, Ex)| checked.iter().any(|ty| ty.is(&i.0));
    let own = f.requires.iter().chain(&f.ensures).map(|c| (c, &f.locals[..]));
    own.chain(p.invariants.iter().filter(kept).map(|i| (&i.2, &i.1[..]))).collect()
}

/// Every expression that a call of `f` runs in a release build, with the locals it speaks of.
fn exprs<'a>(w: &World, p: &'a Program, f: &'a Func) -> Vec<(&'a Ex, &'a [Local])> {
    let mut out: Vec<_> = f.body.exprs().into_iter().map(|x| (x, &f.locals[..])).collect();
    clauses(w, p, f).into_iter().for_each(|(c, locals)| c.walk(&mut |x| out.push((x, locals))));
    out
}

// ---- what may trap

/// The checks that `f` makes itself.
fn sites(w: &World, p: &Program, f: &Func) -> Vec<Site> {
    let mut out: Vec<Site> = clauses(w, p, f).into_iter().map(|c| Site { trap: "contract", at: c.0.at }).collect();
    // C may give back null where the signature says that it does not.
    out.extend((f.sig.kind == FnKind::C && (f.sig.ret.is("cptr") || f.sig.params.iter().any(|p| p.1 == Mode::Mut && p.2.is("option") && w.class(&p.2) == Class::Linear))).then_some(Site { trap: "contract", at: f.at }));
    let all: Vec<&Ex> = exprs(w, p, f).into_iter().map(|x| x.0).collect();
    // `with x = p[h] else { … }` asks first.
    let asked: Vec<&Ex> = all.iter().filter_map(|x| match &x.kind {
        ExKind::With { value, other: Some(_), .. } if matches!(value.kind, ExKind::Index(..)) => Some(&**value),
        _ => None,
    }).collect();
    out.extend(all.iter().filter(|x| !asked.iter().any(|a| std::ptr::eq(*a, **x))).flat_map(|x| traps(w, x)));
    for s in f.body.statements() {
        let trap = match &s.kind {
            StKind::Assign(Some(op), place, _) => arithmetic(*op, &place.ty),
            StKind::Assert(_) | StKind::Failed(_) => Some("assertion"),
            StKind::Let(..) | StKind::Destructure(..) | StKind::Assign(None, ..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::Yield(_) => None,
        };
        out.extend(trap.map(|trap| Site { trap, at: s.at }));
    }
    out.sort_by_key(|s| s.at.start);
    out
}

/// How this expression itself may trap, apart from its parts, and where C says it did.
fn traps(w: &World, x: &Ex) -> Vec<Site> {
    let one = match &x.kind {
        // By a number that is written down, and is neither 0 nor -1.
        ExKind::Binary(BinOp::Div | BinOp::Rem, _, by) if matches!(by.kind, ExKind::Int(1..)) => None,
        ExKind::Binary(op, ..) => arithmetic(*op, &x.ty),
        ExKind::Neg(_) => arithmetic(BinOp::Sub, &x.ty),
        ExKind::Convert(e) => {
            let fits = match (int_range(peel(&e.ty)), int_range(&x.ty)) {
                (Some((lo, hi)), Some((least, most))) => lo >= least && hi <= most,
                _ => is_float(&x.ty),
            };
            (!fits).then_some("conversion")
        }
        ExKind::Index(base, _) => Some(if peel(&base.ty).is("pool") { "stale" } else { "index" }),
        ExKind::With { value, other: None, .. } if matches!(&value.ty, Ty::Named(n, of) if n == "slice.two" && w.class(&of[0]) != Class::View) => return vec![Site { trap: "overlap", at: value.at }],
        ExKind::Call { callee: Callee::Fn(module, name, _), types, .. } if emit::library_traps(module, name, types.first()) => {
            let kinds: Vec<&str> = LIBRARY.iter().filter(|l| (l.0, l.1) == (module, name)).map(|l| l.2).collect();
            assert!(!kinds.is_empty(), "`{module}.{name}` traps, and nothing says how");
            return kinds.into_iter().filter(|k| *k != "overflow" || !is_float(&x.ty)).map(|trap| Site { trap, at: x.at }).collect();
        }
        ExKind::Call { callee: Callee::Fn(_, _, sig), args, .. } if sig.kind == FnKind::C => {
            // Text with a zero inside is refused.
            let texts = args.iter().zip(&sig.params).filter(|(_, p)| p.2.absent_view().unwrap_or(&p.2).is("cstr"));
            return texts.map(|((_, a), _)| Site { trap: "conversion", at: a.at }).collect();
        }
        // It waits for its tasks, and says when their cleanup takes too long.
        ExKind::Nursery { .. } => return ["deadlock", "cleanup"].map(|trap| Site { trap, at: x.at }).into(),
        ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Join(_) | ExKind::Lock(_) | ExKind::Local(_)
        | ExKind::Const(_) | ExKind::FnName(_) | ExKind::Field(..) | ExKind::Range(..) | ExKind::Call { .. } | ExKind::Struct(_) | ExKind::Variant(..)
        | ExKind::SomeRef(_) | ExKind::NoRef | ExKind::Array(_) | ExKind::Not(_) | ExKind::BitNot(_) | ExKind::Truncate(_) | ExKind::Box(_)
        | ExKind::Dyn(_) | ExKind::Copy(_) | ExKind::Move(_) | ExKind::Old(_) | ExKind::MutRef(_) | ExKind::Try(_) | ExKind::CatchResult(_)
        | ExKind::CatchBlock(..) | ExKind::Block(_) | ExKind::If(..) | ExKind::With { .. } | ExKind::Match { .. } | ExKind::Quant { .. }
        | ExKind::Closure { .. } | ExKind::Spawn { .. } | ExKind::Return(_) | ExKind::Fail(_) | ExKind::Break | ExKind::Continue => None,
    };
    one.map(|trap| Site { trap, at: x.at }).into_iter().collect()
}

fn arithmetic(op: BinOp, ty: &Ty) -> Option<&'static str> {
    if is_float(ty) {
        return None;
    }
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => Some("overflow"),
        BinOp::Div | BinOp::Rem => Some("division"),
        BinOp::Shl | BinOp::Shr => Some("shift"),
        BinOp::Or | BinOp::And | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Range | BinOp::AddWrap | BinOp::SubWrap
        | BinOp::BitOr | BinOp::BitXor | BinOp::MulWrap | BinOp::BitAnd => None,
    }
}

// ---- what Clang makes of it

struct Measured {
    c: String,
    /// The checks that are still there.
    places: HashSet<u64>,
    /// Of the largest copy, with whatever was put into it.
    frame: Result<u64, String>,
    stack: Result<u64, String>,
    /// For one that waits, how many bytes its task keeps for it, and in how many states it can be.
    task: Option<(i64, i64)>,
    /// What Clang says about each loop: the lines it names, and the width or what stood in the way.
    remarks: Vec<(Vec<usize>, Result<i64, String>)>,
}

fn measure(w: &World, p: &Program, f: &Func) -> Result<Measured, String> {
    if let Some(why) = system::measuring() {
        return Err(why);
    }
    let refused = |r: Vec<(Span, String)>| format!("not yet in the C backend: {}", r.iter().map(|r| r.1.as_str()).collect::<Vec<_>>().join(", "));
    let Emitted { c, copies, .. } = emit::emit(w, p, Root::Measured(f), emit::Lowering::Machines, emit::Cut::Usual, false).map_err(refused)?;
    if copies.is_empty() {
        return Err("no function here uses it with types that are known, so it is not compiled".into());
    }
    let cpu = crate::cpu::usual().first().map_or(&[][..], |cpu| cpu.flags);
    let (ir, remarks) = crate::clang(&[crate::CLANG, REMARKS, cpu].concat(), &c)?;
    let (_, frames) = crate::clang(MACHINE, &ir)?;
    let frame = |l: &str| {
        let (bytes, name) = l.split_once(" stack bytes in function '")?;
        Some((name.split('\'').next()?.to_string(), bytes.rsplit(' ').next()?.parse().ok()?))
    };
    let frames: HashMap<String, u64> = frames.lines().filter_map(frame).collect();
    let (frame, stack) = if !f.sig.kind.opens() {
        let own = copies.iter().filter_map(|n| frames.get(n)).max().ok_or("Clang did not say how large its frame is");
        (Ok(*own?), Calls::read(&ir, frames.clone()).deepest(&copies))
    } else {
        let why = "it becomes part of each function that opens it";
        (Err(why.into()), Err(why.into()))
    };
    let task = copies.iter().filter_map(|n| task_frame(&ir, n)).max();
    Ok(Measured { places: places(&ir), frame, stack, task, remarks: read_remarks(&remarks), c })
}

/// What the C says itself about the frame of `name`, as Clang repeats it.
fn task_frame(ir: &str, name: &str) -> Option<(i64, i64)> {
    let name = format!("{name}{}", emit::MEASURE);
    let line = ir.lines().find(|l| l.strip_prefix('@').is_some_and(|l| l.trim_start_matches('"').strip_prefix(&name).is_some_and(|l| l.starts_with(['"', ' ']))))?;
    let mut numbers = line.rsplit_once('[')?.1.split(']').next()?.split(", ").filter_map(|n| n.strip_prefix("i64 ")?.parse().ok());
    Some((numbers.next()?, numbers.next()?))
}

/// Every number in the code large enough to be a place. A declaration lists ranges, which are none.
fn places(ir: &str) -> HashSet<u64> {
    let code = ir.lines().filter(|l| !l.starts_with(['!', '@']) && !l.starts_with("define"));
    let parts = code.flat_map(|l| l.split("range(").enumerate().map(|(i, part)| if i == 0 { part } else { part.split_once(')').map_or("", |p| p.1) }));
    parts.flat_map(|p| p.split(|c: char| !c.is_ascii_digit())).filter_map(|n| n.parse().ok()).filter(|n: &u64| n >> 32 != 0).collect()
}

/// Clang first says what stood in the way, perhaps several things, and then that it did not do it.
fn read_remarks(all: &str) -> Vec<(Vec<usize>, Result<i64, String>)> {
    let (mut out, mut lines, mut why) = (Vec::new(), Vec::new(), Vec::<&str>::new());
    for l in all.lines() {
        let Some((place, said)) = l.split_once(": remark: ") else { continue };
        let line = place.split(':').nth(1).and_then(|n| n.parse::<usize>().ok());
        if let Some((_, call)) = said.split_once(" llvm.") {
            out.push((line.into_iter().collect(), Err(format!("Clang calls `{}` instead", call.split('.').next().unwrap()))));
            continue;
        }
        lines.extend(line);
        let said = said.rsplit_once(" [-Rpass").map_or(said, |s| s.0);
        let width = said.strip_prefix("vectorized loop (vectorization width: ").and_then(|w| w.split(',').next()?.parse().ok());
        if let Some(reason) = said.strip_prefix("loop not vectorized: ") {
            if !why.contains(&reason) {
                why.push(reason);
            }
        } else {
            let why = std::mem::take(&mut why);
            out.push((std::mem::take(&mut lines), width.ok_or_else(|| why.join("; "))));
        }
    }
    out
}

/// The loop of the runtime that adds up whole numbers. One here that only does that becomes a call of it.
const TOTAL: &str = "/* loop total_i64 */";

impl Measured {
    /// The width of the loop over `over`, or why it has none. Of several copies the worst one counts.
    fn width(&self, over: Span) -> Result<i64, String> {
        let mark = emit::mark(over);
        let calls = self.c.lines().any(|l| l.contains(&mark) && l.contains(" = total_i64("));
        let mark = if calls { TOTAL } else { &mark };
        let loops = self.loops();
        // Clang names the start of a loop, or where in it the trouble is.
        let about = |lines: &[usize]| lines.iter().rev().find_map(|n| loops.iter().filter(|l| l.1 <= *n && *n <= l.2).min_by_key(|l| l.2 - l.1));
        let mut seen: Vec<&Result<i64, String>> = self.remarks.iter().filter(|r| about(&r.0).is_some_and(|l| l.0 == mark)).map(|r| &r.1).collect();
        seen.sort_by_key(|s| s.as_ref().ok());
        seen.first().map_or(Err("Clang reports no vector code for it".into()), |s| (*s).clone())
    }

    /// The mark, first and last line of each loop in the C.
    fn loops(&self) -> Vec<(&str, usize, usize)> {
        let (mut out, mut open): (Vec<(&str, usize, usize)>, Vec<(&str, usize)>) = (Vec::new(), Vec::new());
        for (l, n) in self.c.lines().zip(1..) {
            if l.contains(TOTAL) {
                out.push((TOTAL, n, n));
            } else if l.starts_with(emit::MARK) && !l.contains(" = total_i64(") {
                let mark = &l[..l.find("*/").unwrap() + 2];
                match open.last() {
                    Some(o) if o.0 == mark => out.extend(open.pop().map(|o| (o.0, o.1, n))),
                    _ => open.push((mark, n)),
                }
            }
        }
        out
    }
}

/// How the name begins of what tells `wave_drop_deep` how to look through a kind of block.
const KIND: &str = "kind$";

/// Who calls whom in what Clang left, by C name.
#[derive(Default)]
struct Calls {
    frames: HashMap<String, u64>,
    direct: HashMap<String, Vec<String>>,
    /// Functions whose address is passed on, and which may be called from there.
    lent: HashMap<String, Vec<String>>,
    /// Those that look through a block that is freed. A loop calls them, never one inside another.
    looks: Vec<String>,
}

impl Calls {
    fn read(ir: &str, frames: HashMap<String, u64>) -> Calls {
        let mut out = Calls { frames, ..Calls::default() };
        let mut inside = String::new();
        for l in ir.lines() {
            let mut names = l.split('@').skip(1).map(|part| match part.strip_prefix('"') {
                Some(quoted) => quoted.split_once('"').unwrap_or((quoted, "")),
                None => part.split_at(part.find(|c: char| !(c.is_ascii_alphanumeric() || "_.$".contains(c))).unwrap_or(part.len())),
            }).map(|(name, rest)| (name.to_string(), rest.starts_with('(')));
            if l.starts_with("define") || l.starts_with('@') {
                inside = names.next().map_or(String::new(), |n| n.0);
            }
            if l.starts_with("define") || l.starts_with(['!', '}']) {
                continue;
            }
            for (name, called) in names {
                if name.starts_with(KIND) {
                    continue;
                }
                let kind = if called { &mut out.direct } else { &mut out.lent };
                let to = if inside.starts_with(KIND) { &mut out.looks } else { kind.entry(inside.clone()).or_default() };
                if !to.contains(&name) {
                    to.push(name);
                }
            }
        }
        out
    }

    /// An upper bound for the stack under any of `copies`, without what the C library uses.
    fn deepest(&self, copies: &[String]) -> Result<u64, String> {
        let mut known = HashMap::new();
        for name in copies.iter().chain(&self.looks) {
            self.under(name, &mut known, &mut vec![])?;
        }
        let most = |names: &[String]| names.iter().map(|n| known[n]).max().unwrap_or(0);
        Ok(most(copies) + most(&self.looks))
    }

    fn under<'c>(&'c self, name: &'c str, known: &mut HashMap<String, u64>, open: &mut Vec<&'c str>) -> Result<u64, String> {
        if let Some(n) = known.get(name) {
            return Ok(*n);
        }
        if open.contains(&name) {
            return Err("copying, comparing, printing or freeing a value here goes as deep as the value nests".into());
        }
        open.push(name);
        let (mut deepest, mut lent) = (0, 0);
        for n in self.direct.get(name).into_iter().flatten() {
            deepest = deepest.max(self.under(n, known, open)?);
        }
        // At worst they call each other.
        for n in self.lent.get(name).into_iter().flatten() {
            lent += self.under(n, known, open)?;
        }
        open.pop();
        let all = self.frames.get(name).copied().unwrap_or(0) + deepest + lent;
        known.insert(name.into(), all);
        Ok(all)
    }
}
