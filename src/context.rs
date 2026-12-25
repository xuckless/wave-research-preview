//! What an agent needs to see before it changes one definition, in a reply of a size it chose.
//!
//! The definition itself always comes. The rest follows in the order in which it is missed most, as far as there is room,
//! and what is left out is named.

use crate::ast::{Head, ItemKind, Span};
use crate::defs::{self, Def};
use crate::hir::{Callee, Ex, ExKind, Program};
use crate::json::{Json, list, map, text};
use crate::parse::parse;
use crate::report::quote;
use crate::types::{Ty, World, impl_module};

/// How many bytes of a reply count as one token. Code takes between three and four.
const BYTES: usize = 3;
/// How many tests and examples a reply shows, those in the definition itself included.
const EXAMPLES: usize = 2;

/// What a reply may hold besides the definition, first what matters most.
const PARTS: &[&str] = &["uses", "types", "examples", "callers"];

/// One entry of a part, and the name that stands for it when there is no room.
struct Entry {
    part: &'static str,
    name: String,
    shown: Json,
}

/// A definition, and what its code speaks of.
struct Node<'a> {
    def: &'a Def,
    /// Each with where it is first used.
    uses: Vec<(String, Span)>,
    types: Vec<(String, Span)>,
}

/// An `example` of a function, or a test.
struct Trial<'a> {
    def: &'a Def,
    at: Span,
    /// All of a test, or the clause.
    source: &'a str,
    uses: Vec<(String, Span)>,
}

/// The context of `name` in at most `budget` tokens. `passed` tells whether an example or test at a place held; there is
/// none for a program that is refused.
pub fn context(w: &World, p: &Program, src: &str, module: &str, defs: &[Def], name: &str, budget: usize, passed: Option<&dyn Fn(Span) -> bool>) -> Result<Json, String> {
    let def = defs::named(defs, name)?;
    let nodes: Vec<Node> = defs.iter().map(|d| node(w, p, module, defs, d)).collect();
    let own = nodes.iter().find(|n| n.def.name == name).unwrap();
    let mut entries = Vec::new();
    let add = |entries: &mut Vec<Entry>, part, name: &str, source: &str| {
        entries.push(Entry { part, name: name.into(), shown: map([("def", text(name)), ("text", text(source))]) });
    };
    for (used, _) in own.uses.iter().filter(|u| u.0 != name) {
        let head = defs.iter().find(|d| d.name == *used).map(|d| d.head(src).to_string()).or_else(|| method(src, module, used));
        add(&mut entries, "uses", used, &head.expect("what is used has a head"));
    }
    for (used, _) in own.types.iter().filter(|t| t.0 != name) {
        let source = defs.iter().find(|d| d.name == *used).map_or_else(|| library_type(used).unwrap_or_default(), |d| d.source(src));
        add(&mut entries, "types", used, source);
    }
    if let Some(passed) = passed {
        let all = trials(p, src, module, defs);
        // Its own are part of its source.
        let missing = EXAMPLES.saturating_sub(all.iter().filter(|t| t.def.name == name).count());
        for t in nearest(&nodes, &all, name).into_iter().filter(|t| passed(t.at)).take(missing) {
            add(&mut entries, "examples", &t.def.name, t.source);
        }
    }
    // An `impl` is named by its methods, and no definition is a caller of what it lies in.
    let apart = |d: &Def| !defs.iter().any(|m| m.name != d.name && holds(d, m.at)) && !holds(def, d.at);
    for (caller, at) in nodes.iter().filter(|n| apart(n.def)).filter_map(|n| Some((n.def, n.speaks_of(name)?))) {
        // A test that is an example already shows its call.
        if !entries.iter().any(|e| e.shown.str("text") == Some(caller.source(src))) {
            add(&mut entries, "callers", &caller.name, line(src, at));
        }
    }

    let head = vec![
        ("schema", Json::Int(1)),
        ("def", text(name)),
        ("hash", text(defs::hash(def.source(src)))),
        ("base", text(defs::hash(src))),
        ("checked", Json::Bool(passed.is_some())),
        ("source", text(def.source(src))),
    ];
    Ok(fitted(head, entries, budget * BYTES))
}

/// Puts in one entry after the other while there is room.
fn fitted(head: Vec<(&str, Json)>, entries: Vec<Entry>, room: usize) -> Json {
    let reply = |kept: &[bool]| {
        let part = |part: &&str| {
            let shown = entries.iter().zip(kept).filter(|(e, kept)| **kept && e.part == *part).map(|(e, _)| e.shown.clone());
            (part.to_string(), list(shown))
        };
        let omitted = entries.iter().zip(kept).filter(|(_, kept)| !**kept).map(|(e, _)| text(e.name.as_str()));
        let head = head.iter().map(|(k, v)| (k.to_string(), v.clone()));
        Json::Map(head.chain(PARTS.iter().map(part)).chain([("omitted".to_string(), list(omitted))]).collect())
    };
    let mut kept = vec![false; entries.len()];
    for i in 0..entries.len() {
        kept[i] = true;
        kept[i] = reply(&kept).to_string().len() <= room;
    }
    reply(&kept)
}

impl Node<'_> {
    /// Where this first uses `name`, or a method of the interface `name`.
    fn speaks_of(&self, name: &str) -> Option<Span> {
        let hit = |u: &&(String, Span)| calls(&u.0, name) || u.0.strip_prefix(name).is_some_and(|rest| rest.starts_with('.'));
        self.uses.iter().chain(&self.types).filter(hit).map(|u| u.1).min_by_key(|at| at.start)
    }
}

fn holds(def: &Def, at: Span) -> bool {
    def.at.start <= at.start && at.end <= def.at.end
}

fn node<'a>(w: &World, p: &Program, module: &str, defs: &'a [Def], def: &'a Def) -> Node<'a> {
    let inside = |at: Span| holds(def, at);
    let (mut uses, mut types) = (Vec::new(), Vec::new());
    let mut spoken = |ty: &Ty, at: Span| {
        let mut names = Vec::new();
        ty.names(&mut names);
        for n in names.into_iter().filter(|n| w.types.contains_key(n) || w.interfaces.contains_key(n)) {
            let name = if defs.iter().any(|d| d.name == format!("{module}.{n}")) { format!("{module}.{n}") } else { n };
            once(&mut types, name, at);
        }
    };
    let mut all: Vec<&Ex> = Vec::new();
    for f in p.fns.iter().filter(|f| inside(f.at)) {
        let sig = &f.sig;
        sig.params.iter().map(|p| &p.2).chain([&sig.ret]).chain(&sig.fails).for_each(|t| spoken(t, f.at));
        if let Some((interface, _)) = f.module.split_once(" for ") {
            // The library has one interface that a program implements, with one method.
            once(&mut uses, if interface == "show" { "show.show".into() } else { format!("{module}.{interface}") }, f.at);
        }
        f.clauses().for_each(|c| c.walk(&mut |x| all.push(x)));
        all.extend(f.body.exprs());
    }
    p.consts.iter().filter(|c| inside(c.2.at)).for_each(|c| c.2.walk(&mut |x| all.push(x)));
    p.tests.iter().filter(|t| inside(t.1)).for_each(|t| all.extend(t.3.exprs()));
    p.invariants.iter().filter(|i| inside(i.2.at)).for_each(|i| i.2.walk(&mut |x| all.push(x)));
    all.sort_by_key(|x| x.at.start);
    for x in all {
        spoken(&x.ty, x.at);
        if let Some(name) = used(module, x) {
            once(&mut uses, name, x.at);
        }
        if let ExKind::Join(parts) = &x.kind {
            for own in parts.iter().flat_map(|p| w.shown(&p.ty)).filter_map(|t| if let Ty::Named(name, _) = t { Some(name) } else { None }) {
                once(&mut uses, format!("{module}.{}.show", impl_module("show", &own)), x.at);
            }
        }
    }
    let own = def.name.strip_prefix(&format!("{module}.")).unwrap_or(&def.name);
    if let Some(info) = w.types.get(own) {
        info.parts().iter().for_each(|t| spoken(t, def.at));
    }
    Node { def, uses, types }
}

/// Whether a call of `used` may run `name`. A method is called through its interface.
fn calls(used: &str, name: &str) -> bool {
    let through = || {
        let (interface, method) = name.split_once(" for ")?;
        Some(used.strip_prefix(interface)?.strip_prefix('.')? == method.split_once('.')?.1)
    };
    used == name || through() == Some(true)
}

fn once(all: &mut Vec<(String, Span)>, name: String, at: Span) {
    if !all.iter().any(|a| a.0 == name) {
        all.push((name, at));
    }
}

/// The function, method or constant that this expression names.
fn used(module: &str, x: &Ex) -> Option<String> {
    match &x.kind {
        ExKind::Call { callee: Callee::Fn(of, name, _), .. } => Some(match of.as_str() {
            "" => format!("{module}.{name}"),
            // The library has no `impl`, so this one is in the file.
            of if of.contains(" for ") => format!("{module}.{of}.{name}"),
            of => format!("{of}.{name}"),
        }),
        ExKind::Call { callee: Callee::Method(interface, name, _), .. } => Some(format!("{module}.{interface}.{name}")),
        ExKind::FnName(name) | ExKind::Const(name) => Some(format!("{module}.{name}")),
        _ => None,
    }
}

/// A function of the library, or a method of an interface here.
fn method(src: &str, module: &str, name: &str) -> Option<String> {
    let find = |src: &str, name: &str| {
        let (interface, method) = name.split_once('.')?;
        let (file, _) = parse(src).ok()?;
        file.items.iter().find_map(|i| match &i.kind {
            ItemKind::Interface(n, heads) if n.text == interface => heads.iter().find(|h| h.name.text == method).map(|h| written(src, h).to_string()),
            _ => None,
        })
    };
    name.strip_prefix(&format!("{module}.")).and_then(|own| find(src, own)).or_else(|| find(LIBRARY, name))
}

const LIBRARY: &str = include_str!("std.wave");

fn written<'a>(src: &'a str, h: &Head) -> &'a str {
    &src[src[..h.name.at.start].rfind("fn").unwrap()..h.needs_at.end]
}

fn library_type(name: &str) -> Option<&'static str> {
    let (file, _) = parse(LIBRARY).ok()?;
    file.items.iter().find(|i| matches!(&i.kind, ItemKind::Type(t) if t.name.text == name)).map(|i| &LIBRARY[i.at.start..i.at.end])
}

fn trials<'a>(p: &Program, src: &'a str, module: &str, defs: &'a [Def]) -> Vec<Trial<'a>> {
    let uses = |all: Vec<&Ex>| {
        let mut out = Vec::new();
        all.into_iter().for_each(|x| if let Some(name) = used(module, x) { once(&mut out, name, x.at) });
        out
    };
    let examples = p.fns.iter().flat_map(|f| &f.examples).filter_map(|e| {
        let mut all = Vec::new();
        e.value.walk(&mut |x| all.push(x));
        Some(Trial { def: defs::around(defs, e.at)?, at: e.at, source: &src[e.at.start..e.at.end], uses: uses(all) })
    });
    let tests = p.tests.iter().filter_map(|t| {
        let def = defs::around(defs, t.1)?;
        Some(Trial { def, at: t.1, source: def.source(src), uses: uses(t.3.exprs()) })
    });
    examples.chain(tests).collect()
}

/// The trials that lead to `name`, those with the fewest calls in between first.
fn nearest<'t, 'a>(nodes: &[Node], trials: &'t [Trial<'a>], name: &str) -> Vec<&'t Trial<'a>> {
    let mut reached = vec![name];
    let mut out: Vec<&Trial> = Vec::new();
    let mut done = 0;
    while done < reached.len() {
        let next = done..reached.len();
        done = next.end;
        for callee in next {
            let callee = reached[callee];
            let calls = |uses: &[(String, Span)]| uses.iter().any(|u| calls(&u.0, callee));
            for t in trials.iter().filter(|t| t.def.name != name && calls(&t.uses)) {
                if !out.iter().any(|o| std::ptr::eq(*o, t)) {
                    out.push(t);
                }
            }
            for n in nodes.iter().filter(|n| calls(&n.uses)) {
                if !reached.contains(&n.def.name.as_str()) {
                    reached.push(&n.def.name);
                }
            }
        }
    }
    out
}

/// The line that `at` starts on.
fn line(src: &str, at: Span) -> &str {
    let start = src[..at.start].rfind('\n').map_or(0, |i| i + 1);
    quote(src, Span { start, end: src.len(), ..at }).trim()
}
