//! What an agent needs to see before it changes one definition, in a reply of a size it chose.
//!
//! The definition itself always comes. The rest follows in the order in which it is missed most, as far as there is room,
//! and what is left out is named.

use crate::ast::{Head, Item, ItemKind, Span};
use crate::defs::{self, Def};
use crate::hir::{Callee, Ex, ExKind, Program};
use crate::json::{Json, list, map, text};
use crate::report::quote;
use crate::source::Source;
use crate::types::{LIBRARY, Ty, World, impl_module, library};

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
pub struct Node<'a> {
    pub def: &'a Def,
    /// What a call that may run it names: itself, and for a method of an `impl` that of the interface.
    called: Vec<String>,
    /// Each with where it is first used.
    pub uses: Vec<(String, Span)>,
    pub types: Vec<(String, Span)>,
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
pub fn context(w: &World, p: &Program, defs: &[Def], name: &str, budget: usize, passed: Option<&dyn Fn(Span) -> bool>) -> Result<Json, String> {
    let (def, src) = (defs::named(defs, name)?, &w.source.text);
    let nodes = nodes(w, p, defs);
    let own = nodes.iter().find(|n| n.def.name == name).unwrap();
    let mut entries = Vec::new();
    let add = |entries: &mut Vec<Entry>, part, name: &str, source: &str| {
        entries.push(Entry { part, name: name.into(), shown: map([("def", text(name)), ("text", text(source))]) });
    };
    for (used, _) in own.uses.iter().filter(|u| u.0 != name) {
        let head = defs.iter().find(|d| d.name == *used).map(|d| d.head(src).to_string()).or_else(|| method(w, used));
        add(&mut entries, "uses", used, &head.expect("what is used has a head"));
    }
    for (used, _) in own.types.iter().filter(|t| t.0 != name) {
        let source = defs.iter().find(|d| d.name == *used).map_or_else(|| library_type(used).unwrap_or_default(), |d| d.source(src));
        add(&mut entries, "types", used, source);
    }
    if let Some(passed) = passed {
        let all = trials(w, p, defs);
        // Its own are part of its source.
        let missing = EXAMPLES.saturating_sub(all.iter().filter(|t| t.def.name == name).count());
        for t in nearest(&nodes, &all, name).into_iter().filter(|t| passed(t.at)).take(missing) {
            add(&mut entries, "examples", &t.def.name, t.source);
        }
    }
    // An `impl` is named by its methods, and no definition is a caller of what it lies in.
    let apart = |d: &Def| !defs.iter().any(|m| m.name != d.name && holds(d, m.at)) && !holds(def, d.at);
    for (caller, at) in nodes.iter().filter(|n| apart(n.def)).filter_map(|n| Some((n.def, n.speaks_of(own)?))) {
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

/// Every definition with what it speaks of.
pub fn nodes<'a>(w: &World, p: &Program, defs: &'a [Def]) -> Vec<Node<'a>> {
    defs.iter().map(|d| node(w, p, defs, d)).collect()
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
    /// Where this first uses `other`, or a method of that interface.
    fn speaks_of(&self, other: &Node) -> Option<Span> {
        let hit = |u: &&(String, Span)| other.called.contains(&u.0) || u.0.strip_prefix(other.def.name.as_str()).is_some_and(|rest| rest.starts_with('.'));
        self.uses.iter().chain(&self.types).filter(hit).map(|u| u.1).min_by_key(|at| at.start)
    }
}

fn holds(def: &Def, at: Span) -> bool {
    def.at.start <= at.start && at.end <= def.at.end
}

fn node<'a>(w: &World, p: &Program, defs: &'a [Def], def: &'a Def) -> Node<'a> {
    let mut called = vec![def.name.clone()];
    let named = |n: &str| if w.home(n).is_some() { w.source.def_name(n) } else { n.into() };
    let inside = |at: Span| holds(def, at);
    let (mut uses, mut types) = (Vec::new(), Vec::new());
    let mut spoken = |ty: &Ty, at: Span| {
        let mut names = Vec::new();
        ty.names(&mut names);
        for n in names.into_iter().filter(|n| w.types.contains_key(n) || w.interfaces.contains_key(n)) {
            once(&mut types, named(&n), at);
        }
    };
    let mut all: Vec<&Ex> = Vec::new();
    for f in p.fns.iter().filter(|f| inside(f.at)) {
        let sig = &f.sig;
        sig.params.iter().map(|p| &p.2).chain([&sig.ret]).chain(&sig.fails).for_each(|t| spoken(t, f.at));
        if let Some((interface, _)) = f.module.split_once(" for ") {
            // The library has one interface that a program implements, with one method.
            once(&mut uses, if interface == "show" { "show.show".into() } else { named(interface) }, f.at);
            if interface != "show" && defs::around(defs, f.at).is_some_and(|d| std::ptr::eq(d, def)) {
                called.push(format!("{}.{}", named(interface), f.name));
            }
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
        if let Some(name) = used(w, p, defs, x) {
            once(&mut uses, name, x.at);
        }
        if let ExKind::Join(parts) = &x.kind {
            for own in parts.iter().flat_map(|p| w.shown(&p.ty)).filter_map(|t| if let Ty::Named(name, _) = t { Some(name) } else { None }) {
                uses_of(p, defs, &impl_module("show", &own), "show").into_iter().for_each(|name| once(&mut uses, name, x.at));
            }
        }
    }
    if let Some(info) = w.types.get(&w.source.full(def)) {
        info.parts().iter().for_each(|t| spoken(t, def.at));
    }
    Node { def, called, uses, types }
}

/// What the program's function `name` of `module` is called, if there is one.
fn uses_of(p: &Program, defs: &[Def], module: &str, name: &str) -> Option<String> {
    let f = p.fns.iter().find(|f| f.module == module && f.name == name)?;
    Some(defs::around(defs, f.at)?.name.clone())
}

fn once(all: &mut Vec<(String, Span)>, name: String, at: Span) {
    if !all.iter().any(|a| a.0 == name) {
        all.push((name, at));
    }
}

/// The function, method or constant that this expression names.
pub fn used(w: &World, p: &Program, defs: &[Def], x: &Ex) -> Option<String> {
    match &x.kind {
        // One that is refused is not in the program, and has its name all the same.
        ExKind::Call { callee: Callee::Fn(of, name, _), .. } => Some(uses_of(p, defs, of, name).unwrap_or_else(|| match of.as_str() {
            "" => w.source.def_name(name),
            of => format!("{of}.{name}"),
        })),
        ExKind::Call { callee: Callee::Method(interface, name, _), .. } => Some(format!("{}.{name}", w.source.def_name(interface))),
        ExKind::FnName(name) | ExKind::Const(name) => Some(w.source.def_name(name)),
        _ => None,
    }
}

/// How a function of the library or a method of an interface is declared.
fn method(w: &World, name: &str) -> Option<String> {
    let (interface, method) = name.rsplit_once('.')?;
    let find = |src: &str, items: &[Item], called: &dyn Fn(&str) -> String| {
        items.iter().find_map(|i| match &i.kind {
            ItemKind::Interface(n, heads) if called(&n.text) == interface => heads.iter().find(|h| h.name.text == method).map(|h| written(src, h).to_string()),
            _ => None,
        })
    };
    let own = |source: &Source| source.parts.iter().find_map(|part| find(&source.text, &part.file.items, &|n| format!("{}.{n}", part.name)));
    own(&w.source).or_else(|| find(LIBRARY, &library().items, &str::to_string))
}

fn written<'a>(src: &'a str, h: &Head) -> &'a str {
    &src[src[..h.name.at.start].rfind("fn").unwrap()..h.needs_at.end]
}

fn library_type(name: &str) -> Option<&'static str> {
    library().items.iter().find(|i| matches!(&i.kind, ItemKind::Type(t) if t.name.text == name)).map(|i| &LIBRARY[i.at.start..i.at.end])
}

fn trials<'a>(w: &'a World, p: &Program, defs: &'a [Def]) -> Vec<Trial<'a>> {
    let src = &w.source.text;
    let uses = |all: Vec<&Ex>| {
        let mut out = Vec::new();
        all.into_iter().for_each(|x| if let Some(name) = used(w, p, defs, x) { once(&mut out, name, x.at) });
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
    let mut reached: Vec<&Node> = nodes.iter().filter(|n| n.def.name == name).collect();
    let mut out: Vec<&Trial> = Vec::new();
    let mut done = 0;
    while done < reached.len() {
        let next = done..reached.len();
        done = next.end;
        for callee in next {
            let callee = reached[callee];
            let calls = |uses: &[(String, Span)]| uses.iter().any(|u| callee.called.contains(&u.0));
            for t in trials.iter().filter(|t| t.def.name != name && calls(&t.uses)) {
                if !out.iter().any(|o| std::ptr::eq(*o, t)) {
                    out.push(t);
                }
            }
            for n in nodes.iter().filter(|n| calls(&n.uses)) {
                if !reached.iter().any(|r| r.def.name == n.def.name) {
                    reached.push(n);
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
