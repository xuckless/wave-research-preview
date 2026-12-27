//! What was collected from a program, in one plain form, which `self/` prints as well (`self names`); and the tables of
//! `types.rs` as a file of Wave, so that `self/` has no list of its own. Both are there to compare `self/` with this
//! compiler, and `self/namedump.wave` says the same in the same words.

use crate::ast::{Generic, ItemKind, Kind, Span};
use crate::diag::Diag;
use crate::source::Source;
use crate::types::{self, Class, Sig, Ty, TypeInfo, World, ShapeTy};
use std::fmt::Write;
use std::sync::Arc;

/// Refusals of what stands between Wave and C, which `self/` does not check yet. They are told apart, and the test drops
/// them.
fn of_c(d: &Diag) -> bool {
    d.code.starts_with("E08")
}

fn mistakes(out: &mut String, source: &Source, stage: &str, diags: &[Diag]) {
    writeln!(out, "part {stage}").unwrap();
    let mut lines: Vec<(usize, usize, String)> = diags.iter().map(|d| {
        let n = source.number(d.at);
        let part = &source.parts[n];
        let at = Span { start: d.at.start - part.start, end: d.at.end - part.start, ..d.at };
        (n, at.start, format!("error {} {}:{}:{} {}..{}", d.code, part.path, at.line, at.col, at.start, at.end))
    }).collect();
    lines.sort();
    lines.iter().for_each(|l| writeln!(out, "{}", l.2).unwrap());
}

/// What `check` would refuse first, or all that was collected.
pub fn named(source: Arc<Source>, library: bool, later: impl FnOnce(Arc<Source>) -> Option<&'static str>) -> String {
    let mut out = String::new();
    let scoped: Vec<Diag> = source.parts.iter().flat_map(|p| crate::scope::later(&p.toks)).collect();
    for (stage, diags) in [("parse", &source.slips), ("scope", &scoped), ("imports", &source.refused)] {
        if !diags.is_empty() {
            mistakes(&mut out, &source, stage, diags);
            return out;
        }
    }
    let (world, diags) = types::collect(source.clone());
    let (c, wrong): (Vec<Diag>, Vec<Diag>) = diags.into_iter().filter(Diag::refuses).partition(of_c);
    c.iter().for_each(|d| writeln!(out, "c {}", d.code).unwrap());
    if !wrong.is_empty() {
        mistakes(&mut out, &source, "declarations", &wrong);
        return out;
    }
    mistakes(&mut out, &source, "none", &[]);
    for p in &source.parts {
        writeln!(out, "module \"{}\" {}", p.module, p.path).unwrap();
        let mut names: Vec<_> = p.names.iter().collect();
        names.sort();
        names.iter().for_each(|(short, full)| writeln!(out, "  import {short} {full}").unwrap());
    }
    let parts: Vec<&crate::source::Part> = source.parts.iter().filter(|p| !source.project.packages[p.package].library).collect();
    if library {
        items(&mut out, &world, types::library(), "");
    } else {
        for p in parts {
            items(&mut out, &world, &p.file, &p.module);
        }
    }
    if let Some(stage) = later(source) {
        writeln!(out, "later {stage}").unwrap();
    }
    out
}

fn items(out: &mut String, w: &World, file: &crate::ast::File, module: &str) {
    let full = |name: &str| crate::source::whole(module, name);
    for item in &file.items {
        match &item.kind {
            ItemKind::Type(t) => {
                let name = full(&t.name.text);
                named_as(out, w, &name);
                type_info(out, w, &name, &w.types[&name]);
            }
            ItemKind::Const(n, ..) => {
                let name = full(&n.text);
                named_as(out, w, &name);
                writeln!(out, "const {name}: {}", w.consts[&name]).unwrap();
            }
            ItemKind::Interface(n, heads) => {
                // Those of the library are its modules, and their functions are its own.
                let name = full(&n.text);
                named_as(out, w, &name);
                writeln!(out, "interface {name}").unwrap();
                match w.interfaces.get(&name) {
                    Some(all) => all.iter().for_each(|s| sig(out, "  method", s)),
                    None => heads.iter().for_each(|h| sig(out, "  fn", &w.fns[&(name.clone(), h.name.text.clone())])),
                }
            }
            ItemKind::Fn(f) | ItemKind::ExternC(_, f) => {
                named_as(out, w, &full(&f.head.name.text));
                sig(out, &format!("fn {module}|"), &w.fns[&(module.to_string(), f.head.name.text.clone())]);
            }
            ItemKind::Impl { interface, target, fns, .. } => {
                let (Some(i), Some(t)) = (w.whole(&interface.text(), interface.at), w.whole(&target.name(), target.at)) else { continue };
                writeln!(out, "impl {i} for {t}").unwrap();
                let module = types::impl_module(&i, &t);
                for f in fns {
                    if let Some(s) = w.fns.get(&(module.clone(), f.head.name.text.clone())) {
                        sig(out, "  fn", s);
                    }
                }
            }
            ItemKind::Test(..) => {}
        }
    }
}

fn named_as(out: &mut String, w: &World, name: &str) {
    if let Some(k) = w.items.get(name) {
        let public = if k.public { "public" } else { "private" };
        let meaning = if k.meaning == types::Meaning::Type { "type" } else { "value" };
        writeln!(out, "name {name} {public} {meaning}").unwrap();
    }
}

fn listed<T>(all: &[T], one: impl Fn(&T) -> String) -> String {
    format!("[{}]", all.iter().map(one).collect::<Vec<_>>().join(", "))
}

fn generics(all: &[Generic]) -> String {
    listed(all, |g| format!("{}: {}", g.name.text, g.bounds.iter().map(|b| b.text()).collect::<Vec<_>>().join(" + ")))
}

fn class_word(c: Class) -> &'static str {
    match c {
        Class::Copy => "copy",
        Class::Owned => "owned",
        Class::Linear => "linear",
        Class::View => "view",
    }
}

fn type_info(out: &mut String, w: &World, name: &str, t: &TypeInfo) {
    let kind = match t.kind {
        Kind::Plain => "plain",
        Kind::Copy => "copy",
        Kind::Linear => "linear",
        Kind::Extern { linear: false } => "extern",
        Kind::Extern { linear: true } => "linear_extern",
    };
    let class = class_word(w.class(&Ty::named(name)));
    writeln!(out, "type {name} {kind} class={class} generics={} derives={}", generics(&t.generics), listed(&t.derives, String::clone)).unwrap();
    match &t.shape {
        ShapeTy::Struct(fields) => {
            for (f, ty) in fields {
                let hidden = if t.shows(f) { "" } else { "private " };
                writeln!(out, "  {hidden}{f}: {ty}").unwrap();
            }
        }
        ShapeTy::Enum(variants) => {
            for (v, tys) in variants {
                let enums = w.variants.get(v).map_or(Vec::new(), Clone::clone);
                writeln!(out, "  {v}({}) of {}", listed(tys, Ty::to_string), listed(&enums, String::clone)).unwrap();
            }
        }
        ShapeTy::Id => writeln!(out, "  id").unwrap(),
    }
}

fn sig(out: &mut String, label: &str, s: &Sig) {
    let kind = format!("{:?}", s.kind).to_lowercase();
    let mode = |m: crate::ast::Mode| format!("{m:?}").to_lowercase();
    let params = listed(&s.params, |(n, m, t)| format!("{} {n}: {t}", mode(*m)));
    let lends = s.lends.map_or("-".to_string(), |(m, o)| format!("mutable={m},optional={o}"));
    writeln!(out, "{label}{} {kind} {} {params} -> {} lends={lends} from={} fails={} like={} needs={}", s.name, generics(&s.generics), s.ret, listed(&s.from, |r| r.written.clone()), listed(&s.fails, Ty::to_string), listed(&s.fails_like, String::clone), listed(&s.needs, String::clone)).unwrap();
}

/// `self/tables.wave`, written from the tables that `collect` reads.
pub fn tables() -> String {
    types::tables()
}
