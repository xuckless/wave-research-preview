//! Diagnostics for people, as text, and for agents, as JSON.

use crate::ast::Span;
use crate::defs::{self, Def};
use crate::diag::{Class, Diag, Edit, Fix, applied};
use crate::json::{Json, map, text};
use crate::source::Source;
use crate::unseen::harmless;

/// The first letters of a code, and the part of the check that reports it. The rest is about contracts.
const PHASES: &[(&str, &str)] = &[
    ("E0001", "scope"), ("E0002", "parse"), ("E01", "type"), ("E02", "mode"), ("E03", "hold"), ("E04", "linear"), ("E05", "effect"),
    ("E06", "contract"), ("E07", "task"), ("E08", "package"), ("E09", "module"), ("unused", "scope"),
];

pub fn people<'a>(source: &Source, diags: impl IntoIterator<Item = &'a Diag>) {
    let mut shown = Vec::new();
    diags.into_iter().for_each(|d| one(source, d, &mut shown));
}

/// The line of the source is shown, and the line as a fix would leave it: a reader may be bad at counting to line 41.
/// `shown` holds the changes that stand further up already.
fn one(source: &Source, d: &Diag, shown: &mut Vec<String>) {
    let (src, path) = (source.text.as_str(), source.path(d.at));
    let def = if d.def.is_empty() { String::new() } else { format!(" (in `{}`)", d.def) };
    println!("{path}:{}:{}: {} {}{def}", d.at.line, d.at.col, d.code, harmless(&d.message));
    let (from, to) = lines(src, d.at.start, d.at.start);
    let gap: String = harmless(&src[from..d.at.start]).chars().map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
    if from < to {
        println!("    | {}\n    | {gap}^", harmless(src[from..to].trim_end()));
    }
    for fix in &d.fixes {
        let new = changed(src, &fix.edits);
        let again = shown.contains(&new);
        println!("    fix: {}{}", harmless(&fix.note), if again { ", which the change above does" } else { "" });
        if !new.is_empty() && !again {
            new.lines().for_each(|line| println!("    > {}", harmless(line)));
            shown.push(new);
        }
    }
    for (at, why) in &d.because {
        let (from, to) = lines(src, at.start, at.start);
        println!("    {}:{}:{}: {}\n    | {}", source.path(*at), at.line, at.col, harmless(why), harmless(src[from..to].trim_end()));
    }
}

/// Grows a range to whole lines, without the last line end.
fn lines(src: &str, from: usize, to: usize) -> (usize, usize) {
    (src[..from].rfind('\n').map_or(0, |i| i + 1), src[to..].find('\n').map_or(src.len(), |i| to + i))
}

/// The lines that edits touch, as they leave them. An import has its own place and is only named.
fn changed(src: &str, edits: &[Edit]) -> String {
    let mut pieces: Vec<((usize, usize), Vec<Edit>)> = Vec::new();
    for e in edits {
        let Edit::Replace(at, _) = e else { return String::new() };
        let mut piece = (lines(src, at.start, at.end), vec![e.clone()]);
        // Those that share a line are made together.
        while let Some(i) = pieces.iter().position(|p| p.0.0 <= piece.0.1 && piece.0.0 <= p.0.1) {
            let ((from, to), mut others) = pieces.swap_remove(i);
            others.append(&mut piece.1);
            piece = ((piece.0.0.min(from), piece.0.1.max(to)), others);
        }
        pieces.push(piece);
    }
    pieces.sort_by_key(|p| p.0);
    pieces.iter().map(|((from, to), edits)| {
        let new = applied(src, edits);
        new[*from..new.len() - (src.len() - to)].to_string() + "\n"
    }).collect()
}

/// One record, on one line. Without `files` a place in the first file does not name it.
pub fn json(source: &Source, defs: &[Def], d: &Diag, files: bool) -> Json {
    let (def, src) = (defs::around(defs, d.at), source.text.as_str());
    let (quoted, nth) = anchor(source, def, d.at);
    let file = (files || source.number(d.at) > 0).then(|| ("file", text(source.path(d.at))));
    // What is quoted from there is data of somebody else.
    let package = source.part(d.at).filter(|p| p.package > 0).map(|p| ("package".to_string(), text(source.project.packages[p.package].title())));
    let because = |(at, why): &(Span, String)| map([("def", named(defs::around(defs, *at))), ("text", text(quote(src, *at))), ("why", text(why.as_str()))]);
    let record = map([
        ("schema", Json::Int(1)),
        ("code", text(d.code)),
        ("phase", text(PHASES.iter().find(|p| d.code.starts_with(p.0)).map_or("contract", |p| p.1))),
        ("def", named(def)),
        ("def_hash", def.map_or(Json::Null, |d| text(defs::hash(d.source(src))))),
        ("anchor", map([("text", text(quoted)), ("nth", Json::Int(nth as i64))])),
        ("display", Json::Map(file.into_iter().chain([("line", Json::Int(d.at.line.into())), ("col", Json::Int(d.at.col.into()))]).map(|(k, v)| (k.to_string(), v)).collect())),
        ("message", text(d.message.as_str())),
        ("because", Json::List(d.because.iter().map(because).collect())),
        ("fixes", Json::List(d.fixes.iter().map(|f| fix(source, defs, def, f)).collect())),
        ("omitted", Json::Int(0)),
    ]);
    if let Json::Map(entries) = record { Json::Map(entries.into_iter().chain(package).collect()) } else { record }
}

/// What stands at `at`, and which of the places in its definition with that text it is.
pub fn anchor<'a>(source: &'a Source, def: Option<&Def>, at: Span) -> (&'a str, usize) {
    let (whole, from) = def.map_or_else(|| source.text_at(at), |d| (d.source(&source.text), d.at.start));
    let quoted = quote(&source.text, at);
    (quoted, defs::places(whole, quoted).take_while(|i| *i <= at.start - from).count())
}

fn named(def: Option<&Def>) -> Json {
    def.map_or(Json::Null, |d| text(d.name.as_str()))
}

/// The source at `at`, up to the end of its first line.
pub fn quote(src: &str, at: Span) -> &str {
    src[at.start..at.end].lines().next().unwrap_or("")
}

fn fix(source: &Source, defs: &[Def], home: Option<&Def>, f: &Fix) -> Json {
    let class = match f.class {
        Class::Mechanical => "mechanical",
        Class::Semantic => "semantic",
        Class::Authority => "authority",
    };
    map([("class", text(class)), ("note", text(f.note.as_str())), ("ops", Json::List(ops(source, defs, home, &f.edits)))])
}

/// The edits as `wave edit` takes them. A definition is named only where it is not the one the diagnostic is in.
fn ops(source: &Source, defs: &[Def], home: Option<&Def>, edits: &[Edit]) -> Vec<Json> {
    let src = source.text.as_str();
    let mut out = Vec::new();
    let import = |op: &str, at: Span, name: &str| {
        let place = (source.number(at) > 0).then(|| ("in", text(source.module(at))));
        Json::Map([("op", text(op)), ("name", text(name))].into_iter().chain(place).map(|(k, v)| (k.to_string(), v)).collect())
    };
    let mut groups: Vec<(Option<&Def>, Vec<(usize, usize, Edit)>)> = Vec::new();
    for e in edits {
        match e {
            Edit::AddImport(at, name) => out.push(import("add_import", *at, name)),
            Edit::RemoveImport(at, name) => out.push(import("remove_import", *at, name)),
            Edit::Replace(at, _) => {
                let def = defs::around(defs, *at);
                let edit = (at.start, at.end, e.clone());
                match groups.iter_mut().find(|g| g.0.map(|d| &d.name) == def.map(|d| &d.name)) {
                    Some(g) => g.1.push(edit),
                    None => groups.push((def, vec![edit])),
                }
            }
        }
    }
    for (def, edits) in groups {
        let (whole, from) = def.map_or_else(|| source.text_at(edits[0].2.at()), |d| (d.source(src), d.at.start));
        let (first, last) = (edits.iter().map(|e| e.0).min().unwrap(), edits.iter().map(|e| e.1).max().unwrap());
        let (first, last) = unique(whole, first - from, last - from);
        let (first, last) = (first + from, last + from);
        let shifted = |e: &(usize, usize, Edit)| match &e.2 {
            Edit::Replace(at, new) => Edit::Replace(Span { start: at.start - first, end: at.end - first, ..*at }, new.clone()),
            e => e.clone(),
        };
        let old = &src[first..last];
        let new = applied(old, &edits.iter().map(shifted).collect::<Vec<_>>());
        let mut op = vec![("op".to_string(), text("replace_text"))];
        if let Some(d) = def.filter(|d| home.is_none_or(|h| h.name != d.name)) {
            op.extend([("def".to_string(), text(d.name.as_str())), ("expect".to_string(), text(defs::hash(whole)))]);
        }
        op.extend([("old".to_string(), text(old)), ("new".to_string(), text(new))]);
        out.push(Json::Map(op));
    }
    out
}

/// Grows a range by whole lines until its text occurs once in `whole`.
fn unique(whole: &str, from: usize, to: usize) -> (usize, usize) {
    let above = whole[..from].strip_suffix('\n').unwrap_or(&whole[..from]);
    let below = to + usize::from(whole[to..].starts_with('\n'));
    // With so many lines more on each side, counted from zero.
    let grown = |more: usize| (above.rmatch_indices('\n').nth(more).map_or(0, |n| n.0 + 1), whole[below..].match_indices('\n').nth(more).map_or(whole.len(), |n| below + n.0));
    let once = |(from, to): (usize, usize)| (from, to) == (0, whole.len()) || defs::places(whole, &whole[from..to]).take(2).count() == 1;
    if from < to && once((from, to)) {
        return (from, to);
    }
    // What occurs once does so with more around it too, so the fewest lines are found by halves.
    let (mut few, mut enough) = (0, 1);
    while !once(grown(enough - 1)) {
        (few, enough) = (enough, 2 * enough);
    }
    while few + 1 < enough {
        let half = (few + enough) / 2;
        if once(grown(half - 1)) { enough = half } else { few = half }
    }
    grown(enough - 1)
}
