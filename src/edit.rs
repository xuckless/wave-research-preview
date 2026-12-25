//! Changes named by definition and hash, so that an agent never counts lines and never overwrites what it has not seen.

use crate::ast::Span;
use crate::defs::{self, Def};
use crate::diag::{Diag, Edit, applied};
use crate::format::format;
use crate::json::{Json, map, text};
use crate::parse::parse;
use crate::source::{Source, Texts};

/// The new text of each file that changes, or why nothing was changed.
pub fn edited(source: &Source, request: &Json) -> Result<Texts, String> {
    let ops = ops(request)?;
    if let Some(d) = source.slips.first() {
        return Err(broken(source, d));
    }
    if request.str("base") != Some(&defs::hash(&source.text)) {
        return Err("`base` is not the hash of this file; look at its definitions again".into());
    }
    let all = source.defs();
    let mut spans: Vec<Span> = Vec::new();
    let (mut edits, mut touched) = (Vec::new(), Vec::new());
    for op in ops {
        let (edit, def) = change(source, &all, op)?;
        if let Edit::Replace(at, _) = &edit {
            if spans.iter().any(|s| at.start < s.end && s.start < at.end || at == s) {
                return Err("two of these edits change the same text".into());
            }
            spans.push(*at);
        }
        edits.push(edit);
        touched.extend(def);
    }
    touched.sort();
    touched.dedup();
    let mut out = source.applied(&edits);
    // The number of the first definition in the file.
    let mut first = 0;
    for part in &source.parts {
        let text = out.get_mut(&part.module).expect("every file has a text");
        let read = |text: &str| parse(text).map(|(file, _)| defs::all(&part.name, &file)).map_err(|d| broken(source, &Diag { at: d.at.later_by(part.start), ..d }));
        let (new, count) = (read(text)?, defs::all(&part.name, &part.file).len());
        if new.len() != count {
            return Err("an edit changes one definition, and can neither add nor remove one".into());
        }
        // Only what changed is laid out again, so that nobody else's definition moves.
        let whole = format(text).map_err(|d| d.message)?;
        let laid = read(&whole)?;
        let mine: Vec<usize> = touched.iter().filter(|t| (first..first + count).contains(t)).map(|t| t - first).collect();
        let inside = |i: usize| mine.iter().any(|t| *t != i && new[*t].at.start <= new[i].at.start && new[i].at.end <= new[*t].at.end);
        let layout: Vec<Edit> = mine.iter().filter(|i| !inside(**i)).map(|i| Edit::Replace(new[*i].at, whole[laid[*i].at.start..laid[*i].at.end].into())).collect();
        *text = applied(text, &layout);
        first += count;
    }
    Ok(out)
}

/// The hash of the program, and each definition that the request names as it now stands.
pub fn reply(source: &Source, request: &Json, refused: Option<String>) -> Json {
    let named: Vec<&str> = ops(request).unwrap_or_default().iter().filter_map(|op| op.str("def")).collect();
    let defs = if source.slips.is_empty() { source.defs() } else { Vec::new() };
    let shown = defs.iter().filter(|d| named.contains(&d.name.as_str())).map(|d| {
        let written = d.source(&source.text);
        map([("def", text(d.name.as_str())), ("hash", text(defs::hash(written))), ("source", text(written))])
    });
    map([
        ("done", Json::Bool(refused.is_none())),
        ("why", refused.map_or(Json::Null, text)),
        ("base", text(defs::hash(&source.text))),
        ("defs", Json::List(shown.collect())),
    ])
}

fn broken(source: &Source, d: &Diag) -> String {
    let file = if source.number(d.at) > 0 { format!("`{}`", source.path(d.at)) } else { "this".into() };
    format!("{file} does not parse at line {}: {}", d.at.line, d.message)
}

fn ops(request: &Json) -> Result<&[Json], String> {
    if let Some(Json::List(ops)) = request.get("ops") { Ok(ops) } else { Err("a request is `{\"base\": …, \"ops\": […]}`".into()) }
}

/// One operation as a change to the text, and the number of the definition it is in.
fn change(source: &Source, defs: &[Def], op: &Json) -> Result<(Edit, Option<usize>), String> {
    let field = |key: &str| op.str(key).ok_or(format!("this operation needs `{key}`"));
    let (kind, src) = (field("op")?, source.text.as_str());
    match kind {
        "add_import" | "remove_import" => {
            let (name, add) = (field("name")?, kind == "add_import");
            let module = op.str("in").unwrap_or("");
            let part = source.parts.iter().find(|p| p.module == module).ok_or(format!("there is no module `{module}` in this program"))?;
            if part.package > 0 {
                return Err(format!("`{module}` is in another package, which is not changed from here"));
            }
            if part.file.imports.iter().any(|i| i.text() == name) == add {
                return Err(format!("`{name}` is {} imported", if add { "already" } else { "not" }));
            }
            let make = if add { Edit::AddImport } else { Edit::RemoveImport };
            Ok((make(Span { line: 1, col: 1, start: part.start, end: part.start }, name.into()), None))
        }
        "replace_body" | "replace_text" => {
            let name = field("def")?;
            let def = defs::named(defs, name)?;
            let whole = def.source(src);
            if !source.own(def.at) {
                return Err(format!("`{name}` is in another package, which is not changed from here"));
            }
            if field("expect")? != defs::hash(whole) {
                return Err(format!("`{name}` has changed since; look at it again"));
            }
            let edit = if kind == "replace_body" {
                let body = def.body.ok_or(format!("`{name}` has no body"))?;
                let new = field("text")?;
                // A comment would swallow the closing brace.
                let gap = if new.contains('\n') || new.contains("//") { "\n" } else { " " };
                Edit::Replace(body, format!("{{{gap}{new}{gap}}}"))
            } else {
                let (old, new) = (field("old")?, field("new")?);
                let places: Vec<usize> = defs::places(whole, old).collect();
                let [at] = places[..] else { return Err(format!("`old` stands {} times in `{name}`, not once", places.len())) };
                let start = def.at.start + at;
                Edit::Replace(Span { start, end: start + old.len(), ..def.at }, new.into())
            };
            Ok((edit, defs.iter().position(|d| std::ptr::eq(d, def))))
        }
        _ => Err(format!("there is no operation `{kind}`")),
    }
}
