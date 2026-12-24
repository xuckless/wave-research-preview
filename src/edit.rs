//! Changes named by definition and hash, so that an agent never counts lines and never overwrites what it has not seen.

use crate::ast::{File, Span};
use crate::defs::{self, Def};
use crate::diag::{Edit, applied};
use crate::format::format;
use crate::json::{Json, map, text};
use crate::parse::parse;

/// The new source, or why nothing was changed.
pub fn edited(module: &str, src: &str, request: &Json) -> Result<String, String> {
    let ops = ops(request)?;
    let (file, defs) = read(module, src)?;
    if request.str("base") != Some(&defs::hash(src)) {
        return Err("`base` is not the hash of this file; look at its definitions again".into());
    }
    let mut spans: Vec<Span> = Vec::new();
    let (mut edits, mut touched) = (Vec::new(), Vec::new());
    for op in ops {
        let (edit, def) = change(src, &file, &defs, op)?;
        if let Edit::Replace(at, _) = &edit {
            if spans.iter().any(|s| at.start < s.end && s.start < at.end || at == s) {
                return Err("two of these edits change the same text".into());
            }
            spans.push(*at);
        }
        edits.push(edit);
        touched.extend(def);
    }
    let after = applied(src, &edits);
    let (_, new) = read(module, &after)?;
    if new.len() != defs.len() {
        return Err("an edit changes one definition, and can neither add nor remove one".into());
    }
    // Only what changed is laid out again, so that nobody else's definition moves.
    let whole = format(&after).map_err(|d| d.message)?;
    let laid = read(module, &whole)?.1;
    touched.sort();
    touched.dedup();
    let inside = |i: usize| touched.iter().any(|t| *t != i && new[*t].at.start <= new[i].at.start && new[i].at.end <= new[*t].at.end);
    let layout: Vec<Edit> = touched.iter().filter(|i| !inside(**i)).map(|i| Edit::Replace(new[*i].at, whole[laid[*i].at.start..laid[*i].at.end].into())).collect();
    Ok(applied(&after, &layout))
}

/// The hash of the file, and each definition that the request names as it now stands.
pub fn reply(module: &str, src: &str, request: &Json, refused: Option<String>) -> Json {
    let defs = read(module, src).map_or(Vec::new(), |r| r.1);
    let named: Vec<&str> = ops(request).unwrap_or_default().iter().filter_map(|op| op.str("def")).collect();
    let shown = defs.iter().filter(|d| named.contains(&d.name.as_str())).map(|d| {
        let source = &src[d.at.start..d.at.end];
        map([("def", text(d.name.as_str())), ("hash", text(defs::hash(source))), ("source", text(source))])
    });
    map([
        ("done", Json::Bool(refused.is_none())),
        ("why", refused.map_or(Json::Null, text)),
        ("base", text(defs::hash(src))),
        ("defs", Json::List(shown.collect())),
    ])
}

fn read(module: &str, src: &str) -> Result<(File, Vec<Def>), String> {
    let (file, _) = parse(src).map_err(|d| format!("this does not parse at line {}: {}", d.at.line, d.message))?;
    let defs = defs::all(module, &file);
    Ok((file, defs))
}

fn ops(request: &Json) -> Result<&[Json], String> {
    if let Some(Json::List(ops)) = request.get("ops") { Ok(ops) } else { Err("a request is `{\"base\": …, \"ops\": […]}`".into()) }
}

/// One operation as a change to the text, and the number of the definition it is in.
fn change(src: &str, file: &File, defs: &[Def], op: &Json) -> Result<(Edit, Option<usize>), String> {
    let field = |key: &str| op.str(key).ok_or(format!("this operation needs `{key}`"));
    let imported = |name: &str| file.imports.iter().any(|i| i.text() == name);
    let kind = field("op")?;
    match kind {
        "add_import" | "remove_import" => {
            let (name, add) = (field("name")?, kind == "add_import");
            if imported(name) == add {
                return Err(format!("`{name}` is {} imported", if add { "already" } else { "not" }));
            }
            let make = if add { Edit::AddImport } else { Edit::RemoveImport };
            Ok((make(name.into()), None))
        }
        "replace_body" | "replace_text" => {
            let name = field("def")?;
            let mut found = defs.iter().enumerate().filter(|d| d.1.name == name);
            let (Some((i, def)), None) = (found.next(), found.next()) else { return Err(format!("there is not exactly one `{name}` here")) };
            let whole = &src[def.at.start..def.at.end];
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
            Ok((edit, Some(i)))
        }
        _ => Err(format!("there is no operation `{kind}`")),
    }
}
