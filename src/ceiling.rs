//! What the functions of a package may do and may show, by what the `wave.toml` around it say.

use crate::ast::{Effect, FnDef, ItemKind, Span};
use crate::defs;
use crate::diag::Diag;
use crate::facts;
use crate::hir::{Func, Program};
use crate::project::Project;
use crate::source::{Part, Source, short};
use crate::types::{Ty, World, covers, vouched};
use std::collections::HashSet;

/// Every effect above the ceiling of its package, once for each function that causes it, with the calls that lead there.
pub fn above(w: &World, p: &Program) -> Vec<Diag> {
    let (source, project) = (&w.source, &w.source.project);
    if project.packages.iter().all(|k| k.ceilings.is_empty()) {
        return Vec::new();
    }
    let defs = source.defs();
    let name = |f: &Func| defs::around(&defs, f.at).map_or(f.name.clone(), |d| d.name.clone());
    // The path from where the program starts says most, and then that from what others call.
    let mut fns: Vec<&Func> = p.fns.iter().collect();
    fns.sort_by_key(|f| (f.name != "main", !f.public));
    let (mut diags, mut seen) = (Vec::new(), HashSet::new());
    for f in fns {
        let home = source.part(f.at).expect("a function is in a file").package;
        let package = &project.packages[home];
        for effect in f.sig.own_needs().filter(|n| !vouched(n)) {
            let Some(ceiling) = package.above(effect) else { continue };
            let (path, last) = facts::path_to(w, p, f, effect);
            let origin = path.iter().rev().find(|g| source.part(g.at).is_some_and(|p| p.package == home) && g.sig.own_needs().any(|n| !vouched(n) && package.above(n).is_some())).unwrap_or(&f);
            let at = needs_at(source, origin, |n| covers(n, effect) || covers(effect, n));
            if !seen.insert((origin.at.start, at.start)) {
                continue;
            }
            let calls: Vec<String> = path.iter().map(|f| name(f)).chain(last).collect();
            let mut d = Diag::new("E0550", at, format!("`{effect}` is above the ceiling of `{}`: {}", package.name, calls.join(" -> ")));
            d.def = origin.name.clone();
            advice(project, home, (ceiling.by, ceiling.of), effect, &mut d);
            diags.push(d);
        }
    }
    diags
}

/// Who could allow it, and what else to do.
fn advice(project: &Project, home: usize, (by, of): (usize, usize), effect: &str, d: &mut Diag) {
    let name = |i: usize| project.packages[i].name.as_str();
    if by != of {
        let file = project.packages[by].folder.join(crate::settings::FILE);
        let along = if of == home { String::new() } else { format!(", which brings `{}` along", name(home)) };
        d.owner(format!("only the owner of the program may allow it: add \"{effect}\" to `needs` of `{}`{along}, under `[deps]` in `{}`", name(of), file.display()));
    } else if by == 0 {
        d.owner(format!("find a way without it, or ask the owner to add \"{effect}\" to `needs` of `[package]`"));
    } else {
        d.hint(format!("`{}` breaks its own word, so no setting here helps; use another version of it, and tell its author", name(home)));
    }
}

/// Where the signature of `f` asks for an effect that is `meant`.
fn needs_at(source: &Source, f: &Func, meant: impl Fn(&str) -> bool) -> Span {
    let of = |d: &FnDef| {
        let is = |e: &&Effect| meant(&e.path.text());
        (d.head.name.at == f.at).then(|| d.head.needs.iter().find(is).map(|e| e.path.at)).flatten()
    };
    let items = source.part(f.at).into_iter().flat_map(|p| &p.file.items);
    let found = items.filter_map(|item| match &item.kind {
        ItemKind::Fn(d) | ItemKind::ExternC(_, d) => of(d),
        ItemKind::Impl { fns, .. } => fns.iter().find_map(of),
        ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Interface(..) | ItemKind::Test(..) => None,
    }).next();
    found.unwrap_or(f.at)
}

/// Every type that a public module of the program's package shows to others, and that lies in a module they cannot import.
pub fn hidden(w: &World) -> Vec<Diag> {
    let source = &w.source;
    let package = &source.project.packages[0];
    let open = |part: &Part| part.package != 0 || package.opens(&source.own_name(part));
    let mut diags = Vec::new();
    for part in source.parts.iter().filter(|p| p.package == 0 && open(p)) {
        for item in part.file.items.iter().filter(|i| i.public) {
            let Some(name) = item.name() else { continue };
            let mut types = shown(w, &w.mine(name), w.fns.get(&w.function_key(name)).map(|s| &**s));
            types.sort();
            types.dedup();
            for ty in types {
                let Some(home) = w.home(&ty).and_then(|home| source.parts.iter().find(|p| p.module == home)).filter(|p| !open(p)) else { continue };
                let own = source.own_name(home);
                let mut d = Diag::new("E0129", name.at, format!("`{}` shows a `{}` to other packages, which cannot import `{own}`", name.text, w.spelled(&ty, name.at)));
                d.hint(format!("add \"{}.{own}\" to `public` in `wave.toml`, or move the type into `{}`", package.name, short(&source.own_name(part))));
                diags.push(d);
            }
        }
    }
    diags
}

/// The full names of all types and interfaces that stand in the signature of what is called `name`.
fn shown(w: &World, name: &str, sig: Option<&crate::types::Sig>) -> Vec<String> {
    let mut out = Vec::new();
    let mut add = |ty: &Ty| ty.names(&mut out);
    let mut bounds = Vec::new();
    let sigs = sig.into_iter().chain(w.interfaces.get(name).into_iter().flatten().map(|s| &**s));
    for sig in sigs {
        sig.params.iter().map(|p| &p.2).chain([&sig.ret]).chain(&sig.fails).for_each(&mut add);
        bounds.extend(sig.generics.iter().flat_map(|g| &g.bounds).map(|b| b.text()));
    }
    w.consts.get(name).into_iter().for_each(&mut add);
    if let Some(info) = w.types.get(name) {
        bounds.extend(info.generics.iter().flat_map(|g| &g.bounds).map(|b| b.text()));
        let ty = Ty::named(name);
        match w.fields(&ty) {
            Some(fields) => fields.iter().filter(|(f, _)| w.open_field(name, f)).for_each(|(_, ty)| add(ty)),
            None => info.parts().iter().for_each(add),
        }
    }
    out.extend(bounds);
    out
}
