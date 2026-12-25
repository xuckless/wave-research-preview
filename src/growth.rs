//! Types and functions that come back to themselves with a type argument that grew. Each would need a copy for every one
//! of ever larger types.

use crate::ast::{Generic, Span};
use crate::check::impl_types;
use crate::emit;
use crate::hir::{Callee, ExKind, Program};
use crate::types::{Ty, World, impl_module};

/// A type or function, and a type parameter of it.
type Param = (String, String);

/// Where `from` becomes a part of `to`, or all of it.
pub struct Step {
    from: Param,
    to: Param,
    /// What `to` becomes. It is larger than `from`.
    grown: Option<String>,
    pub at: Span,
}

impl Step {
    pub fn owner(&self) -> &str {
        self.from.0.rsplit('.').next().unwrap()
    }

    pub fn why(&self) -> String {
        let (of, param) = &self.to;
        let of = of.rsplit('.').next().unwrap();
        format!("`{param}` of `{of}` becomes `{}` here, which leads back to `{}` with ever larger types", self.grown.as_deref().unwrap(), self.owner())
    }
}

/// The type parameters in `ty`, and whether each is inside another type.
fn named(ty: &Ty, inside: bool, out: &mut Vec<(String, bool)>) {
    match ty {
        Ty::Param(p) => out.push((p.clone(), inside)),
        Ty::Named(_, args) => args.iter().for_each(|a| named(a, true, out)),
        Ty::Fn(f) => f.params.iter().map(|p| &p.1).chain([&f.ret]).chain(&f.fails).for_each(|t| named(t, true, out)),
        Ty::Int(_) | Ty::Never => {}
    }
}

/// `owner` uses `callee` with these type arguments.
fn used(owner: &str, at: Span, callee: &str, generics: &[Generic], types: &[Ty], out: &mut Vec<Step>) {
    for (g, ty) in generics.iter().zip(types) {
        let mut names = Vec::new();
        named(ty, false, &mut names);
        out.extend(names.into_iter().map(|(p, grows)| Step { from: (owner.into(), p), to: (callee.into(), g.name.text.clone()), grown: grows.then(|| ty.to_string()), at }));
    }
}

/// Every step that grows and leads back to where it starts. A call by an interface on a type parameter is left out, because
/// nothing here says which function that is.
pub fn endless(w: &World, p: &Program, types: impl Iterator<Item = (String, Span)>) -> Vec<Step> {
    let mut steps = Vec::new();
    let holds = |n: &str| emit::named(n).is_none();
    let kept = w.kept(&holds);
    for (name, at) in types {
        // What a `handle` or an end of a channel stands for is elsewhere.
        for ty in &w.held(&name, &holds, &kept) {
            let Ty::Named(n, args) = ty else { continue };
            if let Some(t) = w.types.get(n) {
                used(&name, at, n, &t.generics, args, &mut steps);
            }
        }
    }
    for f in &p.fns {
        let mut calls = f.body.exprs();
        f.clauses().for_each(|c| c.walk(&mut |x| calls.push(x)));
        for x in calls {
            let ExKind::Call { callee, types, .. } = &x.kind else { continue };
            let owner = format!("{}.{}", f.module, f.name);
            match callee {
                Callee::Fn(module, name, sig) => used(&owner, x.at, &format!("{module}.{name}"), &sig.generics, types, &mut steps),
                Callee::Method(interface, name, sig) => {
                    let Some(Ty::Named(own, _)) = types.last() else { continue };
                    let module = impl_module(interface, own);
                    let Some(mine) = w.fns.get(&(module.clone(), name.clone())) else { continue };
                    used(&owner, x.at, &format!("{module}.{name}"), &mine.generics, &impl_types(sig, types, mine).unwrap_or_default(), &mut steps);
                }
                Callee::Value(_) => {}
            }
        }
    }
    let leads_back = |s: &Step| {
        let (mut seen, mut todo) = (Vec::new(), vec![&s.to]);
        while let Some(at) = todo.pop() {
            if !seen.contains(&at) {
                seen.push(at);
                todo.extend(steps.iter().filter(|s| s.from == *at).map(|s| &s.to));
            }
        }
        seen.contains(&&s.from)
    };
    let back: Vec<bool> = steps.iter().map(|s| s.grown.is_some() && leads_back(s)).collect();
    let mut found: Vec<Step> = steps.into_iter().zip(back).filter(|s| s.1).map(|s| s.0).collect();
    found.dedup_by_key(|s| s.at);
    found
}
