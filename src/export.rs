//! `pub extern fn`: what C can call, how each part of such a signature passes, and the header that says so.

use crate::ast::{File, FnDef, FnKind, ItemKind, Kind, Mode, Span};
use crate::diag::Diag;
use crate::facts::{self, Uses};
use crate::hir::{Func, Program};
use crate::types::{Class, Meets, ShapeTy, Sig, Ty, World};

/// How a parameter comes from C.
#[derive(Clone, Copy, PartialEq)]
pub enum Passes {
    Number,
    /// An `extern struct`, as a pointer to it.
    Struct,
    /// A pointer and a length.
    List,
    /// What an export gave in a `box`, lent for the call.
    Object,
    /// The same, for good.
    Back,
}

/// `objects` is what the exports beside it give in a `box`.
pub fn passes(w: &World, objects: &[Ty], mode: Mode, ty: &Ty) -> Option<Passes> {
    let Ty::Named(name, args) = ty else { return None };
    let laid_out = |meets| w.in_c(ty, meets) && !["cstr", "cptr", "option"].contains(&name.as_str());
    match mode {
        Mode::Move => (name == "box" && objects.contains(&args[0])).then_some(Passes::Back),
        Mode::Read | Mode::Mut if objects.contains(ty) => Some(Passes::Object),
        Mode::Read | Mode::Mut if !laid_out(if mode == Mode::Mut { Meets::Mut } else { Meets::Read }) => None,
        Mode::Read | Mode::Mut if name == "slice" => Some(Passes::List),
        Mode::Read | Mode::Mut => Some(if w.class(ty) == Class::Copy { Passes::Number } else { Passes::Struct }),
    }
}

/// Every export of the file, if a library were made of it.
fn all<'f>(file: &'f File) -> impl Iterator<Item = &'f FnDef> {
    file.items.iter().filter(|i| i.public).filter_map(|i| if let ItemKind::Fn(f) = &i.kind { Some(f) } else { None }).filter(|f| f.kind == FnKind::Extern)
}

/// The types of the program that some export of the file gives in a `box`, each once. C keeps those as pointers and knows nothing else.
pub fn objects(w: &World, file: &File) -> Vec<Ty> {
    // A number needs no box.
    let own = |ty: &Ty| matches!(ty, Ty::Named(n, _) if w.home(n).is_some() && error(w, n).is_none() && w.types.get(n).is_some_and(|t| t.generics.is_empty() && t.kind != Kind::Extern && !matches!(t.shape, ShapeTy::Id)));
    let mut found: Vec<Ty> = Vec::new();
    for f in all(file) {
        match &w.fns[&w.function_key(&f.head.name)].ret {
            Ty::Named(n, of) if n == "box" && own(&of[0]) && w.class(&of[0]) < Class::Linear && !found.contains(&of[0]) => found.push(of[0].clone()),
            _ => {}
        }
    }
    found
}

/// What in the signatures of exports C has no way to say.
pub fn check(w: &World, file: &File, objects: &[Ty]) -> Vec<Diag> {
    let mut diags = Vec::new();
    for f in all(file) {
        let (h, sig) = (&f.head, &w.fns[&w.function_key(&f.head.name)]);
        for ((_, mode, ty), p) in sig.params.iter().zip(&h.params).filter(|((_, _, ty), _)| *ty != Ty::Never) {
            if let Some(how) = passes(w, objects, *mode, ty) {
                diags.extend(sets_private(w, how, ty, p.ty.at));
                continue;
            }
            let word = match mode { Mode::Read => "", Mode::Mut => "mut ", Mode::Move => "move " };
            let mut d = Diag::new("E0804", p.ty.at, format!("C cannot give a `{word}{ty}` to an export"));
            let hint = match ty {
                Ty::Named(n, _) if n == "str" || n == "string" => "take the text as `slice[u8]`, and check it with `string.from_bytes`".into(),
                Ty::Named(n, of) if n == "box" && *mode != Mode::Move => format!("take `{word}{}`, which is lent for the call, or `move {ty}`, which ends it", of[0]),
                _ => "C can give numbers, a `slice` of them, an `extern struct`, and what another export gave it in a `box`".into(),
            };
            d.hint(hint);
            diags.push(d);
        }
        let gives = w.in_c(&sig.ret, Meets::Result) && !["cptr", "option"].iter().any(|n| sig.ret.is(n)) || matches!(&sig.ret, Ty::Named(n, of) if n == "box" && objects.contains(&of[0]));
        if let Some(r) = h.ret.as_ref().filter(|_| !gives && sig.ret != Ty::Never) {
            let mut d = Diag::new("E0804", r.ty.at, format!("an export cannot give C a `{}`", sig.ret));
            d.hint("it can give a number, or a `box` of a type that the program declares, which holds something, has no type parameters and need not be used up; for an `extern struct` take a `mut` one and fill it in");
            diags.push(d);
        }
        let errors = |ty: &Ty| matches!(ty, Ty::Named(n, _) if error(w, n).is_some_and(|all| !all.is_empty()));
        let unsaid = [
            (h.generics.first().map(|g| g.name.at), "has no type parameters, since C could not say what they stand for"),
            (h.ret.as_ref().filter(|_| sig.lends.is_some()).map(|r| r.ty.at), "lends nothing, since C would not know for how long"),
            (h.fails.get(1).map(|p| p.at), "fails with one type, whose variants are the numbers that C gets"),
            (h.fails.first().filter(|_| h.fails.len() == 1 && sig.fails.first() != Some(&Ty::Never) && !sig.fails.first().is_some_and(errors)).map(|p| p.at), "fails with a `copy enum` of the program whose variants hold nothing, since C gets a number"),
        ];
        for (at, why) in unsaid.into_iter().filter_map(|(at, why)| Some((at?, why))) {
            diags.push(Diag::new("E0804", at, format!("an export {why}")));
        }
        if let Some(e) = &f.fallback {
            diags.push(Diag::new("E0001", e.at, "not in 0.3: an `else` behind an `extern fn`, which is for a `hook`".into()));
        }
    }
    diags
}

/// C fills in an `extern struct` field by field, so it would set those too that only the module of the type may.
fn sets_private(w: &World, how: Passes, ty: &Ty, at: Span) -> Option<Diag> {
    if ![Passes::Struct, Passes::List].contains(&how) {
        return None;
    }
    let (name, field) = w.inside(ty).into_iter().find_map(|n| {
        let fields = w.fields(&Ty::named(&n))?;
        fields.into_iter().find(|(f, _)| w.private_field(&n, f, at).is_some()).map(|(f, _)| (n, f))
    })?;
    let mut d = Diag::new("E0804", at, format!("C would set the field `{field}` of `{name}`, which is private to the module `{}`", w.home(&name)?));
    d.hint("write `pub` in front of it there, or take the parts one by one and let a public function there put them together");
    Some(d)
}

/// The variants of an error that C gets as a number: a `copy enum` of the program that holds nothing.
fn error<'w>(w: &'w World, name: &str) -> Option<Vec<&'w str>> {
    let info = w.types.get(name).filter(|t| t.kind == Kind::Copy && t.generics.is_empty() && w.home(name).is_some())?;
    let ShapeTy::Enum(variants) = &info.shape else { return None };
    variants.iter().all(|v| v.1.is_empty()).then(|| variants.iter().map(|v| v.0.as_str()).collect())
}

/// What the library exports: that of the file which `wave` was given. In any other an export is a function like all others.
pub fn exports(p: &Program) -> impl Iterator<Item = &Func> {
    p.fns.iter().filter(|f| f.module.is_empty() && f.sig.kind == FnKind::Extern)
}

/// What an export may not reach yet, with what to say.
const LATER: &[(Uses, &str)] = &[
    // Its threads would belong to the first caller, and there may be several at once.
    (Uses::AwaitPar, "an `await par for` below an export"),
    // Writing to a child that has ended raises a signal, and the signals belong to the program around the library.
    (Uses::Children, "a call of `proc` below an export"),
];

/// Exports that are right and that only a later version can run.
pub fn unbuilt(w: &World, p: &Program) -> Vec<Diag> {
    let mut diags = Vec::new();
    for f in exports(p) {
        let uses = facts::uses(w, p, f);
        diags.extend(LATER.iter().filter(|l| uses.contains(&l.0)).map(|l| Diag::unbuilt(f.at, l.1)));
        // Those are bound to the tasks of one call. What is in a `dyn` nobody can tell here.
        let kept = |ty: &Ty| w.on_tasks(ty) || p.tasks && w.holds_dyn(ty);
        if let Ty::Named(n, of) = &f.sig.ret && n == "box" && kept(&of[0]) {
            diags.push(Diag::unbuilt(f.at, "a `signal`, an end of a channel or, in a program with tasks, a `dyn` in what C keeps"));
        }
    }
    diags
}

// ---- names

/// Stands for the library's name where nobody has said it yet. No name in a program has large letters.
pub const ANY: &str = "NAME";

/// The name of `own` in a library. One that begins with the library's name already is not given it twice.
pub fn c_name(library: &str, own: &str) -> String {
    if own.strip_prefix(library).is_some_and(|rest| rest.starts_with('_')) { own.into() } else { format!("{library}_{own}") }
}

/// What a library has besides its exports.
pub const TRAP: &str = "trap";
pub const ON_TRAP: &str = "on_trap";
const OK: &str = "ok";
const LIBRARY_OWN: &[&str] = &[TRAP, ON_TRAP, OK];

/// The name of a type: that of its module is in front where another file has to write it too.
fn type_name(w: &World, library: &str, ty: &Ty) -> String {
    c_name(library, &w.outside(&ty.to_string()).replace('.', "_"))
}

pub fn free_of(w: &World, library: &str, ty: &Ty) -> String {
    type_name(w, library, ty) + "_free"
}

fn error_of(sig: &Sig) -> Option<&Ty> {
    sig.fails.first()
}

/// The types that the header of these exports speaks of, each after those it is made of.
fn types(w: &World, p: &Program) -> Vec<Ty> {
    fn add(w: &World, ty: &Ty, out: &mut Vec<Ty>) {
        let Ty::Named(name, args) = ty else { return };
        args.iter().for_each(|a| add(w, a, out));
        if !w.types.contains_key(name) || out.contains(ty) {
            return;
        }
        if !w.objects.contains(ty) {
            w.types[name].parts().iter().for_each(|t| add(w, t, out));
        }
        out.push(ty.clone());
    }
    let mut out = Vec::new();
    for f in exports(p) {
        f.sig.params.iter().map(|p| &p.2).chain([&f.sig.ret]).chain(&f.sig.fails).for_each(|ty| add(w, ty, &mut out));
    }
    out
}

/// Two things that would have one name in the header of `library`.
pub fn clashes(w: &World, p: &Program, library: &str) -> Vec<Diag> {
    let mut taken: Vec<(String, String)> = LIBRARY_OWN.iter().map(|n| (c_name(library, n), "every library has one".to_string())).collect();
    let mut diags = Vec::new();
    for f in exports(p) {
        let name = c_name(library, &f.name);
        let types = types(w, p).into_iter().flat_map(|ty| {
            let mut names = vec![(type_name(w, library, &ty), format!("the type `{ty}` has it"))];
            if w.objects.contains(&ty) {
                names.push((free_of(w, library, &ty), format!("it frees a `{ty}`")));
            }
            let variants = error(w, &ty.to_string()).unwrap_or_default();
            names.extend(variants.iter().map(|v| (format!("{}_{v}", type_name(w, library, &ty)), format!("it is the number of `{ty}.{v}`"))));
            names
        });
        let called = p.fns.iter().filter(|c| c.sig.kind == FnKind::C).map(|c| (c.name.clone(), "the program calls a C function of that name".to_string()));
        if let Some((_, why)) = taken.iter().cloned().chain(types).chain(called).find(|t| t.0 == name) {
            diags.push(Diag { def: f.name.clone(), ..Diag::new("E0805", f.at, format!("the export `{}` is called `{name}` in C, and {why}", f.name)) });
        }
        taken.push((name, format!("the export `{}` is called so too", f.name)));
    }
    // Two of these may meet as well: the type `ok`, or `a_b` and the variant `b` of `a`.
    let mut names: Vec<(String, Span)> = Vec::new();
    for ty in types(w, p) {
        let at = exports(p).find(|f| f.sig.params.iter().map(|p| &p.2).chain([&f.sig.ret]).chain(&f.sig.fails).any(|t| t.to_string().contains(&ty.to_string()))).map(|f| f.at);
        let own = type_name(w, library, &ty);
        let mut all = vec![own.clone()];
        all.extend(error(w, &ty.to_string()).unwrap_or_default().iter().map(|v| format!("{own}_{v}")));
        for name in all {
            let at = at.unwrap_or_else(|| exports(p).next().unwrap().at);
            if names.iter().any(|n| n.0 == name) || LIBRARY_OWN.iter().any(|n| c_name(library, n) == name) {
                diags.push(Diag::new("E0805", at, format!("the header would have two things called `{name}`")));
            }
            names.push((name, at));
        }
    }
    diags
}
