//! `extern fn` without `pub`: what C calls back, what the state behind a `hook` may be, and what an `extern "c"` says of a
//! function that it takes.

use crate::ast::{File, FnKind, ItemKind, Mode, Span};
use crate::diag::Diag;
use crate::export::{self, Passes};
use crate::types::{Class, FnTy, Meets, Sig, Ty, World};

/// What the type parameter `s` of an extern stands for. C gets a number for it, takes it for a `void *`, and hands it back
/// as the first argument.
#[derive(Clone, Copy, PartialEq)]
pub enum Behind {
    /// `mut s`: a value of the caller, lent for the call.
    Context,
    /// `hook.id[s]`: the state of a hook.
    State,
}

/// What a parameter of an extern, or of a function that it takes, says of a type parameter.
pub fn behind(mode: Mode, ty: &Ty) -> Option<Behind> {
    match (mode, ty) {
        (Mode::Mut, Ty::Param(_)) => Some(Behind::Context),
        (Mode::Read, Ty::Named(n, of)) if n == "hook.id" && matches!(of[0], Ty::Param(_)) => Some(Behind::State),
        _ => None,
    }
}

/// How a parameter of a callback comes from C. A pointer of C is used by giving it back, and how long it leads somewhere is
/// for the binding to say, as everywhere.
pub fn given(w: &World, mode: Mode, ty: &Ty) -> Option<Passes> {
    let pointer = match ty {
        Ty::Named(n, of) if n == "option" => of[0].is("cptr"),
        ty => ty.is("cptr"),
    };
    if pointer && mode == Mode::Read && w.class(ty) < Class::Linear {
        return Some(Passes::Pointer);
    }
    export::passes(w, &[], mode, ty)
}

fn gives(w: &World, ty: &Ty) -> bool {
    w.in_c(ty, Meets::Result) && !["cptr", "option"].iter().any(|n| ty.is(n))
}

fn word(mode: Mode) -> &'static str {
    match mode { Mode::Read => "", Mode::Mut => "mut ", Mode::Move => "move " }
}

/// What an extern may say of a function that it takes.
pub fn taken(w: &World, f: &FnTy, mode: Mode, at: Span, diags: &mut Vec<Diag>) {
    let mut refuse = |code, why: String, hint: &str| {
        let mut d = Diag::new(code, at, why);
        d.hint(hint);
        diags.push(d);
    };
    if !f.pointer || mode != Mode::Read {
        return refuse("E0801", "C has no type for a function that takes something along".into(), "write `fnptr(…)`; C calls an `extern fn`, which captures nothing");
    }
    if f.needs.is_some() {
        refuse("E0803", "C says nothing of what a function needs that it calls".into(), "leave the `needs` out: whoever passes a function to C needs what that function needs");
    }
    if !f.fails.is_empty() {
        refuse("E0803", "C does not know how a Wave function fails".into(), "let it give back a number that says how it went");
    }
    for (i, (mode, ty)) in f.params.iter().enumerate() {
        if *ty != Ty::Never && !(i == 0 && behind(*mode, ty).is_some()) && given(w, *mode, ty).is_none() {
            refuse("E0801", format!("C cannot give a `{}{ty}` to a function that it calls", word(*mode)), COMES);
        }
    }
    if !gives(w, &f.ret) {
        refuse("E0801", format!("C cannot take a `{}` from a function that it calls", f.ret), "a number, a `bool` or nothing goes back to C");
    }
}

const COMES: &str = "from C come numbers, pointers of C, `extern struct`s without a pointer inside, and a `slice` of numbers or of those; the first parameter may be `hook.id[s]`, or `mut s` for a context";

/// The only type parameter that an extern may have ties a function to what C hands back to it.
pub fn tied(sig: &Sig, diags: &mut Vec<Diag>) {
    let Some(s) = sig.generics.first() else { return };
    let handed: Vec<Behind> = sig.params.iter().filter_map(|p| behind(p.1, &p.2)).collect();
    let taken: Vec<Behind> = sig.params.iter().filter_map(|p| if let Ty::Fn(f) = &p.2 { f.params.first().and_then(|p| behind(p.0, &p.1)) } else { None }).collect();
    let why = if let Some(other) = sig.generics.get(1) {
        Some((other.name.at, "has at most one type parameter".to_string()))
    } else if let Some(b) = s.bounds.first() {
        Some((b.at, format!("knows nothing of `{}`, so it takes no bound", s.name.text)))
    } else if handed.is_empty() || handed.iter().chain(&taken).any(|b| *b != handed[0]) || handed[0] == Behind::Context && (handed.len() > 1 || taken.is_empty()) {
        Some((s.name.at, format!("has a type parameter only to tie a function to what it is called with: `f: fnptr(hook.id[{0}], …)` and `ctx: hook.id[{0}]`, or `f: fnptr(mut {0}, …)` and `ctx: mut {0}`", s.name.text)))
    } else if handed[0] == Behind::Context && sig.needs.iter().any(|n| n == "suspend") {
        Some((s.name.at, "that waits runs on another thread, where the context of this one may not be used; give it a `hook`".to_string()))
    } else { None };
    if let Some((at, why)) = why {
        diags.push(Diag::new("E0803", at, format!("a C function {why}")));
    }
}

/// What in a callback C has no way to say, and what no other thread may be given.
pub fn check(w: &World, file: &File) -> Vec<Diag> {
    let mut diags = Vec::new();
    let fns = file.items.iter().filter_map(|i| if let ItemKind::Fn(f) = &i.kind { Some((i.public, f)) } else { None });
    for (public, f) in fns.filter(|f| f.1.kind.called_back()) {
        let (h, sig) = (&f.head, &w.fns[&w.function_key(&f.head.name)]);
        let (handler, name) = (f.kind == FnKind::Handler, &sig.name);
        let mut refuse = |code, at, why: String, hint: &str| {
            let mut d = Diag::new(code, at, why);
            d.hint(hint);
            diags.push(d);
        };
        if public {
            refuse("E0806", h.name.at, format!("`{name}` has an `else`, so C calls it for a `hook`, and nobody else does"), "leave out the `pub`, or the `else` of an export");
        }
        if handler && h.params.is_empty() {
            refuse("E0806", h.name.at, format!("`{name}` has an `else`, and no state that could be in use"), "its first parameter is the state of the `hook`");
        }
        for (i, ((_, mode, ty), p)) in sig.params.iter().zip(&h.params).enumerate().filter(|(_, p)| p.0.2 != Ty::Never) {
            match (i, mode) {
                (0, Mode::Read | Mode::Mut) if handler => diags.extend(kept(w, ty, p.ty.at)),
                (0, Mode::Mut) if w.class(ty) != Class::View => {}
                _ if given(w, *mode, ty).is_some() => {}
                _ => {
                    let mut d = Diag::new("E0806", p.ty.at, format!("C cannot give a `{}{ty}` to `{name}`", word(*mode)));
                    d.hint(COMES);
                    diags.push(d);
                }
            }
        }
        let mut refuse = |at, why: &str, hint: &str| {
            let mut d = Diag::new("E0806", at, format!("a function that C calls {why}"));
            d.hint(hint);
            diags.push(d);
        };
        if let Some(r) = h.ret.as_ref().filter(|_| sig.lends.is_some() || sig.ret != Ty::Never && !gives(w, &sig.ret)) {
            let part = if sig.lends.is_some() { "part of what it was given, as a" } else { "a" };
            refuse(r.ty.at, &format!("cannot give back {part} `{}`", sig.ret), "a number, a `bool` or nothing goes back to C");
        }
        if let Some(g) = h.generics.first() {
            refuse(g.name.at, "has no type parameters", "write the types that it is called with");
        }
        if let Some(e) = h.fails.first() {
            refuse(e.at, "does not fail as others do, since C would not see it", "let it give back a number that says how it went");
        }
        if let Some(n) = h.needs.iter().find(|n| n.path.parts[0] == "suspend") {
            refuse(n.path.at, "cannot wait, since the thread is C's", "send what is to be done through a `channel.sender`, and let a task wait for it");
        }
        if let Some(n) = h.needs.iter().find(|n| handler && n.path.parts[0] == "lock") {
            refuse(n.path.at, "takes no mutex, since C may call it on the thread that holds that one", "offer what happened through a `channel.sender`, and let the program's own loop take the mutex");
        }
        // A result is an answer, so its handler has to look at the state now.
        if handler && sig.ret.is("unit") && matches!(sig.params.first(), Some((_, Mode::Mut, _))) {
            let mut d = Diag::new("lost", h.name.at, format!("what C tells `{name}` while the state is in use is lost, and nobody hears of it"));
            d.hint("let the state be a `channel.sender`, read it, and `offer` what happened to the program's own loop");
            diags.push(d);
        }
    }
    diags
}

/// What another thread could not be given.
pub(crate) const STAYS: &[(&str, &str)] = &[
    ("signal", "a `signal` belongs to the tasks of one thread"),
    ("channel.receiver", "the receiver of a channel belongs to a task; keep it, and share the `channel.sender`"),
    ("dyn", "nothing says what is in a `dyn`"),
];

/// Why another thread could not be given a `ty` to keep, as the state of a hook or what a mutex holds.
pub fn stays(w: &World, ty: &Ty) -> Option<String> {
    let inside = w.inside(ty);
    Some(match w.class(ty) {
        Class::View => "it is a reference, which ends with what it refers to".to_string(),
        Class::Linear => "it has to be used up, and whoever is last only drops it".to_string(),
        Class::Copy | Class::Owned => STAYS.iter().find(|s| inside.iter().any(|n| n == s.0))?.1.to_string(),
    })
}

/// Why `ty` cannot be the state of a hook.
fn kept(w: &World, ty: &Ty, at: Span) -> Option<Diag> {
    let why = stays(w, ty)?;
    let mut d = Diag::new("E0807", at, format!("a `{ty}` cannot be the state of a hook, which C reaches from any thread: {why}"));
    d.hint("the state is a value of its own, without references and without what must be used up");
    Some(d)
}
