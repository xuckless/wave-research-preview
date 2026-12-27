//! `pub extern fn`: what C can call, how each part of such a signature passes, and the header that says so.

use crate::ast::{File, FnDef, FnKind, ItemKind, Kind, Mode, Span};
use crate::check::hooks;
use crate::diag::Diag;
use crate::TRAPPED;
use crate::facts::{self, Uses};
use crate::hir::{Func, Program};
use crate::types::{Class, Meets, ShapeTy, Sig, Ty, World};
use std::collections::HashSet;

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
    /// A pointer of C, which only a callback gets. See `callback::given`.
    Pointer,
}

/// `objects` is what the exports beside it give in a `box`.
pub fn passes(w: &World, objects: &[Ty], mode: Mode, ty: &Ty) -> Option<Passes> {
    let Ty::Named(name, args) = ty else { return None };
    // A name in C cannot say what a type parameter stands for, not even one that no field has.
    let plain = || w.inside(ty).iter().all(|n| w.types.get(n).is_none_or(|t| t.generics.is_empty()));
    // Nor how long what a pointer leads to stays there.
    let laid_out = |meets| w.in_c(ty, meets) && !["cstr", "option", "hook.id"].contains(&name.as_str()) && !points(w, ty) && plain();
    match mode {
        Mode::Move => (name == "box" && objects.contains(&args[0])).then_some(Passes::Back),
        Mode::Read | Mode::Mut if objects.contains(ty) => Some(Passes::Object),
        Mode::Read | Mode::Mut if !laid_out(if mode == Mode::Mut { Meets::Mut } else { Meets::Read }) => None,
        Mode::Read | Mode::Mut if name == "slice" => Some(Passes::List),
        Mode::Read | Mode::Mut => Some(if w.class(ty) == Class::Copy { Passes::Number } else { Passes::Struct }),
    }
}

/// Whether there is a pointer of C in what is passed.
fn points(w: &World, ty: &Ty) -> bool {
    w.inside(ty).iter().any(|n| n == "cptr")
}

/// Every export of the file, if a library were made of it.
fn all<'f>(file: &'f File) -> impl Iterator<Item = &'f FnDef> {
    file.items.iter().filter(|i| i.public).filter_map(|i| if let ItemKind::Fn(f) = &i.kind { Some(f) } else { None }).filter(|f| f.kind == FnKind::Extern)
}

/// The types of the program that some export of the file gives in a `box`, each once. C keeps those as pointers and knows nothing else.
pub fn objects(w: &World, file: &File) -> Vec<Ty> {
    // A number needs no box.
    let own = |ty: &Ty| matches!(ty, Ty::Named(n, _) if w.home(n).is_some() && error(w, n).is_none() && w.types.get(n).is_some_and(|t| t.generics.is_empty() && !matches!(t.kind, Kind::Extern { .. }) && !matches!(t.shape, ShapeTy::Id)));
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
                _ if points(w, ty) => "it has a pointer of C, and nothing says who ends what that leads to, or how long it is there".into(),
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
    // Each call of an export has tasks of its own, and they are gone when C calls the handler.
    if exports(p).next().is_some() {
        let made = p.fns.iter().flat_map(|f| f.body.exprs()).filter(|e| hooks(e).is_some_and(|state| w.on_tasks(state)));
        diags.extend(made.map(|e| Diag::unbuilt(e.at, "a `hook` with a `channel.sender` in its state, in a library")));
    }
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
pub const TELL_CRASHES: &str = "tell_crashes";
/// Only where some export survives one.
pub const LAST_TRAP: &str = "last_trap";
const CAME_BACK: &str = "trapped";
const OK: &str = "ok";
const LIBRARY_OWN: &[&str] = &[TRAP, ON_TRAP, TELL_CRASHES, LAST_TRAP, CAME_BACK, OK];

/// Whether a trap in the export `f` gives C a number. It has to say `fails`, so that C looks at what it gives. What tasks
/// have open is not closed by a trap, so with those it ends the process.
pub fn survives(w: &World, p: &Program, f: &Func) -> bool {
    let uses = facts::uses(w, p, f);
    error_of(&f.sig).is_some() && !f.sig.needs.iter().any(|n| n == "lock") && !uses.contains(&Uses::Tasks) && (uses.contains(&Uses::Traps) || trusts(w, f))
}

/// Whether some export of the library does.
pub fn any_survives(w: &World, p: &Program) -> bool {
    exports(p).any(|f| survives(w, p, f))
}

/// What C keeps that such an export may leave half changed.
pub fn lost(w: &World, p: &Program) -> Vec<Ty> {
    let changing = exports(p).filter(|f| survives(w, p, f) && facts::uses(w, p, f).contains(&Uses::Traps)).flat_map(|f| &f.sig.params);
    changing.filter(|(_, mode, ty)| *mode == Mode::Mut && w.objects.contains(ty)).map(|p| p.2.clone()).collect()
}

fn takes_lost(lost: &[Ty], f: &Func) -> bool {
    f.sig.params.iter().any(|(_, _, ty)| lost.contains(ty) || matches!(ty, Ty::Named(n, of) if n == "box" && lost.contains(&of[0])))
}

/// Whether C gives `f` pointers or lengths, which may be wrong.
fn trusts(w: &World, f: &Func) -> bool {
    let sig = &f.sig;
    sig.params.iter().any(|(_, mode, ty)| passes(w, &w.objects, *mode, ty) != Some(Passes::Number)) || error_of(sig).is_some() && !sig.ret.is("unit")
}

/// The name of a type: that of its module is in front where another file has to write it too.
fn type_name(w: &World, library: &str, ty: &Ty) -> String {
    c_name(library, &w.outside(&ty.to_string()).replace('.', "_"))
}

pub fn free_of(w: &World, library: &str, ty: &Ty) -> String {
    type_name(w, library, ty) + "_free"
}

/// Every name of a function that the header of `library` has, and the first export that asks for it.
pub fn seen(w: &World, p: &Program, library: &str) -> Vec<(String, Span)> {
    let first = exports(p).next().map_or(Span::default(), |f| f.at);
    let made = |ty: &Ty| exports(p).find(|f| matches!(&f.sig.ret, Ty::Named(n, of) if n == "box" && of[0] == *ty)).map_or(first, |f| f.at);
    let own = exports(p).map(|f| (c_name(library, &f.name), f.at));
    own.chain(w.objects.iter().map(|ty| (free_of(w, library, ty), made(ty)))).chain([ON_TRAP, TELL_CRASHES, LAST_TRAP].map(|n| (c_name(library, n), first))).collect()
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

/// The first export whose name in C the runtime has already, in the code `c` of the library.
pub fn hides<'p>(p: &'p Program, library: &str, c: &str) -> Option<(&'p Func, String)> {
    let code = c.replace("\\\"", "").replace("'\"'", "");
    // What is said in quotes is no name.
    let words: HashSet<&str> = code.lines().flat_map(|l| l.split('"').step_by(2)).flat_map(|c| c.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')).collect();
    exports(p).map(|f| (f, c_name(library, &f.name))).find(|(_, name)| words.contains(name.as_str()))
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

// ---- the header

/// A number, as C writes it.
const NUMBERS: &[(&str, &str)] = &[
    ("bool", "bool"), ("i8", "int8_t"), ("i16", "int16_t"), ("i32", "int32_t"), ("i64", "int64_t"), ("u8", "uint8_t"), ("u16", "uint16_t"), ("u32", "uint32_t"),
    ("u64", "uint64_t"), ("f32", "float"), ("f64", "double"), ("c_char", "char"), ("c_short", "short"), ("c_ushort", "unsigned short"), ("c_int", "int"),
    ("c_uint", "unsigned int"), ("c_long", "long"), ("c_ulong", "unsigned long"), ("c_longlong", "long long"), ("c_ulonglong", "unsigned long long"), ("c_size", "size_t"),
];

/// Names that a parameter or field of Wave may have, and that mean something in C or C++ or in the headers that most include.
const TAKEN: &[&str] = &[
    "alignas", "alignof", "and_eq", "asm", "auto", "bitand", "bitor", "bool", "break", "case", "catch", "char", "class", "compl", "concept", "const", "consteval",
    "constexpr", "constinit", "continue", "co_await", "co_return", "co_yield", "decltype", "default", "delete", "do", "double", "dynamic_cast", "else", "enum",
    "explicit", "export", "extern", "false", "float", "for", "friend", "goto", "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept", "not",
    "not_eq", "nullptr", "operator", "or", "or_eq", "private", "protected", "public", "register", "reinterpret_cast", "requires", "restrict", "return", "short",
    "signed", "sizeof", "static", "static_assert", "static_cast", "struct", "switch", "template", "this", "thread_local", "throw", "true", "try", "typedef",
    "typeid", "typename", "typeof", "typeof_unqual", "union", "unsigned", "using", "virtual", "void", "volatile", "while", "xor", "xor_eq", "and",
    "errno", "stdin", "stdout", "stderr", "assert", "linux", "unix", "i386", "near", "far", "interface", "small",
];

/// `name`, or with an end of its own where C would not take it. What ends in `_t` may be a type.
fn free_name(library: &str, name: &str, taken: &[String]) -> String {
    let mut out = name.to_string();
    while TAKEN.contains(&out.as_str()) || out.ends_with("_t") || out.starts_with(&format!("{library}_")) || taken.contains(&out) {
        out.push('_');
    }
    out
}

/// A type as the header has it. An array is written behind the name.
fn written(w: &World, library: &str, ty: &Ty) -> String {
    match NUMBERS.iter().find(|n| ty.is(n.0)) {
        Some((_, c)) => c.to_string(),
        None => type_name(w, library, ty),
    }
}

/// `ty name` in C.
fn field(w: &World, library: &str, ty: &Ty, name: &str) -> String {
    match ty {
        Ty::Named(n, of) if n == "array" => field(w, library, &of[0], &format!("{name}[{}]", of[1])),
        ty => format!("{} {name}", written(w, library, ty)),
    }
}

fn type_of(w: &World, library: &str, ty: &Ty) -> String {
    let name = type_name(w, library, ty);
    if w.objects.contains(ty) {
        return format!("/* Belongs to the library. End it with {}. */\ntypedef struct {name} {name};\n", free_of(w, library, ty));
    }
    match w.fields(ty) {
        Some(fields) => {
            let mut taken = Vec::new();
            let fields: String = fields.iter().map(|(n, t)| {
                taken.push(free_name(library, n, &taken));
                format!("  {};\n", field(w, library, t, taken.last().unwrap()))
            }).collect();
            format!("typedef struct {{\n{fields}}} {name};\n")
        }
        None => {
            let variants = error(w, &ty.to_string()).unwrap_or_default();
            let rows: Vec<String> = variants.iter().enumerate().map(|(i, v)| format!("{name}_{v} = {}", i + 1)).collect();
            format!("typedef enum {{ {} }} {name};\n", rows.join(", "))
        }
    }
}

fn function(w: &World, p: &Program, library: &str, f: &Func) -> String {
    let mut taken = Vec::new();
    for (name, ..) in &f.sig.params {
        taken.push(free_name(library, name, &taken));
    }
    let mut list = vec![];
    for (i, (_, mode, ty)) in f.sig.params.iter().enumerate() {
        let (own, read) = (taken[i].clone(), if *mode == Mode::Read { "const " } else { "" });
        let how = passes(w, &w.objects, *mode, ty).expect("the checker looked at it");
        let of = if let Ty::Named(_, of) = ty { of.first() } else { None };
        list.push(match how {
            Passes::Number => format!("{} {own}", written(w, library, ty)),
            Passes::Pointer => unreachable!("only a callback gets one"),
            Passes::Struct | Passes::Object => format!("{read}{} *{own}", written(w, library, ty)),
            Passes::Back => format!("{} *{own}", written(w, library, of.expect("a box"))),
            Passes::List => {
                taken.push(free_name(library, &format!("{}_len", f.sig.params[i].0), &taken));
                format!("{read}{} *{own}, int64_t {}", written(w, library, of.expect("a slice")), taken.last().unwrap())
            }
        });
    }
    let mut notes = Vec::new();
    let gives = match &f.sig.ret {
        Ty::Named(n, of) if n == "box" => {
            notes.push(format!("free with {}", free_of(w, library, &of[0])));
            format!("{} *", written(w, library, &of[0]))
        }
        ty if ty.is("unit") => "void ".into(),
        ty => written(w, library, ty) + " ",
    };
    let fails = error_of(&f.sig);
    if fails.is_some() && gives != "void " {
        list.push(format!("{gives}*{}", free_name(library, "out", &taken)));
    }
    let back = survives(w, p, f);
    let traps = match (facts::uses(w, p, f).contains(&Uses::Traps), takes_lost(&lost(w, p), f)) {
        (true, _) => "",
        (false, true) => "on a null pointer, an impossible length or a lost object",
        (false, false) => "on a null pointer or an impossible length",
    };
    notes.extend(fails.as_ref().map(|e| {
        let (e, ok) = (type_name(w, library, e), c_name(library, OK));
        if back { format!("gives a {e}, {ok}, or {} {}", c_name(library, CAME_BACK), if traps.is_empty() { "after a trap" } else { traps }) } else { format!("gives a {e} or {ok}") }
    }));
    if f.sig.needs.iter().any(|n| n == "suspend") {
        notes.push("comes back when all is done".into());
    }
    if !back && traps.is_empty() {
        notes.push("may trap".into());
    } else if !back && trusts(w, f) {
        notes.push(format!("traps only {traps}"));
    }
    let list = if list.is_empty() { "void".into() } else { list.join(", ") };
    let note = if notes.is_empty() { String::new() } else { format!("/* {}{}. */\n", notes[0][..1].to_uppercase(), &notes.join("; ")[1..]) };
    format!("{note}{}{}({list});\n", if fails.is_some() { "int32_t " } else { &gives }, c_name(library, &f.name))
}

/// What C and C++ include to call the library. `from` is the file it was built from, and `also` what a linker needs with the
/// static one.
pub fn header(w: &World, p: &Program, library: &str, from: &str, also: Option<&str>) -> String {
    let guard = format!("WAVE_{}_H", library.to_uppercase());
    let types: String = types(w, p).iter().filter(|ty| !NUMBERS.iter().any(|n| ty.is(n.0))).map(|ty| type_of(w, library, ty)).collect();
    let back = any_survives(w, p);
    let trapped = if back { format!(", {} = -1", c_name(library, CAME_BACK)) } else { String::new() };
    let ok = if exports(p).any(|f| error_of(&f.sig).is_some()) { format!("enum {{ {} = 0{trapped} }};\n", c_name(library, OK)) } else { String::new() };
    let functions: String = exports(p).map(|f| function(w, p, library, f)).collect();
    let frees: String = w.objects.iter().map(|ty| format!("{}void {}({} *it);\n", if w.nests(ty) { "/* May trap, if it nests too deep for the stack. */\n" } else { "" }, free_of(w, library, ty), written(w, library, ty))).collect();
    let also = also.map_or(String::new(), |l| format!("/* A program with lib{library}.a is linked with {l} as well. */\n"));
    let [trap, on_trap, tell_crashes, last_trap, came_back] = [TRAP, ON_TRAP, TELL_CRASHES, LAST_TRAP, CAME_BACK].map(|n| c_name(library, n));
    let ends = if back {
        format!(
            "A trap in a function that gives {came_back} ends that call alone. What it held is never freed. An object that it was\n   changing is lost: whoever is given it later traps, and to free it does nothing. Any other trap ends the process, with the exit\n   \
             code {TRAPPED}. Before either it calls `hook`, if there is one, on the thread that trapped. A trap in there ends the process at once."
        )
    } else {
        format!("A trap ends the process, with the exit code {TRAPPED}. Before that it calls `hook`, if there is one, on the thread that trapped.")
    };
    let last = if back { format!("/* The last trap of this thread that gave {came_back}, or null. It is there until the next one. */\nconst {trap} *{last_trap}(void);\n") } else { String::new() };
    format!(
        "/* Written by `wave build --lib` from {from}. Do not edit. */\n{also}#ifndef {guard}\n#define {guard}\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\
         #ifdef __cplusplus\nextern \"C\" {{\n#endif\n\n{ok}{types}\n{functions}{frees}\n\
         /* {ends} */\n\
         typedef struct {{ const char *message, *file; uint32_t line, column; }} {trap};\nvoid {on_trap}(void (*hook)(const {trap} *trap));\n{last}\n\
         /* From then on a crash in here says on stderr where it was, and in which C. Whoever listened for it before hears of it afterwards. */\n\
         void {tell_crashes}(void);\n\n\
         #ifdef __cplusplus\n}}\n#endif\n#endif\n"
    )
}
