//! How large types are, how many a type is made of, and how many copies of generic functions a program needs. Each has a
//! limit, so that whatever is accepted can also be built.

use std::collections::{HashMap, HashSet};

use crate::ast::{ItemKind, Span};
use crate::check::impl_types;
use crate::diag::Diag;
use crate::emit;
use crate::hir::{Callee, Ex, ExKind, Func, Program};
use crate::types::{ShapeTy, Sig, Ty, World, bind_args, impl_module};

/// A quarter of the smallest stack that a thread of ours has, `WAVE_STACK` in a library.
pub const MOST_BYTES: u128 = 16 << 20;
/// All are counted, not how deep they nest, since two inside each other double at every step.
pub const MOST_TYPES: usize = 256;
const MOST_COPIES: usize = 10_000;

/// Bytes and alignment of what the C backend has a type of its own for, on a machine of 64 bits. `WAVE_SIZED` in the C
/// compares what follows from them with what Clang says.
const SIZES: &[(&str, u128, u128)] = &[
    ("bool", 1, 1), ("unit", 1, 1), ("i8", 1, 1), ("u8", 1, 1), ("i16", 2, 2), ("u16", 2, 2), ("i32", 4, 4), ("u32", 4, 4),
    ("i64", 8, 8), ("u64", 8, 8), ("f32", 4, 4), ("f64", 8, 8), ("handle", 8, 4), ("clock.duration", 8, 8),
    ("c_char", 1, 1), ("c_short", 2, 2), ("c_ushort", 2, 2), ("c_int", 4, 4), ("c_uint", 4, 4), ("c_long", 8, 8),
    ("c_ulong", 8, 8), ("c_longlong", 8, 8), ("c_ulonglong", 8, 8), ("c_size", 8, 8),
    ("string", 24, 8), ("vec", 24, 8), ("store", 24, 8), ("buf", 24, 8), ("ringbuf", 32, 8), ("blob", 24, 8), ("map", 48, 8), ("pool", 56, 8),
    ("box", 8, 8), ("cptr", 8, 8), ("dyn", 16, 8), ("str", 16, 8), ("cstr", 16, 8), ("slice", 16, 8), ("slice.gap", 32, 8),
    ("fs.file", 48, 8), ("fs.temp_file", 24, 8), ("fs.appended", 4, 4), ("net.reading", 4, 4), ("net.writing", 4, 4), ("net.listener", 4, 4),
    ("rand.repeatable", 32, 8), ("simd.u8x16", 16, 8), ("proc.child", 8, 8), ("signal", 24, 8),
    ("channel.sender", 8, 8), ("channel.receiver", 8, 8), ("channel.slot", 8, 8),
];
/// `PADDED - 1` in the C.
const ROOM: u128 = 127;

/// How many types `ty` is made of.
pub fn count(ty: &Ty) -> usize {
    match ty {
        Ty::Named(_, args) => 1 + args.iter().map(count).sum::<usize>(),
        Ty::Fn(f) => 1 + f.params.iter().map(|p| count(&p.1)).sum::<usize>() + count(&f.ret) + f.fails.iter().map(count).sum::<usize>(),
        Ty::Param(_) | Ty::Int(_) | Ty::Never => 1,
    }
}

pub struct Sizes<'w> {
    w: &'w World,
    /// The least that anything takes: a byte in C, and a whole `Value` in the interpreter.
    least: u128,
    known: HashMap<String, (u128, u128)>,
    /// What was looked at, with all that is behind a pointer in it.
    seen: HashSet<String>,
}

impl<'w> Sizes<'w> {
    pub fn new(w: &'w World) -> Self {
        Sizes { w, least: 1, known: HashMap::new(), seen: HashSet::new() }
    }

    /// What values take where nothing is smaller than `least` bytes.
    pub fn of_values(w: &'w World, least: usize) -> Self {
        Sizes { least: least as u128, ..Sizes::new(w) }
    }

    /// One after the other, as C does it.
    fn row(&mut self, parts: &[Ty], room: u128) -> (u128, u128) {
        let (mut end, mut most) = (0u128, 1);
        for ty in parts {
            let (size, align) = self.layout(ty);
            end = up(end, align).saturating_add(size);
            most = most.max(align);
        }
        (up(end.saturating_add(room), most), most)
    }

    /// The size and the alignment of a value. A type parameter that stands for nothing yet counts nothing.
    pub fn layout(&mut self, ty: &Ty) -> (u128, u128) {
        let (name, args) = match ty {
            Ty::Named(name, args) => (name.as_str(), args),
            Ty::Fn(f) if f.pointer => return (8, 8),
            Ty::Fn(f) if f.needs.iter().flatten().any(|n| crate::types::pauses(n)) => return (24, 8),
            Ty::Fn(_) => return (16, 8),
            Ty::Param(_) | Ty::Int(_) | Ty::Never => return (0, 1),
        };
        if let Some((_, size, align)) = SIZES.iter().find(|s| s.0 == name) {
            return ((*size).max(self.least), *align);
        }
        if let ("array", [of, n]) = (name, &args[..]) {
            let (size, align) = self.layout(of);
            // C has no array without elements.
            let n = if let Ty::Int(n) = n { (*n).max(1) as u128 } else { 1 };
            return (size.saturating_mul(n), align);
        }
        if name == "atomic" {
            return self.layout(&args[0]);
        }
        // The word of `src/mutex.h`, and behind it what it guards.
        if name == "mutex" {
            let (size, align) = self.layout(&args[0]);
            let most = align.max(4);
            return (up(up(4, align).saturating_add(size), most), most);
        }
        let key = ty.to_string();
        if let Some(known) = self.known.get(&key) {
            return *known;
        }
        let size = self.program(ty, name);
        self.known.insert(key, size);
        size
    }

    fn program(&mut self, ty: &Ty, name: &str) -> (u128, u128) {
        if let Some(fields) = self.w.fields(ty) {
            let fields: Vec<Ty> = fields.into_iter().map(|f| f.1).collect();
            let (size, align) = self.row(&fields, if name == "atomic.padded" { ROOM } else { 0 });
            return (size.max(self.least), align);
        }
        if matches!(self.w.types.get(name), Some(t) if matches!(t.shape, ShapeTy::Id)) {
            return (self.least.max(4), 4);
        }
        let mut variants: Vec<Vec<Ty>> = self.w.variants(ty).into_iter().map(|v| v.3).collect();
        // A union has each of its enums whole.
        if let Ty::Named(_, all) = ty && name == "one_of" {
            variants = all.iter().map(|t| vec![t.clone()]).collect();
        }
        let tag = if self.w.null_box(ty).is_some() { 0 } else if variants.len() > 256 { 4 } else { 1 };
        let rows: Vec<(u128, u128)> = variants.iter().map(|v| self.row(v, 0)).collect();
        let (size, align) = (rows.iter().map(|r| r.0).max().unwrap_or(0), rows.iter().map(|r| r.1).max().unwrap_or(1));
        let most = align.max(tag).max(1);
        (up(up(tag, align).saturating_add(size), most).max(self.least), most)
    }

    /// The part of a `ty` that is too large by itself, or all of it.
    fn smallest(&mut self, ty: Ty) -> Ty {
        let of = match &ty {
            Ty::Named(name, args) if ["array", "atomic", "mutex"].contains(&name.as_str()) => vec![args[0].clone()],
            _ => self.w.fields(&ty).into_iter().flatten().map(|f| f.1).chain(self.w.variants(&ty).into_iter().flat_map(|v| v.3)).collect(),
        };
        match of.into_iter().find(|t| self.layout(t).0 > MOST_BYTES) {
            Some(part) => self.smallest(part),
            None => ty,
        }
    }

    /// The first type that is too large, of `ty` and all that it holds or leads to.
    pub fn too_large(&mut self, ty: &Ty) -> Option<Ty> {
        let mut todo = vec![ty.clone()];
        while let Some(ty) = todo.pop() {
            if let Ty::Fn(f) = &ty {
                todo.extend(f.params.iter().map(|p| &p.1).chain([&f.ret]).chain(&f.fails).cloned());
            }
            let Ty::Named(name, args) = &ty else { continue };
            // Most are plain names, and what a name stands for does not change.
            if args.is_empty() && !self.w.types.contains_key(name) || !self.seen.insert(ty.to_string()) {
                continue;
            }
            if count(&ty) > MOST_TYPES {
                return Some(ty);
            }
            if self.layout(&ty).0 > MOST_BYTES {
                return Some(self.smallest(ty));
            }
            // What a `handle` or an end of a channel stands for is elsewhere, and may be larger without end.
            if !self.w.types.contains_key(name) && emit::named(name).is_none() {
                todo.extend(args.iter().cloned());
            }
            todo.extend(self.w.fields(&ty).into_iter().flatten().map(|f| f.1));
            todo.extend(self.w.variants(&ty).into_iter().flat_map(|v| v.3));
        }
        None
    }
}

fn up(n: u128, align: u128) -> u128 {
    n.div_ceil(align).saturating_mul(align)
}

/// Why nobody may have a `ty`.
pub fn why(w: &World, ty: &Ty) -> String {
    let parts = count(ty);
    if parts > MOST_TYPES {
        return format!("a type may be made of {MOST_TYPES} others, and this one of {parts}");
    }
    let bytes = Sizes::new(w).layout(ty).0;
    let shown = if bytes >= u128::MAX / 2 { "more bytes than anyone can count".into() } else { format!("{bytes} bytes") };
    format!("a `{ty}` takes {shown}, and {MOST_BYTES} is the most for one value")
}

/// Code that is there once for each choice of `types`.
struct Copy<'a> {
    name: String,
    at: Span,
    parts: Vec<&'a Ex>,
    /// The types of what has no expression of its own.
    others: Vec<&'a Ty>,
    types: HashMap<String, Ty>,
}

impl<'a> Copy<'a> {
    fn of(f: &'a Func, types: HashMap<String, Ty>) -> Self {
        let mut parts = f.body.exprs();
        f.clauses().chain(f.examples.iter().map(|e| &e.value)).for_each(|c| c.walk(&mut |x| parts.push(x)));
        Copy { name: f.name.clone(), at: f.at, parts, others: f.locals.iter().map(|l| &l.ty).chain([&f.sig.ret]).chain(&f.sig.fails).collect(), types }
    }
}

/// What of a program is too large to be built: its first type for each place, or that it needs too many copies of its functions.
pub fn limits(w: &World, p: &Program) -> Vec<Diag> {
    let (mut sizes, mut found) = (Sizes::new(w), Vec::new());
    let said = |def: &str, d: Diag| Diag { def: def.into(), ..d };
    for item in w.source.parts.iter().flat_map(|p| &p.file.items) {
        let ItemKind::Type(t) = &item.kind else { continue };
        let own = Ty::named(&w.mine(&t.name));
        // One that is too large only because of another type of the program is not told of.
        let at_fault = |ty: &Ty| *ty == own || !matches!(ty, Ty::Named(n, args) if args.is_empty() && w.types.contains_key(n));
        if let Some(ty) = sizes.too_large(&own).filter(|ty| t.generics.is_empty() && at_fault(ty)) {
            found.push(said(&t.name.text, Diag::new("E0104", t.name.at, why(w, &ty))));
        }
    }
    if !found.is_empty() {
        return found;
    }
    let functions: HashMap<(&str, &str), &Func> = p.fns.iter().map(|f| ((f.module.as_str(), f.name.as_str()), f)).collect();
    let mut todo: Vec<Copy> = p.fns.iter().filter(|f| f.sig.generics.is_empty()).map(|f| Copy::of(f, HashMap::new())).collect();
    todo.extend(p.tests.iter().map(|(name, at, locals, body)| Copy { name: format!("test \"{name}\""), at: *at, parts: body.exprs(), others: locals.iter().map(|l| &l.ty).collect(), types: HashMap::new() }));
    let values = p.consts.iter().chain(&p.invariants);
    todo.extend(values.map(|(name, locals, value)| {
        let mut parts = Vec::new();
        value.walk(&mut |x| parts.push(x));
        Copy { name: name.clone(), at: value.at, parts, others: locals.iter().map(|l| &l.ty).collect(), types: HashMap::new() }
    }));
    let mut copies: HashSet<(*const Func, Vec<String>)> = HashSet::new();
    while let Some(code) = todo.pop() {
        let real = |ty: &Ty| if code.types.is_empty() { ty.clone() } else { ty.with(&code.types) };
        let types = code.others.iter().map(|ty| (code.at, *ty)).chain(code.parts.iter().map(|x| (x.at, &x.ty)));
        if let Some((at, ty)) = types.into_iter().find_map(|(at, ty)| Some((at, sizes.too_large(&real(ty))?))) {
            found.push(said(&code.name, Diag::new("E0104", at, why(w, &ty))));
            continue;
        }
        for x in &code.parts {
            for (f, types) in called(w, &functions, x, &real) {
                if let Some(ty) = types.iter().find_map(|ty| sizes.too_large(ty)) {
                    found.push(said(&code.name, Diag::new("E0104", x.at, why(w, &ty))));
                    return found;
                }
                if types.is_empty() || !copies.insert((f, types.iter().map(Ty::to_string).collect())) {
                    continue;
                }
                if copies.len() > MOST_COPIES {
                    let mut d = Diag::new("E0126", x.at, format!("the calls of generic functions that lead here need more than {MOST_COPIES} of them, each for other types"));
                    d.hint("let them go on with types that stay the same");
                    found.push(said(&code.name, d));
                    return found;
                }
                todo.push(Copy::of(f, bind_args(&f.sig.generics, &types)));
            }
        }
    }
    found
}

/// The functions of the program that `x` may call by itself, with their type arguments.
fn called<'a>(w: &World, functions: &HashMap<(&str, &str), &'a Func>, x: &Ex, real: &dyn Fn(&Ty) -> Ty) -> Vec<(&'a Func, Vec<Ty>)> {
    let method = |interface: &str, sig: &Sig, types: &[Ty]| {
        let Some(Ty::Named(own, _)) = types.last() else { return None };
        let f = *functions.get(&(impl_module(interface, own).as_str(), sig.name.as_str()))?;
        Some((f, impl_types(sig, types, &f.sig)?))
    };
    match &x.kind {
        ExKind::Join(parts) => parts.iter().flat_map(|p| w.shown(&real(&p.ty))).filter_map(|own| method("show", &w.interfaces["show"][0], &[own])).collect(),
        ExKind::Dyn(value) => {
            let Ty::Named(_, of) = &x.ty else { return vec![] };
            let interface = of[0].to_string();
            let own = [real(&value.ty)];
            w.interfaces.get(&interface).into_iter().flatten().filter_map(|sig| method(&interface, sig, &own)).collect()
        }
        ExKind::Call { callee: Callee::Fn(module, name, _), types, .. } => {
            functions.get(&(module.as_str(), name.as_str())).map(|f| (*f, types.iter().map(real).collect())).into_iter().collect()
        }
        ExKind::Call { callee: Callee::Method(interface, _, sig), types, .. } => method(interface, sig, &types.iter().map(real).collect::<Vec<_>>()).into_iter().collect(),
        _ => vec![],
    }
}
