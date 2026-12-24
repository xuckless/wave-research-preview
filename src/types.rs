//! Types, signatures and what the file declares. Bodies are not looked at here.

use crate::ast::*;
use crate::diag::Diag;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Named(String, Vec<Ty>),
    Param(String),
    Fn(Rc<FnTy>),
    /// A number as a type argument, as in `array[t, 4]`.
    Int(i128),
    /// The type of an expression that never finishes.
    Never,
}

#[derive(Debug, PartialEq)]
pub struct FnTy {
    pub pointer: bool,
    pub mode: Mode,
    pub params: Vec<(Mode, Ty)>,
    pub ret: Ty,
    pub fails: Vec<Ty>,
    /// `None` when the type leaves it open.
    pub needs: Option<Vec<String>>,
}

/// How a value may be kept. Later is stricter, and a type is as strict as its strictest part.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    Copy,
    Owned,
    Linear,
    /// Second-class: passed down and named, never stored.
    View,
}

enum Builtin {
    Is(Class),
    /// As strict as its arguments, but at least this.
    Holds(Class),
    Later,
}

/// Name, number of type arguments, and how it may be kept.
const BUILTIN: &[(&str, usize, Builtin)] = &[
    ("bool", 0, Builtin::Is(Class::Copy)),
    ("unit", 0, Builtin::Is(Class::Copy)),
    ("i8", 0, Builtin::Is(Class::Copy)),
    ("i16", 0, Builtin::Is(Class::Copy)),
    ("i32", 0, Builtin::Is(Class::Copy)),
    ("i64", 0, Builtin::Is(Class::Copy)),
    ("u8", 0, Builtin::Is(Class::Copy)),
    ("u16", 0, Builtin::Is(Class::Copy)),
    ("u32", 0, Builtin::Is(Class::Copy)),
    ("u64", 0, Builtin::Is(Class::Copy)),
    ("f32", 0, Builtin::Is(Class::Copy)),
    ("f64", 0, Builtin::Is(Class::Copy)),
    ("handle", 1, Builtin::Is(Class::Copy)),
    ("option", 1, Builtin::Holds(Class::Copy)),
    ("result", 2, Builtin::Holds(Class::Copy)),
    ("array", 2, Builtin::Holds(Class::Copy)),
    ("string", 0, Builtin::Is(Class::Owned)),
    ("box", 1, Builtin::Holds(Class::Owned)),
    ("vec", 1, Builtin::Holds(Class::Owned)),
    ("map", 2, Builtin::Holds(Class::Owned)),
    ("store", 2, Builtin::Holds(Class::Owned)),
    ("pool", 1, Builtin::Holds(Class::Owned)),
    ("str", 0, Builtin::Is(Class::View)),
    ("slice", 1, Builtin::Is(Class::View)),
    ("items", 1, Builtin::Is(Class::View)),
    ("two", 1, Builtin::Is(Class::View)),
    ("view", 1, Builtin::Is(Class::View)),
    ("buf", 1, Builtin::Later),
    ("blob", 0, Builtin::Later),
    ("dyn", 1, Builtin::Later),
    ("atomic", 1, Builtin::Later),
    ("signal", 0, Builtin::Later),
    ("channel", 1, Builtin::Later),
    ("mutex", 1, Builtin::Later),
    ("conn", 0, Builtin::Later),
];

/// Effect, and whether 0.1 has it.
const EFFECTS: &[(&str, bool)] = &[
    ("alloc", true),
    ("suspend", false),
    ("par", false),
    ("lock", false),
    ("io.fs.read", true),
    ("io.fs.write", true),
    ("io.net.connect", false),
    ("io.net.listen", false),
    ("io.clock", false),
    ("io.rand", false),
    ("io.env", false),
    ("io.term", true),
    ("io.proc", false),
    ("ffi", true),
];

const LATER_MODULES: &[&str] = &["net", "clock", "rand", "env", "proc", "board", "isolate", "hook"];
const DERIVES: &[&str] = &["eq", "hash", "order", "show"];
/// Bounds the compiler knows besides the derivable ones. `int` marks a whole-number parameter.
const BOUNDS: &[&str] = &["any", "int", "number"];

#[derive(Debug)]
pub struct TypeInfo {
    pub generics: Vec<Generic>,
    pub kind: Kind,
    pub shape: ShapeTy,
    pub derives: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum ShapeTy {
    Struct(Vec<(String, Ty)>),
    Enum(Vec<(String, Vec<Ty>)>),
    Id,
}

#[derive(Debug)]
pub struct Sig {
    pub name: String,
    pub generics: Vec<Generic>,
    pub params: Vec<(String, Mode, Ty)>,
    pub ret: Ty,
    /// Set when the result is a reference: whether it is `mut`, and whether it may be absent.
    pub lends: Option<(bool, bool)>,
    pub from: Vec<String>,
    pub fails: Vec<Ty>,
    /// Failures and effects taken from a parameter or an interface method, by its written name.
    pub fails_like: Vec<String>,
    pub needs: Vec<String>,
}

#[derive(Default)]
pub struct World {
    pub types: HashMap<String, TypeInfo>,
    /// By module and name. The file's own functions are in module "".
    pub fns: HashMap<(String, String), Rc<Sig>>,
    pub consts: HashMap<String, Ty>,
    pub interfaces: HashMap<String, Vec<Rc<Sig>>>,
    pub modules: Vec<String>,
}

pub fn unit() -> Ty {
    Ty::Named("unit".into(), Vec::new())
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let list = |ts: &[Ty]| ts.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ");
        match self {
            Ty::Named(n, args) if args.is_empty() => write!(f, "{n}"),
            Ty::Named(n, args) => write!(f, "{n}[{}]", list(args)),
            Ty::Param(n) => write!(f, "{n}"),
            Ty::Int(n) => write!(f, "{n}"),
            Ty::Never => write!(f, "never"),
            Ty::Fn(t) => {
                let params: Vec<Ty> = t.params.iter().map(|p| p.1.clone()).collect();
                write!(f, "{}({}) -> {}", if t.pointer { "fnptr" } else { "fn" }, list(&params), t.ret)
            }
        }
    }
}

/// Reads the library, then the file. Every problem found is returned; the world is usable for what was fine.
pub fn collect(file: &File) -> (World, Vec<Diag>) {
    let (std, _) = crate::parse::parse(include_str!("std.wave")).expect("std.wave parses");
    let mut w = World::default();
    let mut diags = Vec::new();
    w.declare(&std, &mut diags);
    for item in &std.items {
        if let ItemKind::Interface(module, heads) = &item.kind {
            w.modules.push(module.text.clone());
            for head in heads {
                let sig = w.sig(head, &mut diags);
                w.fns.insert((module.text.clone(), head.name.text.clone()), Rc::new(sig));
            }
        }
    }
    assert!(diags.is_empty(), "std.wave: {diags:?}");
    w.declare(file, &mut diags);
    for path in &file.imports {
        let name = path.text();
        if LATER_MODULES.contains(&name.as_str()) {
            diags.push(Diag::new("E0001", path.at, format!("not in 0.1: the module `{name}`")));
        } else if !w.modules.contains(&name) {
            diags.push(Diag::new("E0101", path.at, format!("there is no module `{name}`")));
        }
    }
    let mut seen: HashMap<String, Span> = HashMap::new();
    let mut define = |name: &Name, diags: &mut Vec<Diag>| {
        if let Some(first) = seen.insert(name.text.clone(), name.at) {
            let mut d = Diag::new("E0102", name.at, format!("`{}` is defined twice", name.text));
            d.because.push((first, "the first definition".into()));
            diags.push(d);
        }
    };
    // A bound may name an interface declared further down.
    for item in &file.items {
        if let ItemKind::Interface(name, _) = &item.kind {
            w.interfaces.insert(name.text.clone(), Vec::new());
        }
    }
    for item in &file.items {
        match &item.kind {
            ItemKind::Type(t) => define(&t.name, &mut diags),
            ItemKind::Const(name, ty, _) => {
                define(name, &mut diags);
                let ty = w.ty(ty, &[], &mut diags);
                w.consts.insert(name.text.clone(), ty);
            }
            ItemKind::Interface(name, heads) => {
                define(name, &mut diags);
                // `self` is the implementing type, so it acts as one more type parameter.
                let this = Generic { name: Name { at: name.at, text: "self".into() }, bounds: Vec::new() };
                let with_self = |h: &Head| Head { generics: h.generics.iter().cloned().chain([this.clone()]).collect(), ..h.clone() };
                let sigs = heads.iter().map(|h| Rc::new(w.sig(&with_self(h), &mut diags))).collect();
                w.interfaces.insert(name.text.clone(), sigs);
            }
            ItemKind::Fn(FnDef { head, .. }) | ItemKind::ExternC(head) => {
                define(&head.name, &mut diags);
                let sig = w.sig(head, &mut diags);
                w.fns.insert((String::new(), head.name.text.clone()), Rc::new(sig));
            }
            // The body checker compares these with their interface.
            ItemKind::Impl { .. } | ItemKind::Test(..) => {}
        }
    }
    (w, diags)
}

impl World {
    /// Types may refer to each other in any order, so names go in before shapes.
    fn declare(&mut self, file: &File, diags: &mut Vec<Diag>) {
        let defs: Vec<&TypeDef> = file.items.iter().filter_map(|i| if let ItemKind::Type(t) = &i.kind { Some(t) } else { None }).collect();
        for t in &defs {
            if BUILTIN.iter().any(|b| b.0 == t.name.text) {
                diags.push(Diag::new("E0102", t.name.at, format!("`{}` is a built-in type", t.name.text)));
            }
            let derives = t.derives.iter().map(|d| d.text.clone()).collect();
            self.types.insert(t.name.text.clone(), TypeInfo { generics: t.generics.clone(), kind: t.kind, shape: ShapeTy::Id, derives });
        }
        for t in &defs {
            let mut parts = |at: &Type| {
                let ty = self.ty(at, &t.generics, diags);
                if self.class(&ty) == Class::View {
                    diags.push(Diag::new("E0201", at.at, format!("`{ty}` is a reference and cannot be stored; keep an owned value, an id or a span")));
                }
                ty
            };
            let shape = match &t.shape {
                Shape::Struct(fields) => ShapeTy::Struct(fields.iter().map(|(n, ty)| (n.text.clone(), parts(ty))).collect()),
                Shape::Enum(variants) => ShapeTy::Enum(variants.iter().map(|(n, tys)| (n.text.clone(), tys.iter().map(&mut parts).collect())).collect()),
                Shape::Id => ShapeTy::Id,
            };
            self.types.get_mut(&t.name.text).unwrap().shape = shape;
            for d in t.derives.iter().filter(|d| !DERIVES.contains(&d.text.as_str())) {
                diags.push(Diag::new("E0101", d.at, format!("`{}` cannot be derived; there are eq, hash, order and show", d.text)));
            }
        }
        // Sizes first: the class of a type that holds itself is never reached.
        let endless: Vec<&&TypeDef> = defs.iter().filter(|t| self.holds_inline(&t.name.text, &t.name.text, &mut Vec::new())).collect();
        for t in &endless {
            diags.push(Diag::new("E0104", t.name.at, format!("`{}` contains itself, so it has no size; put a `box` or an id in between", t.name.text)));
        }
        for t in defs.iter().filter(|t| t.kind == Kind::Copy && endless.is_empty()) {
            for part in self.parts(&t.name.text) {
                if self.class(&part) != Class::Copy {
                    diags.push(Diag::new("E0202", t.name.at, format!("`{}` is `copy` but holds a `{part}`, which is not", t.name.text)));
                }
            }
        }
    }

    fn parts(&self, name: &str) -> Vec<Ty> {
        match self.types.get(name).map(|t| &t.shape) {
            Some(ShapeTy::Struct(fields)) => fields.iter().map(|f| f.1.clone()).collect(),
            Some(ShapeTy::Enum(variants)) => variants.iter().flat_map(|v| v.1.clone()).collect(),
            Some(ShapeTy::Id) | None => Vec::new(),
        }
    }

    fn holds_inline(&self, name: &str, target: &str, seen: &mut Vec<String>) -> bool {
        const INLINE: &[&str] = &["option", "result", "array"];
        let mut todo = self.parts(name);
        while let Some(ty) = todo.pop() {
            let Ty::Named(n, args) = ty else { continue };
            if n == target {
                return true;
            }
            if INLINE.contains(&n.as_str()) {
                todo.extend(args);
            } else if self.types.contains_key(&n) && !seen.contains(&n) {
                seen.push(n.clone());
                if self.holds_inline(&n, target, seen) {
                    return true;
                }
            }
        }
        false
    }

    pub fn class(&self, ty: &Ty) -> Class {
        self.class_within(ty, &mut Vec::new())
    }

    /// `open` holds the types being looked at, since a tree reaches itself through a box.
    fn class_within(&self, ty: &Ty, open: &mut Vec<String>) -> Class {
        let Ty::Named(name, args) = ty else {
            return match ty {
                Ty::Fn(f) if !f.pointer => Class::View,
                Ty::Param(_) => Class::Owned,
                Ty::Fn(_) | Ty::Int(_) | Ty::Never | Ty::Named(..) => Class::Copy,
            };
        };
        let of_args = args.iter().map(|a| self.class_within(a, open)).max().unwrap_or(Class::Copy);
        if let Some((_, _, b)) = BUILTIN.iter().find(|b| b.0 == name) {
            return match b {
                Builtin::Is(c) => *c,
                Builtin::Holds(c) => of_args.max(*c),
                Builtin::Later => Class::Owned,
            };
        }
        let Some(info) = self.types.get(name) else { return Class::Owned };
        if open.contains(name) {
            return Class::Owned;
        }
        open.push(name.clone());
        let least = match (info.kind, &info.shape) {
            (_, ShapeTy::Id) | (Kind::Copy, _) => Class::Copy,
            (Kind::Linear, _) => Class::Linear,
            (Kind::Plain | Kind::Extern, _) => Class::Owned,
        };
        let inner = self.parts(name).iter().map(|p| self.class_within(p, open)).max().unwrap_or(Class::Copy);
        open.pop();
        // A second-class field was already reported where it is declared.
        least.max(inner.min(Class::Linear)).max(of_args.min(Class::Linear))
    }

    pub fn ty(&self, t: &Type, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        match &t.kind {
            TypeKind::Int(n) => Ty::Int(*n),
            TypeKind::Fn(f) => {
                let mut one = |t: &Type| self.ty(t, generics, diags);
                let params = f.params.iter().map(|(m, t)| (*m, one(t))).collect();
                let ret = f.ret.as_ref().map_or_else(unit, one);
                if self.class(&ret) == Class::View {
                    diags.push(Diag::new("E0201", t.at, "a function type may not return a reference".into()));
                }
                let fails = f.fails.iter().map(|p| self.ty(&path_type(p), generics, diags)).collect();
                let needs = f.needs.as_ref().map(|ps| ps.iter().filter_map(|p| self.effect(p, &[], diags)).collect());
                Ty::Fn(Rc::new(FnTy { pointer: f.pointer, mode: f.mode, params, ret, fails, needs }))
            }
            TypeKind::Path(parts, args) => {
                let name = parts.join(".");
                let args: Vec<Ty> = args.iter().map(|a| self.ty(a, generics, diags)).collect();
                if generics.iter().any(|g| g.name.text == name) && args.is_empty() {
                    return Ty::Param(name);
                }
                let arity = if let Some((_, n, b)) = BUILTIN.iter().find(|b| b.0 == name) {
                    match b {
                        Builtin::Later => diags.push(Diag::new("E0001", t.at, format!("not in 0.1: the type `{name}`"))),
                        Builtin::Is(_) | Builtin::Holds(_) => {}
                    }
                    *n
                } else if let Some(info) = self.types.get(&name) {
                    info.generics.len()
                } else {
                    diags.push(Diag::new("E0101", t.at, format!("there is no type `{name}`")));
                    return Ty::Never;
                };
                if arity != args.len() {
                    diags.push(Diag::new("E0103", t.at, format!("`{name}` takes {arity} type arguments, and here are {}", args.len())));
                    return Ty::Never;
                }
                for a in args.iter().filter(|a| self.class(a) == Class::View && name != "items" && name != "view") {
                    diags.push(Diag::new("E0201", t.at, format!("`{a}` is a reference and cannot be a type argument")));
                }
                Ty::Named(name, args)
            }
        }
    }

    /// An effect, or the name of something whose effects are meant: a parameter `f` or a method `s.get`.
    fn effect(&self, p: &Path, callable: &[&str], diags: &mut Vec<Diag>) -> Option<String> {
        let name = p.text();
        if callable.contains(&p.parts[0].as_str()) {
            return Some(name);
        }
        let covered: Vec<_> = EFFECTS.iter().filter(|(e, _)| covers(&name, e)).collect();
        match covered.iter().any(|(_, now)| *now) {
            true => Some(name),
            false if covered.is_empty() => {
                diags.push(Diag::new("E0501", p.at, format!("there is no effect `{name}`")));
                None
            }
            false => {
                diags.push(Diag::new("E0001", p.at, format!("not in 0.1: the effect `{name}`")));
                None
            }
        }
    }

    fn sig(&self, h: &Head, diags: &mut Vec<Diag>) -> Sig {
        for b in h.generics.iter().flat_map(|g| &g.bounds) {
            let name = b.text();
            if !DERIVES.contains(&name.as_str()) && !BOUNDS.contains(&name.as_str()) && !self.interfaces.contains_key(&name) {
                diags.push(Diag::new("E0101", b.at, format!("there is no interface `{name}`")));
            }
        }
        let params: Vec<_> = h.params.iter().map(|p| (p.name.text.clone(), p.mode, self.ty(&p.ty, &h.generics, diags))).collect();
        for (i, p) in h.params.iter().enumerate().filter(|(i, p)| h.params[..*i].iter().any(|q| q.name.text == p.name.text)) {
            diags.push(Diag::new("E0102", p.name.at, format!("parameter {} is also called `{}`", i + 1, p.name.text)));
        }
        let callable: Vec<&str> = h.params.iter().filter(|p| matches!(p.ty.kind, TypeKind::Fn(_))).map(|p| &p.name).chain(h.generics.iter().map(|g| &g.name)).map(|n| n.text.as_str()).collect();
        let ret = h.ret.as_ref().map_or_else(unit, |r| self.ty(&r.ty, &h.generics, diags));
        let lends = h.ret.as_ref().filter(|r| r.mutable || r.optional || !r.from.is_empty()).map(|r| (r.mutable, r.optional));
        let from: Vec<Name> = h.ret.as_ref().map_or_else(Vec::new, |r| r.from.clone());
        if from.is_empty() && (lends.is_some() || self.class(&ret) == Class::View) {
            diags.push(Diag::new("E0301", h.name.at, format!("`{}` returns a reference, so it must say `from` which parameter", h.name.text)));
        }
        for name in &from {
            match h.params.iter().find(|p| p.name.text == name.text) {
                None => diags.push(Diag::new("E0101", name.at, format!("there is no parameter `{}`", name.text))),
                Some(p) if p.mode == Mode::Move => {
                    diags.push(Diag::new("E0302", name.at, format!("`{}` is moved in and dies with the call, so nothing can be returned from it", name.text)))
                }
                Some(_) => {}
            }
        }
        let (like, named): (Vec<&Path>, Vec<&Path>) = h.fails.iter().partition(|p| callable.contains(&p.parts[0].as_str()));
        let fails: Vec<Ty> = named.iter().map(|p| self.ty(&path_type(p), &h.generics, diags)).collect();
        for (ty, p) in fails.iter().zip(&named).filter(|(ty, _)| self.class(ty) >= Class::Linear) {
            diags.push(Diag::new("E0401", p.at, format!("`{ty}` cannot be an error, because an error may be dropped")));
        }
        Sig {
            name: h.name.text.clone(),
            generics: h.generics.clone(),
            params,
            ret,
            lends,
            from: from.into_iter().map(|n| n.text).collect(),
            fails,
            fails_like: like.iter().map(|p| p.text()).collect(),
            needs: h.needs.iter().filter_map(|p| self.effect(p, &callable, diags)).collect(),
        }
    }
}

/// `io.fs` covers `io.fs.read`.
pub fn covers(have: &str, need: &str) -> bool {
    need.strip_prefix(have).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

fn path_type(p: &Path) -> Type {
    Type { at: p.at, kind: TypeKind::Path(p.parts.clone(), Vec::new()) }
}
