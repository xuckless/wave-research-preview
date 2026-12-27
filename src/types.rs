//! Types, signatures and what the file declares. Bodies are not looked at here.

use crate::ast::*;
use crate::diag::{Class as Fixer, Diag, Edit, distance};
use crate::callback;
use crate::export;
use crate::headers;
use crate::source::{Source, apart, short, whole};
use crate::table::Table;
use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi;
use std::sync::Arc;
use std::sync::OnceLock;

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Named(String, Vec<Ty>),
    Param(String),
    Fn(Arc<FnTy>),
    /// A number as a type argument, as in `array[t, 4]`.
    Int(i128),
    /// The type of an expression that never finishes.
    Never,
}

#[derive(Clone, Debug)]
pub struct FnTy {
    pub pointer: bool,
    pub mode: Mode,
    pub params: Vec<(Mode, Ty)>,
    pub ret: Ty,
    pub fails: Vec<Ty>,
    /// `None` when the type leaves it open.
    pub needs: Option<Vec<String>>,
}

impl PartialEq for FnTy {
    /// In what order effects are written says nothing.
    fn eq(&self, other: &FnTy) -> bool {
        let FnTy { pointer, mode, params, ret, fails, needs } = self;
        let within = |a: &[String], b: &[String]| a.iter().all(|n| b.contains(n));
        let needs = match (needs, &other.needs) {
            (Some(a), Some(b)) => within(a, b) && within(b, a),
            (a, b) => a.is_none() && b.is_none(),
        };
        needs && (pointer, mode, params, ret, fails) == (&other.pointer, &other.mode, &other.params, &other.ret, &other.fails)
    }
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

pub(crate) enum Builtin {
    Is(Class),
    /// As strict as its arguments, but at least this.
    Holds(Class),
}

/// Name, number of type arguments, and how it may be kept.
pub(crate) const BUILTIN: &[(&str, usize, Builtin)] = &[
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
    ("blob", 0, Builtin::Is(Class::Owned)),
    ("box", 1, Builtin::Holds(Class::Owned)),
    // Its argument is an interface, and what is inside is never linear.
    ("dyn", 1, Builtin::Is(Class::Owned)),
    ("vec", 1, Builtin::Holds(Class::Owned)),
    ("buf", 1, Builtin::Holds(Class::Owned)),
    ("ringbuf", 1, Builtin::Holds(Class::Owned)),
    ("map", 2, Builtin::Holds(Class::Owned)),
    ("store", 2, Builtin::Holds(Class::Owned)),
    ("pool", 1, Builtin::Holds(Class::Owned)),
    ("str", 0, Builtin::Is(Class::View)),
    ("slice", 1, Builtin::Is(Class::View)),
    ("items", 1, Builtin::Is(Class::View)),
    ("slice.two", 1, Builtin::Is(Class::View)),
    // What `lift` lends. It must not be exchanged for another one, which `swap_places` would do to an owned value.
    ("slice.gap", 1, Builtin::Is(Class::View)),
    ("map.view", 1, Builtin::Is(Class::View)),
    ("atomic", 1, Builtin::Is(Class::Owned)),
    ("signal", 0, Builtin::Is(Class::Owned)),
    // The library's `channel` holds one of each. What is still in a channel belongs to its receiver.
    ("channel.sender", 1, Builtin::Is(Class::Owned)),
    ("channel.receiver", 1, Builtin::Holds(Class::Owned)),
    // The room that `reserve` lends for one item. It may be given away, and not kept.
    ("channel.slot", 1, Builtin::Is(Class::View)),
    ("clock.duration", 0, Builtin::Is(Class::Copy)),
    // What is in it is reached only in the block of a `lock`.
    ("mutex", 1, Builtin::Is(Class::Owned)),
    // A number in the table of `hook.h`, and what C is given of it. Neither holds the state.
    ("hook", 1, Builtin::Is(Class::Linear)),
    ("hook.id", 1, Builtin::Is(Class::Copy)),
    // A number of C, whose range is in `INTS`.
    ("c_char", 0, Builtin::Is(Class::Copy)),
    ("c_short", 0, Builtin::Is(Class::Copy)),
    ("c_ushort", 0, Builtin::Is(Class::Copy)),
    ("c_int", 0, Builtin::Is(Class::Copy)),
    ("c_uint", 0, Builtin::Is(Class::Copy)),
    ("c_long", 0, Builtin::Is(Class::Copy)),
    ("c_ulong", 0, Builtin::Is(Class::Copy)),
    ("c_longlong", 0, Builtin::Is(Class::Copy)),
    ("c_ulonglong", 0, Builtin::Is(Class::Copy)),
    ("c_size", 0, Builtin::Is(Class::Copy)),
    ("cptr", 1, Builtin::Holds(Class::Copy)),
    ("cstr", 0, Builtin::Is(Class::View)),
];

/// What can change through a read reference, whether `copy` makes another one of it, and whether it needs the runtime of
/// tasks.
pub(crate) const SHARED: &[(&str, bool, bool)] = &[("channel.sender", true, true), ("channel.receiver", false, true), ("signal", false, true), ("atomic", false, false), ("hook", false, false), ("mutex", false, false)];

/// What a type parameter has to say so that its values may cross the border of an isolate.
pub const CROSSES: &str = "isolate.value";
/// What neither goes into an isolate nor comes out, besides what is shared.
pub(crate) const STAYS_OUT: &[(&str, &str)] = &[
    ("blob", "whose count would be wrong after a trap; lend or give a list"),
    ("dyn", "and nothing says what else is in that"),
    ("cptr", "and only C knows whose memory that is"),
];

/// Library functions that lend to the block of a `with`, as an `access fn` does.
pub(crate) const OPENED: &[(&str, &str)] = &[("channel", "reserve"), ("hook", "state"), ("slice", "lift")];

pub(crate) const EFFECTS: &[&str] = &["alloc", "suspend", "par", "lock", "io.fs.read", "io.fs.write", "io.net.connect", "io.net.listen", "io.clock", "io.rand", "io.env", "io.term", "io.proc", "ffi"];

/// Whether there is an effect with this name. `io` stands for whatever of it there is.
pub fn has(effect: &str) -> bool {
    EFFECTS.iter().any(|e| covers(effect, e))
}

/// What a function needs that calls C for which a package answers. Nobody writes it: `reach.rs` puts it into signatures, and
/// it does not go to the callers of a public function as an effect does. A type that says `ffi` allows both.
pub const VOUCHED: &str = "ffi.vouched";
/// The same where the C may be called from several threads at once.
pub const THREADS: &str = "ffi.threads";

/// Whether this stands for C that somebody answers for.
pub fn vouched(need: &str) -> bool {
    [VOUCHED, THREADS].contains(&need)
}

pub(crate) const LATER_MODULES: &[&str] = &["board"];
pub const DERIVES: &[&str] = &["eq", "hash", "order", "show"];
/// Bounds the compiler knows besides the derivable ones and `OPENED_BY`. `int` marks a whole-number parameter.
/// An `atomic.value` can be in an `atomic`, and an `atomic.bits` has bits to set there.
pub(crate) const BOUNDS: &[&str] = &["any", "int", "number", "atomic.value", "atomic.bits", "mutex.value", CROSSES];
/// Bounds that only types of the library meet: which they are, and what to say of any other.
pub(crate) const OPENED_BY: &[(&str, &[&str], &str)] = &[
    ("fs.opened", &["fs.file", "fs.appended"], "only a `fs.file` and a `fs.appended` have it, and a `fs.temp_file` ends with `persist` or `discard`"),
    ("fs.writes", &["fs.temp_file", "fs.appended"], "only a `fs.temp_file` and a `fs.appended` have it"),
    ("net.socket", &["net.conn", "net.listener"], "only a whole `net.conn` or a `net.listener` has it"),
    ("net.reads", &["net.conn", "net.reading"], "only a `net.conn` and its `incoming` have it"),
    ("net.writes", &["net.conn", "net.writing"], "only a `net.conn` and its `outgoing` have it"),
];
/// What only one module makes and takes apart. Having one is the permission to use it, so nobody may forge one.
pub(crate) const SEALED: &[&str] = &["fs.file", "fs.temp_file", "fs.appended", "net.conn", "net.reading", "net.writing", "net.listener", "rand.repeatable", "simd.u8x16", "proc.command", "proc.child"];

/// Where a value passes between Wave and C.
#[derive(Clone, Copy, PartialEq)]
pub enum Meets {
    /// Given to C, to look at or to change.
    Read,
    Mut,
    /// Given to C for good, which ends it.
    Move,
    /// What C gives back.
    Result,
    /// In a slice.
    Element,
    /// In an `extern struct`.
    Field,
}

/// What has a type in C, and where. What stands between its brackets has one of its own.
const IN_C: &[(&str, &[Meets])] = &[
    ("a number", &[Meets::Read, Meets::Result, Meets::Element, Meets::Field]),
    ("an extern struct", &[Meets::Read, Meets::Mut, Meets::Element, Meets::Field]),
    ("slice", &[Meets::Read, Meets::Mut]),
    ("array", &[Meets::Field]),
    ("cstr", &[Meets::Read]),
    ("cptr", &[Meets::Read, Meets::Move, Meets::Result]),
    // Null where it is `none`.
    ("option of a cptr", &[Meets::Read, Meets::Mut, Meets::Move, Meets::Result, Meets::Field]),
    ("option of an extern struct", &[Meets::Read, Meets::Mut]),
    ("option of a view", &[Meets::Read]),
    // What C gives back as it got it.
    ("hook.id", &[Meets::Read]),
    ("unit", &[Meets::Result]),
];

/// Type parameters, each with the type it belongs to.
pub type Kept = HashSet<(String, String)>;

#[derive(Debug)]
pub struct TypeInfo {
    pub generics: Vec<Generic>,
    pub kind: Kind,
    pub shape: ShapeTy,
    pub derives: Vec<String>,
    /// The fields that only its own module may use.
    pub(crate) private: Vec<String>,
    /// Of a type that is copied, whether an array is in it apart from the type arguments, once every type is known. The
    /// interpreter asks for each argument that it passes.
    arrays: Option<bool>,
}

impl TypeInfo {
    /// The types of its fields, or of what its variants carry.
    pub fn parts(&self) -> Vec<Ty> {
        match &self.shape {
            ShapeTy::Struct(fields) => fields.iter().map(|f| f.1.clone()).collect(),
            ShapeTy::Enum(variants) => variants.iter().flat_map(|v| v.1.clone()).collect(),
            ShapeTy::Id => Vec::new(),
        }
    }

    /// Whether another module cannot make one from its fields.
    pub fn closed(&self) -> bool {
        !self.private.is_empty()
    }

    pub fn shows(&self, field: &str) -> bool {
        !self.private.iter().any(|f| f == field)
    }
}

#[derive(Debug, Clone)]
pub enum ShapeTy {
    Struct(Vec<(String, Ty)>),
    Enum(Vec<(String, Vec<Ty>)>),
    Id,
}

/// What `from` names: a parameter, or a place inside one that a path of fields leads to.
#[derive(Debug, Clone)]
pub struct Reach {
    pub param: String,
    /// The number of each field on the way.
    pub fields: Vec<usize>,
    pub written: String,
}

/// The `Reach::param` of `from const`: no parameter, since none can have a word of the language for its name. What lies
/// there lasts as long as the program, so no caller holds anything.
pub const LASTING: &str = "const";

#[derive(Debug, Clone)]
pub struct Sig {
    pub kind: FnKind,
    pub name: String,
    pub generics: Vec<Generic>,
    pub params: Vec<(String, Mode, Ty)>,
    pub ret: Ty,
    /// Set when the result is a reference: whether it is `mut`, and whether it may be absent.
    pub lends: Option<(bool, bool)>,
    pub from: Vec<Reach>,
    pub fails: Vec<Ty>,
    /// Failures and effects taken from a parameter or an interface method, by its written name.
    pub fails_like: Vec<String>,
    pub needs: Vec<String>,
}

impl Sig {
    pub fn lasting(&self) -> bool {
        self.from.iter().any(|r| r.param == LASTING)
    }

    /// Whether `need` stands for what something does that this is given: a function `f`, or the method `t.get` of a type.
    pub fn given(&self, need: &str) -> bool {
        match passed(need).split_once('.') {
            None => self.params.iter().any(|(name, _, ty)| name == passed(need) && matches!(ty, Ty::Fn(_))),
            Some((of, _)) => self.generics.iter().any(|g| g.name.text == of),
        }
    }

    /// The effects this needs whatever it is given.
    pub fn own_needs(&self) -> impl Iterator<Item = &String> {
        self.needs.iter().filter(|n| !self.given(n))
    }

    /// What this fails with whatever its type parameters are. Whoever calls it decides the others.
    pub fn own_fails(&self) -> impl Iterator<Item = &Ty> {
        let open: HashMap<String, Ty> = self.generics.iter().map(|g| (g.name.text.clone(), Ty::Never)).collect();
        self.fails.iter().filter(move |f| f.with(&open) == **f)
    }
}

/// What a name of the program stands for, and whether other files may use it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Known {
    pub public: bool,
    pub meaning: Meaning,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Meaning {
    /// A type or an interface.
    Type,
    /// A function or a constant. It may be called like a type or an interface of the library.
    Value,
}

/// The types of the library that keep values of their type arguments: which arguments, and whether only a build with
/// `--audit` looks into them, since there may be any number.
const KEEPERS: &[(&str, &[usize], bool)] = &[
    ("array", &[0], true),
    ("box", &[0], true),
    ("vec", &[0], true),
    ("buf", &[0], true),
    ("ringbuf", &[0], true),
    ("slice", &[0], true),
    ("store", &[1], true),
    ("map", &[0, 1], true),
    ("pool", &[0], true),
];

#[derive(Default)]
pub struct World {
    pub types: Table<String, TypeInfo>,
    /// The enums that have a variant of each name, in the order of their names.
    pub(crate) variants: Table<String, Vec<String>>,
    pub source: Arc<Source>,
    /// The types of the program that have a name of the library or of the language.
    refused: Vec<String>,
    /// By full name, which is `geo.shapes.tree` for a type `tree` in `geo/shapes.wave`, and `tree` in the first file.
    /// Everything that the program defines.
    pub items: Table<String, Known>,
    /// By module and name. The functions of the first file are in module "".
    pub fns: Table<(String, String), Arc<Sig>>,
    pub consts: Table<String, Ty>,
    pub interfaces: Table<String, Vec<Arc<Sig>>>,
    /// What the methods of each interface of the program are called, known before any signature is read.
    methods: Table<String, Vec<String>>,
    pub modules: Vec<String>,
    /// Interface and type name of every `impl`.
    pub impls: Vec<(String, String)>,
    /// The parameters and the whole type of each of those, in the same order.
    pub(crate) targets: Vec<(Vec<Generic>, Ty)>,
    /// The interfaces that a type's own module implements for it, by the type.
    pub(crate) given: Table<String, Vec<String>>,
    /// What C is given in a `box` by some export of the first file, and lends back.
    pub objects: Vec<Ty>,
    /// Set while the type of a constant is read, where a `str` may be in a table of texts.
    in_constant: bool,
    /// Through whom each function gets to C that a package answers for, itself first, by module and name.
    pub reach: Table<(String, String), Vec<String>>,
    /// The externs that wait and hold the C objects they are lent, by module and name.
    holding: Table<(String, String), ()>,
}

/// Whether a type parameter stands for a number.
pub fn is_int(g: &Generic) -> bool {
    g.bounds.iter().any(|b| b.text() == "int")
}

/// Whether this is a number and no type: `32`, or the `n` of `[n: int]`.
pub fn is_size(ty: &Ty, generics: &[Generic]) -> bool {
    match ty {
        Ty::Int(_) => true,
        Ty::Param(p) => generics.iter().any(|g| g.name.text == *p && is_int(g)),
        Ty::Named(..) | Ty::Fn(_) | Ty::Never => false,
    }
}

/// `of` has a type in its brackets where a number belongs, or the other way round.
pub fn mistaken(of: &str, given: &Ty, size: bool, at: Span) -> Diag {
    let mut d = Diag::new("E0103", at, if size { format!("`{of}` takes a number here, and `{given}` is a type") } else { format!("`{of}` takes a type here, and `{given}` is a number") });
    if let (true, Ty::Param(p)) = (size, given) {
        d.hint(format!("write `[{p}: int]` where it is declared"));
    }
    d
}

pub fn unit() -> Ty {
    Ty::Named("unit".into(), Vec::new())
}

impl Ty {
    /// The type as somebody would write it who gives this function away: with `ffi` for C that a package answers for.
    pub fn said(&self) -> Ty {
        match self {
            Ty::Fn(f) if f.needs.iter().flatten().any(|n| vouched(n)) => {
                let needs = f.needs.iter().flatten().map(|n| if vouched(n) { "ffi".into() } else { n.clone() }).collect();
                Ty::Fn(Arc::new(FnTy { needs: Some(needs), ..(**f).clone() }))
            }
            _ => self.clone(),
        }
    }
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let list = |ts: &[Ty]| ts.iter().map(Ty::to_string).collect::<Vec<_>>().join(", ");
        match self {
            Ty::Named(n, args) if args.is_empty() => write!(f, "{n}"),
            Ty::Named(n, args) if n == "maybe" => write!(f, "{}?", args[0]),
            Ty::Named(n, args) => write!(f, "{n}[{}]", list(args)),
            Ty::Param(n) => write!(f, "{n}"),
            Ty::Int(n) => write!(f, "{n}"),
            Ty::Never => write!(f, "never"),
            Ty::Fn(t) => {
                let params: Vec<String> = t.params.iter().map(|(mode, ty)| match (mode, ty) {
                    // The type of a function holds its mode.
                    (Mode::Read, _) | (_, Ty::Fn(_)) => ty.to_string(),
                    (Mode::Mut, _) => format!("mut {ty}"),
                    (Mode::Move, _) => format!("move {ty}"),
                }).collect();
                let word = match (t.pointer, t.mode) {
                    (true, _) => "fnptr",
                    (false, Mode::Read) => "fn",
                    (false, Mode::Mut) => "mut fn",
                    (false, Mode::Move) => "move fn",
                };
                write!(f, "{word}({})", params.join(", "))?;
                if !t.ret.is("unit") {
                    write!(f, " -> {}", t.ret)?;
                }
                if !t.fails.is_empty() {
                    write!(f, " fails {}", t.fails.iter().map(Ty::to_string).collect::<Vec<_>>().join(" | "))?;
                }
                match &t.needs {
                    Some(n) if n.is_empty() => Ok(()),
                    // Whoever writes such a type writes `ffi`.
                    Some(n) => {
                        let mut shown: Vec<&str> = n.iter().filter(|n| !vouched(n)).map(|n| &**n).collect();
                        if n.iter().any(|n| vouched(n)) && !shown.contains(&"ffi") {
                            shown.push("ffi");
                        }
                        write!(f, " needs {{ {} }}", shown.join(", "))
                    }
                    None => Ok(()),
                }
            }
        }
    }
}

/// What says no `needs` needs nothing.
fn closed(ty: Ty) -> Ty {
    match ty {
        Ty::Fn(f) if f.needs.is_none() => Ty::Fn(Arc::new(FnTy { needs: Some(vec![]), ..(*f).clone() })),
        ty => ty,
    }
}

pub const LIBRARY: &str = include_str!("std.wave");

/// The library, as the parser reads it.
pub fn library() -> &'static File {
    static STD: OnceLock<File> = OnceLock::new();
    STD.get_or_init(|| crate::parse::parse(LIBRARY).expect("std.wave parses").0)
}

/// The modules of the library that are written in Wave, each in a file of `std/`. A program that imports one has it
/// among its files.
pub(crate) const WRITTEN: &[(&str, &str)] = &[("binary", include_str!("std/binary.wave")), ("bits", include_str!("std/bits.wave")), ("bitset", include_str!("std/bitset.wave")), ("bytes", include_str!("std/bytes.wave")), ("checksums", include_str!("std/checksums.wave")), ("csv", include_str!("std/csv.wave")), ("dates", include_str!("std/dates.wave")), ("deflate", include_str!("std/deflate.wave")), ("deque", include_str!("std/deque.wave")), ("encodings", include_str!("std/encodings.wave")), ("files", include_str!("std/files.wave")), ("flags", include_str!("std/flags.wave")), ("folders", include_str!("std/folders.wave")), ("heap", include_str!("std/heap.wave")), ("http", include_str!("std/http.wave")), ("json", include_str!("std/json.wave")), ("lines", include_str!("std/lines.wave")), ("lists", include_str!("std/lists.wave")), ("log", include_str!("std/log.wave")), ("mime", include_str!("std/mime.wave")), ("numbers", include_str!("std/numbers.wave")), ("parallel", include_str!("std/parallel.wave")), ("paths", include_str!("std/paths.wave")), ("pattern", include_str!("std/pattern.wave")), ("sample", include_str!("std/sample.wave")), ("set", include_str!("std/set.wave")), ("sorted_map", include_str!("std/sorted_map.wave")), ("tar", include_str!("std/tar.wave")), ("template", include_str!("std/template.wave")), ("text", include_str!("std/text.wave")), ("url", include_str!("std/url.wave")), ("utf8", include_str!("std/utf8.wave")), ("websocket", include_str!("std/websocket.wave")), ("whole", include_str!("std/whole.wave")), ("zip", include_str!("std/zip.wave"))];

/// Two types of `ordered` whose order is not that of their part. It is told here, since Wave cannot say one.
pub const DOWN: &str = "ordered.down";
pub const FLOAT: &str = "ordered.float";

/// What to do about a fraction where something goes by the order of its type.
pub fn orderless(ty: &Ty, bound: &str) -> Option<&'static str> {
    match ty {
        Ty::Named(down, of) if down == DOWN => orderless(&of[0], bound),
        _ => (is_float(ty) && DERIVES.contains(&bound)).then_some("an `f64` has its place in every order as an `ordered.float`, also where it is not a number: `import ordered`"),
    }
}

pub fn written(module: &str) -> Option<&'static str> {
    WRITTEN.iter().find(|w| w.0 == module).map(|w| w.1)
}

/// The modules of the library, also those of a later version.
pub fn library_modules() -> impl Iterator<Item = &'static str> {
    let named = |i: &'static Item| if let ItemKind::Interface(name, _) = &i.kind { Some(name.text.as_str()) } else { None };
    library().items.iter().filter_map(named).filter(|n| !DERIVES.contains(n)).chain(WRITTEN.iter().map(|w| w.0)).chain(LATER_MODULES.iter().copied())
}

fn types_of(file: &File) -> impl Iterator<Item = &TypeDef> {
    file.items.iter().filter_map(|i| if let ItemKind::Type(t) = &i.kind { Some(t) } else { None })
}

/// Whether a module `module` gives this type or interface to others with nothing in front.
pub fn leads(module: &str, own: &str) -> bool {
    own.strip_suffix("_err").unwrap_or(own) == module || own == module
}

fn row(name: &str, fields: &[String]) -> String {
    format!("    {name}({}),\n", fields.join(", "))
}

fn table(out: &mut String, name: &str, of: &str, rows: Vec<String>) {
    *out += &format!("\npub const {name}: array[{of}, {}] = [\n{}]\n", rows.len(), rows.concat());
}

/// The tables above and those of its neighbours that say what the language knows, as a file of `self/`.
pub(crate) fn tables() -> String {
    let q = |s: &str| format!("{s:?}");
    let word = |name: &str, s: &str| format!("{name}: {}", q(s));
    let flag = |name: &str, b: bool| format!("{name}: {b}");
    let class = |c: Class| format!("class: k_{}", format!("{c:?}").to_lowercase());
    let words = |all: &[&str]| all.iter().map(|w| format!("    {},\n", q(w))).collect::<Vec<_>>();
    let pairs = |all: &[(&str, &str)]| all.iter().map(|(a, b)| row("pair", &[word("first", a), word("second", b)])).collect::<Vec<_>>();
    let mut out = String::from("// Written by `wave dump --tables` from the tables of the Rust compiler, which are the one source of them.\n// A test fails when this file and they differ. Change them there.\n\n// How a value may be kept. Later is stricter.\npub type class = copy enum { k_copy, k_owned, k_linear, k_view } derives eq, order\n\n// A type of the language: as strict as its class says, or, where it `holds`, as its arguments, but at least that.\npub type builtin = struct { pub name: string, pub arity: i64, pub holds: bool, pub class: class }\n\npub type shared = struct { pub name: string, pub copies: bool, pub tasks: bool }\n\npub type pair = struct { pub first: string, pub second: string }\n");
    table(&mut out, "builtins", "builtin", BUILTIN.iter().map(|(n, a, b)| {
        let (holds, c) = match b {
            Builtin::Is(c) => (false, *c),
            Builtin::Holds(c) => (true, *c),
        };
        row("builtin", &[word("name", n), format!("arity: {a}"), flag("holds", holds), class(c)])
    }).collect());
    table(&mut out, "shared_types", "shared", SHARED.iter().map(|(n, c, t)| row("shared", &[word("name", n), flag("copies", *c), flag("tasks", *t)])).collect());
    table(&mut out, "stays_out", "string", words(&STAYS_OUT.iter().map(|s| s.0).collect::<Vec<_>>()));
    table(&mut out, "stays_put", "string", words(&crate::callback::STAYS.iter().map(|s| s.0).collect::<Vec<_>>()));
    table(&mut out, "opened", "pair", pairs(OPENED));
    table(&mut out, "effects", "string", words(EFFECTS));
    table(&mut out, "later_modules", "string", words(LATER_MODULES));
    table(&mut out, "later_words", "pair", pairs(crate::scope::LATER));
    table(&mut out, "derived", "string", words(DERIVES));
    table(&mut out, "bounds", "string", words(BOUNDS));
    table(&mut out, "closed_bounds", "pair", pairs(&OPENED_BY.iter().flat_map(|(b, types, _)| types.iter().map(move |t| (*b, *t))).collect::<Vec<_>>()));
    table(&mut out, "sealed", "string", words(SEALED));
    table(&mut out, "made_by", "string", words(&MADE_BY.iter().map(|m| m.0).collect::<Vec<_>>()));
    table(&mut out, "whole_numbers", "string", words(&INTS.iter().map(|i| i.0).collect::<Vec<_>>()));
    table(&mut out, "written_modules", "string", words(&WRITTEN.iter().map(|w| w.0).collect::<Vec<_>>()));
    // As far below zero as above it goes.
    out.push_str("\npub type whole = copy struct { pub below: u64, pub most: u64 }\n");
    table(&mut out, "ranges", "whole", INTS.iter().map(|i| row("whole", &[format!("below: {}", i.1.unsigned_abs()), format!("most: {}", i.2)])).collect());
    out.push_str("\npub type places = struct { pub of: string, pub modules: string }\n");
    let places = crate::check::NAMESPACES.iter().map(|(of, modules)| row("places", &[word("of", of), word("modules", &modules.join(" "))]));
    table(&mut out, "namespaces", "places", places.collect());
    table(&mut out, "always", "string", words(crate::check::ALWAYS));
    table(&mut out, "in_tests", "pair", pairs(crate::check::IN_TESTS));
    out
}

/// Reads the library, then the files. Every problem found is returned; the world is usable for what was fine.
pub fn collect(source: Arc<Source>) -> (World, Vec<Diag>) {
    let std = library();
    let mut w = World::default();
    let mut diags = Vec::new();
    w.declare(&[std], &mut diags);
    for item in &std.items {
        if let ItemKind::Interface(module, heads) = &item.kind {
            if DERIVES.contains(&module.text.as_str()) {
                w.interface(module, heads, &mut diags);
                continue;
            }
            w.modules.push(module.text.clone());
            for head in heads {
                let opened = OPENED.contains(&(module.text.as_str(), head.name.text.as_str()));
                let sig = w.sig(if opened { FnKind::Access } else { FnKind::Plain }, false, head, &mut diags);
                w.fns.insert((module.text.clone(), head.name.text.clone()), Arc::new(sig));
            }
        }
    }
    diags.retain(Diag::refuses);
    assert!(diags.is_empty(), "std.wave: {diags:?}");
    w.source = source.clone();
    let files: Vec<&File> = source.parts.iter().map(|p| &p.file).collect();
    let items = || files.iter().flat_map(|f| &f.items);
    // A type, a bound or a clause may name an interface declared further down, and a method of it.
    let interfaces = || items().filter_map(|i| if let ItemKind::Interface(name, heads) = &i.kind { Some((name, heads)) } else { None });
    for (name, heads) in interfaces() {
        w.interfaces.insert(w.mine(name), Vec::new());
        w.methods.insert(w.mine(name), heads.iter().map(|h| h.name.text.clone()).collect());
    }
    for t in files.iter().flat_map(|f| types_of(f)) {
        if let Some((_, own)) = t.name.text.rsplit_once('.') {
            diags.push(Diag::new("E0002", t.name.at, format!("only a type of the library has its module in front; call it `{own}`")));
        }
    }
    let meaning = |item: &crate::ast::Item| if matches!(item.kind, ItemKind::Type(_) | ItemKind::Interface(..)) { Meaning::Type } else { Meaning::Value };
    for item in items() {
        w.items.extend(item.name().map(|name| (w.mine(name), Known { public: item.public, meaning: meaning(item) })));
    }
    w.declare(&files, &mut diags);
    for path in files.iter().flat_map(|f| &f.imports).filter(|p| LATER_MODULES.contains(&p.text().as_str())) {
        diags.push(Diag::new("E0001", path.at, format!("not in 0.3: the module `{}`", path.text())));
    }
    for (name, heads) in interfaces() {
        w.interface(name, heads, &mut diags);
    }
    let mut seen: HashMap<String, Span> = HashMap::new();
    let enums = || files.iter().flat_map(|f| types_of(f)).filter_map(|t| if let Shape::Enum(vs) = &t.shape { Some((t, vs)) } else { None });
    let variants: HashMap<String, (&TypeDef, &Name)> = enums().flat_map(|(t, vs)| vs.iter().map(move |v| (t, &v.0))).map(|(t, v)| (w.mine(v), (t, v))).collect();
    for item in items() {
        if let Some(name) = item.name() {
            let made = MADE_BY.iter().find(|m| m.0 == name.text && w.makes(&w.mine(name)));
            let number = matches!(meaning(item), Meaning::Value) && is_number(&Ty::named(&name.text));
            if let Some(what) = made.map(|m| m.1).or(number.then_some("a number")) {
                diags.push(Diag::new("E0102", name.at, format!("`{}` belongs to the language: it makes {what}", name.text)));
            }
            if let Some((of, variant)) = variants.get(&w.mine(name)).filter(|_| matches!(item.kind, ItemKind::Const(..) | ItemKind::Fn(_) | ItemKind::ExternC(..))) {
                let (first, second) = if variant.at.start < name.at.start { (variant.at, name.at) } else { (name.at, variant.at) };
                let mut d = Diag::new("E0102", second, format!("`{}` is a variant of `{}`, and also defined for itself; rename one of them", name.text, of.name.text));
                d.because.push((first, "the first definition".into()));
                diags.push(d);
            }
            if let Some(first) = seen.insert(w.mine(name), name.at) {
                let mut d = Diag::new("E0102", name.at, format!("`{}` is defined twice", name.text));
                d.because.push((first, "the first definition".into()));
                diags.push(d);
            }
            if let Some(theirs) = w.led(&name.text, name.at).filter(|t| w.items[t].public) {
                diags.push(Diag::new("E0102", name.at, format!("`{}` is a type of the module `{}`, which is imported here", name.text, source.called(apart(&theirs).0))));
            }
        }
        match &item.kind {
            ItemKind::Type(_) => {}
            ItemKind::Const(name, ty, _) => {
                w.in_constant = true;
                let ty = w.ty(ty, &[], &mut diags);
                w.in_constant = false;
                w.consts.insert(w.mine(name), ty);
            }
            ItemKind::Interface(name, _) => {
                // Whether a type meets one of these is asked of the type itself, and never of an `impl`.
                if DERIVES.iter().chain(BOUNDS).any(|b| *b == name.text) {
                    diags.push(Diag::new("E0102", name.at, format!("`{}` is an interface of the library", name.text)));
                }
            }
            ItemKind::ExternC(language, f) => {
                if language.text != "c" {
                    diags.push(Diag::new("E0803", language.at, format!("there is no `extern \"{}\"`, only `extern \"c\"`", language.text)));
                }
                let mut sig = w.sig(FnKind::C, item.public, &f.head, &mut diags);
                w.foreign(&sig, f, &mut diags);
                // C has no way to copy, drop or store one.
                sig.generics.iter_mut().for_each(|g| g.bounds.push(crate::ast::Path { at: g.name.at, parts: vec!["any".into()] }));
                let package = &source.project.packages[source.part(f.head.name.at).expect("a function is in a file").package];
                if sig.needs.iter().any(|n| n == "suspend") && !package.c.as_ref().is_some_and(|c| c.shared.contains(&f.head.name.text)) {
                    w.holding.insert(w.function_key(&f.head.name), ());
                }
                w.fns.insert(w.function_key(&f.head.name), Arc::new(sig));
            }
            ItemKind::Fn(FnDef { kind, head, .. }) => {
                let sig = w.sig(*kind, item.public, head, &mut diags);
                if kind.opens() {
                    w.yields(&sig, head, &mut diags);
                }
                w.fns.insert(w.function_key(&head.name), Arc::new(sig));
            }
            ItemKind::Impl { generics, interface, target, fns } => w.implement(generics, interface, target, fns, &mut diags),
            ItemKind::Test(..) => {}
        }
    }
    w.derived(&files, &mut diags);
    let objects: Vec<_> = files.iter().map(|f| export::objects(&w, f)).collect();
    // One that is imported may be a library of its own, so its exports have to be right there.
    diags.extend(files.iter().zip(&objects).flat_map(|(f, objects)| export::check(&w, f, objects)));
    diags.extend(files.iter().flat_map(|f| callback::check(&w, f)));
    diags.extend(headers::differing(&w));
    w.objects = objects.into_iter().next().unwrap_or_default();
    (w, diags)
}

/// Names that depend on where they stand.
impl World {
    /// The full name of what is defined as `name`.
    pub fn mine(&self, name: &Name) -> String {
        whole(self.source.module(name.at), &name.text)
    }

    pub fn function_key(&self, name: &Name) -> (String, String) {
        (self.source.module(name.at).into(), name.text.clone())
    }

    /// The full name of a type or interface that is called like its module, or that with `_err` behind it.
    fn led(&self, name: &str, at: Span) -> Option<String> {
        let names = &self.source.part(at)?.names;
        let full = |module: &str| names.get(module).map(|m| whole(m, name)).filter(|n| self.types.contains_key(n) || self.methods.contains_key(n));
        full(name).or_else(|| full(name.strip_suffix("_err")?))
    }

    /// The full name of the type or interface that is written `name` at `at`, if it may be written like that. Whether there
    /// is one is another question.
    pub fn whole(&self, name: &str, at: Span) -> Option<String> {
        let Some(part) = self.source.part(at) else { return Some(name.into()) };
        let Some((module, own)) = name.split_once('.') else {
            let mine = whole(&part.module, name);
            if self.home(&mine).is_some() {
                return Some(mine);
            }
            // Nobody imports the first file, so another one that says a bare name never means what that file calls so.
            return self.led(name, at).or_else(|| Some(name.into()).filter(|_| part.module.is_empty() || self.home(name) != Some("")));
        };
        match part.names.get(module) {
            Some(m) => Some(whole(m, own)).filter(|_| !leads(module, own)),
            None => Some(name.into()).filter(|n| !self.items.contains_key(n)),
        }
    }

    /// The other way round: how something with this full name is written at `at`.
    pub fn spelled(&self, name: &str, at: Span) -> String {
        let (home, here) = (self.home(name), self.source.module(at));
        match home {
            Some(m) if m == here => apart(name).1.into(),
            // Another file imports the first one by its name.
            Some("") if !leads(self.source.called(""), name) => format!("{}.{name}", self.source.called("")),
            _ => self.outside(name),
        }
    }

    /// How any other module writes it.
    pub fn outside(&self, name: &str) -> String {
        let (module, own) = apart(name);
        if module.is_empty() || self.home(name).is_none() {
            name.into()
        } else if leads(short(module), own) {
            own.into()
        } else {
            format!("{}.{own}", short(module))
        }
    }

    /// The module of the program that defines this type or interface, if one does.
    pub fn home<'n>(&self, name: &'n str) -> Option<&'n str> {
        self.items.get(name).filter(|known| known.meaning == Meaning::Type).map(|_| apart(name).0)
    }

    /// Whether the program calls so what can be called or stand as a value: a function, a constant or a struct.
    pub fn makes(&self, name: &str) -> bool {
        self.items.get(name).is_some_and(|known| known.meaning == Meaning::Value) || self.home(name).is_some() && matches!(self.types.get(name), Some(TypeInfo { shape: ShapeTy::Struct(_), .. }))
    }

    /// Why what has this full name cannot be used at `at`, if it cannot.
    pub fn private(&self, name: &str, at: Span) -> Option<Diag> {
        let (module, own) = apart(name);
        let hidden = self.items.get(name).is_some_and(|known| !known.public) && module != self.source.module(at);
        hidden.then(|| self.keep_out(at, format!("`{own}`"), module))
    }

    /// Whether other modules can use this field of the type `name`.
    pub fn open_field(&self, name: &str, field: &str) -> bool {
        self.types.get(name).is_some_and(|t| t.shows(field))
    }

    /// Why a field of the type `name` cannot be used at `at`, if it cannot.
    pub fn private_field(&self, name: &str, field: &str, at: Span) -> Option<Diag> {
        let module = self.home(name)?;
        let hidden = module != self.source.module(at) && !self.open_field(name, field);
        hidden.then(|| self.keep_out(at, format!("the field `{field}` of `{name}`"), module))
    }

    fn keep_out(&self, at: Span, what: String, module: &str) -> Diag {
        let mut d = Diag::new("E0127", at, format!("{what} is private to the module `{}`", self.source.called(module)));
        d.hint(match written(module) {
            Some(_) => format!("`wave explain {module}` shows what it offers"),
            None => format!("write `pub` in front of it there, or let a public function of `{}` do this", short(self.source.called(module))),
        });
        d
    }

    /// Why there is no type or interface `name` at `at`.
    fn unnamed(&self, what: &str, name: &str, at: Span) -> Diag {
        let at = Span { end: at.start + name.len(), ..at };
        if let Some((module, own)) = name.split_once('.') {
            if let Some(d) = self.unimported(module, at) {
                return d;
            }
            if leads(module, own) && self.whole(name, at).is_none() {
                let mut d = Diag::new("E0101", at, format!("`{own}` is called like its module, so it has nothing in front"));
                d.fix(Fixer::Mechanical, format!("write `{own}`"), vec![Edit::Replace(at, own.into())]);
                return d;
            }
        }
        Diag::new("E0101", at, format!("there is no {what} `{name}`"))
    }

    /// Whether a call at `at` finds the methods of `interface` for the type `ty`. Those that no other file knows of
    /// would otherwise clash with what it has itself.
    pub fn in_reach(&self, interface: &str, ty: &str, at: Span) -> bool {
        let given = self.given.get(ty).is_some_and(|all| all.iter().any(|i| i == interface));
        given || self.home(interface).is_none_or(|m| m == self.source.module(at) || self.source.imports(m, at))
    }

    /// What to say where `module` stands for one of the program that this file does not import.
    pub fn unimported(&self, module: &str, at: Span) -> Option<Diag> {
        let known = self.modules.iter().any(|m| m == module) || self.source.part(at)?.names.contains_key(module);
        let library = written(module).filter(|_| !known).map(|_| module.to_string());
        let mut all = self.source.parts.iter().filter(|p| !known && !std::ptr::eq(*p, self.source.part(at).unwrap()) && short(self.source.called(&p.module)) == module);
        let name = library.or_else(|| {
            let (Some(one), None) = (all.next(), all.next()) else { return None };
            self.source.import_of(one, at)
        })?;
        let mut d = Diag::new("E0101", at, format!("`{module}` is not imported"));
        d.fix(Fixer::Mechanical, format!("add `import {name}`"), vec![Edit::AddImport(at, name)]);
        Some(d)
    }

    /// These type parameters, with the full names of their bounds.
    pub fn bounded(&self, generics: &[Generic]) -> Vec<Generic> {
        let full = |b: &Path| Path { at: b.at, parts: vec![self.whole(&b.text(), b.at).unwrap_or_else(|| b.text())] };
        generics.iter().map(|g| Generic { name: g.name.clone(), bounds: g.bounds.iter().map(full).collect() }).collect()
    }

    /// The interface called `name`, or why there is none that this file may use.
    fn interface_at(&self, name: &str, at: Span) -> Result<String, Diag> {
        let found = self.whole(name, at).filter(|n| self.methods.contains_key(n) || self.interfaces.contains_key(n));
        let found = found.ok_or_else(|| self.unnamed("interface", name, at))?;
        self.private(&found, at).map_or(Ok(found), Err)
    }
}

impl World {
    /// Who has the type or variant that is meant instead.
    pub fn whose(&self, name: &str) -> String {
        self.home(name).map_or("the library".into(), |home| format!("the module `{}`", self.source.called(home)))
    }

    /// The module that a type of the library shows in its name.
    fn module_of(&self, name: &str) -> Option<&String> {
        self.modules.iter().find(|m| [Some(name), name.strip_suffix("_err"), name.split_once('.').map(|n| n.0)].contains(&Some(m)))
    }

    /// The one type that is written with a module in front at `at` and that `fits`, by its full name and its own. Where two
    /// do, nobody can say which is meant.
    pub fn one_of_a_module(&self, at: Span, fits: impl Fn(&str, &str) -> bool) -> Option<&str> {
        let names = self.types.keys().map(String::as_str).chain(BUILTIN.iter().map(|b| b.0));
        let near = |name: &str| self.home(name).is_none_or(|home| self.items[name].public && self.source.part(at).is_some_and(|p| p.names.values().any(|m| m == home)));
        let mut all = names.filter(|name| fits(name, apart(name).1) && near(name) && self.spelled(name, at).contains('.'));
        all.next().filter(|_| all.next().is_none())
    }

    fn interface(&mut self, name: &Name, heads: &[Head], diags: &mut Vec<Diag>) {
        // `self` is the implementing type, so it acts as one more type parameter.
        let this = Generic { name: Name { at: name.at, text: "self".into() }, bounds: Vec::new() };
        let with_self = |h: &Head| Head { generics: h.generics.iter().cloned().chain([this.clone()]).collect(), ..h.clone() };
        let shown = self.items.get(&self.mine(name)).is_some_and(|known| known.public);
        let sigs = heads.iter().map(|h| Arc::new(self.sig(FnKind::Plain, shown, &with_self(h), diags))).collect();
        self.interfaces.insert(self.mine(name), sigs);
    }

    /// Looks at what types derive and at the `show` they have of their own, once every `impl` is known.
    fn derived(&self, files: &[&File], diags: &mut Vec<Diag>) {
        let defs: Vec<&TypeDef> = files.iter().flat_map(|f| types_of(f)).collect();
        // A type parameter is checked where the type is used.
        for (t, d) in defs.iter().flat_map(|t| t.derives.iter().filter(|d| DERIVES.contains(&d.text.as_str())).map(move |d| (t, d))) {
            let bound = Path { at: d.at, parts: vec![d.text.clone()] };
            let generics: Vec<Generic> = t.generics.iter().map(|g| Generic { bounds: vec![bound.clone()], ..g.clone() }).collect();
            if let Some(part) = self.parts(&self.mine(&t.name)).iter().find(|p| !self.meets(p, &d.text, &generics)) {
                let mut found = Diag::new("E0113", d.at, format!("`{}` holds a `{part}`, which has no `{}`", t.name.text, d.text));
                if let Some(way) = orderless(part, &d.text) {
                    found.hint(way);
                }
                diags.push(found);
            }
        }
        for item in files.iter().flat_map(|f| &f.items) {
            let ItemKind::Impl { interface, target, .. } = &item.kind else { continue };
            if interface.text() != "show" {
                continue;
            }
            let Some(t) = defs.iter().find(|t| self.whole(&target.name(), target.at).as_ref() == Some(&self.mine(&t.name))) else {
                diags.push(Diag::new("E0108", target.at, format!("only a type of this program may have its own `show`, and `{}` is none", target.name())));
                continue;
            };
            if let Some(d) = t.derives.iter().find(|d| d.text == "show") {
                let mut twice = Diag::new("E0102", interface.at, format!("`{}` derives `show` already", t.name.text));
                twice.because.push((d.at, "derived here".into()));
                diags.push(twice);
            }
            if let Some(part) = self.parts(&self.mine(&t.name)).iter().find(|p| self.holds_shared(p)) {
                diags.push(Diag::new("E0707", target.at, format!("`{}` holds `{part}`, which its `show` could change, and `\"{{x}}\"` changes nothing", t.name.text)));
            }
        }
    }

    /// Types may refer to each other in any order, so names go in before shapes.
    fn declare(&mut self, files: &[&File], diags: &mut Vec<Diag>) {
        let defs: Vec<&TypeDef> = files.iter().flat_map(|f| types_of(f)).collect();
        // The library is declared first, so what is there already is its own.
        for t in defs.iter().filter(|t| is_builtin(&t.name.text) || self.types.contains_key(&t.name.text)) {
            let name = &t.name.text;
            let whose = match self.module_of(name) {
                Some(module) => format!("the library's module `{module}`"),
                None => "the language".into(),
            };
            diags.push(Diag::new("E0102", t.name.at, format!("`{name}` is a type of {whose}")));
            self.refused.push(name.clone());
        }
        for t in &defs {
            let derives = t.derives.iter().map(|d| d.text.clone()).collect();
            // Whether it is opaque has to be known before any shape is.
            let shape = if matches!(&t.shape, Shape::Struct(fields) if fields.is_empty()) { ShapeTy::Struct(Vec::new()) } else { ShapeTy::Id };
            let private = if let Shape::Struct(fields) = &t.shape { fields.iter().filter(|f| !f.public).map(|f| f.name.text.clone()).collect() } else { Vec::new() };
            self.types.insert(self.mine(&t.name), TypeInfo { generics: self.bounded(&t.generics), kind: t.kind, shape, derives, private, arrays: None });
        }
        for t in &defs {
            let generics = self.bounded(&t.generics);
            let mut parts = |at: &Type| {
                let ty = self.ty(at, &generics, diags);
                if self.class(&ty) == Class::View {
                    let mut d = Diag::new("E0201", at.at, format!("`{ty}` is a reference and cannot be stored; keep an owned value, an id or a span"));
                    // The owned type that holds the same, where there is one.
                    fn owned(ty: &Ty) -> Option<Ty> {
                        match ty {
                            Ty::Named(n, _) if n == "str" => Some(Ty::Named("string".into(), Vec::new())),
                            Ty::Named(n, args) if n == "slice" => Some(Ty::Named("vec".into(), args.clone())),
                            Ty::Named(n, args) if n == "option" => Some(Ty::of("option", owned(&args[0])?)),
                            _ => None,
                        }
                    }
                    // It says more than what was said of the type argument.
                    diags.retain(|d| d.code != "E0201" || d.at != at.at);
                    if let Some(owned) = owned(&ty) {
                        d.hint(format!("write `{owned}`, which owns what it holds"));
                    }
                    diags.push(d);
                }
                ty
            };
            let shape = match &t.shape {
                Shape::Struct(fields) => ShapeTy::Struct(fields.iter().map(|f| (f.name.text.clone(), parts(&f.ty))).collect()),
                Shape::Enum(variants) => ShapeTy::Enum(variants.iter().map(|(n, tys)| (n.text.clone(), tys.iter().map(&mut parts).collect())).collect()),
                Shape::Id => ShapeTy::Id,
            };
            let name = self.mine(&t.name);
            if let ShapeTy::Enum(variants) = &shape {
                for (own, _) in variants {
                    let enums = self.variants.entry(own.clone()).or_default();
                    if let Err(i) = enums.binary_search(&name) {
                        enums.insert(i, name.clone());
                    }
                }
            }
            self.types.get_mut(&name).unwrap().shape = shape;
            for d in t.derives.iter().filter(|d| !DERIVES.contains(&d.text.as_str())) {
                diags.push(Diag::new("E0101", d.at, format!("`{}` cannot be derived; there are eq, hash, order and show", d.text)));
            }
        }
        for t in defs.iter().filter(|t| matches!(t.kind, Kind::Extern { .. })) {
            let Shape::Struct(fields) = &t.shape else {
                diags.push(Diag::new("E0801", t.name.at, "only a `struct` is laid out as in C; pass a number for an enum of C".into()));
                continue;
            };
            if t.kind == (Kind::Extern { linear: true }) && !fields.is_empty() {
                let mut d = Diag::new("E0801", t.name.at, format!("a `linear extern struct` is for what C makes and ends behind a pointer, so nothing here can know what is in `{}`", t.name.text));
                d.hint("leave the fields out, or put it into a `linear struct` of your own");
                diags.push(d);
            }
            for (_, field) in self.parts(&self.mine(&t.name)).iter().zip(fields).filter(|(ty, _)| self.class(ty) == Class::Linear) {
                let mut d = Diag::new("E0801", field.ty.at, "C may change a field at any time, so nobody could make sure that this pointer is used up".into());
                d.hint("declare a second `extern struct {}` without `linear`, for pointers that are only lent");
                diags.push(d);
            }
            for (ty, field) in self.parts(&self.mine(&t.name)).iter().zip(fields).filter(|(ty, _)| !self.in_c(ty, Meets::Field)) {
                let mut d = Diag::new("E0801", field.ty.at, format!("a `{ty}` in an `extern struct` has no layout in C"));
                if ty.is("cptr") {
                    d.message = format!("C may leave null in a field, and a `{ty}` is never null");
                    d.fix(Fixer::Semantic, "make it an `option`", Edit::around(field.ty.at, "option[", "]"));
                }
                diags.push(d);
            }
        }
        // Sizes first: the class of a type that holds itself is never reached.
        let inline = |n: &str| ["option", "result", "array"].contains(&n);
        let kept = self.kept(&inline);
        let endless: Vec<&&TypeDef> = defs.iter().filter(|t| self.holds_itself(&self.mine(&t.name), &|n| self.held(n, &inline, &kept))).collect();
        for t in &endless {
            diags.push(Diag::new("E0104", t.name.at, format!("`{}` contains itself, so it has no size; put a `box` or an id in between", t.name.text)));
        }
        // Callers must use up a linear value, so that is written on the type and never follows silently from a field.
        for t in defs.iter().filter(|t| !matches!(t.kind, Kind::Linear | Kind::Extern { .. }) && endless.is_empty()) {
            if let Some(part) = self.parts(&self.mine(&t.name)).into_iter().find(|p| self.class(p) == Class::Linear) {
                let mut d = Diag::new("E0406", t.name.at, format!("`{}` holds a `{part}`, which must be used up, so it must itself be declared `linear`", t.name.text));
                d.hint(format!("`type {} = linear …`", t.name.text));
                diags.push(d);
            }
        }
        if endless.is_empty() {
            let copied = defs.iter().filter(|t| t.kind == Kind::Copy).map(|t| self.mine(&t.name));
            let arrays: Vec<_> = copied.map(|name| (self.holds_array(&Ty::named(&name)), name)).collect();
            for (array, name) in arrays {
                self.types.get_mut(&name).unwrap().arrays = Some(array);
            }
        }
        for t in defs.iter().filter(|t| t.kind == Kind::Copy && endless.is_empty()) {
            for part in self.parts(&self.mine(&t.name)) {
                if self.class(&part) != Class::Copy {
                    diags.push(Diag::new("E0202", t.name.at, format!("`{}` is `copy` but holds a `{part}`, which is not", t.name.text)));
                }
            }
        }
    }

    /// The enums that have a variant `n`, where in each it stands, and what it carries.
    pub fn owners<'w>(&'w self, n: &'w str) -> impl Iterator<Item = (&'w String, &'w TypeInfo, usize, &'w Vec<Ty>)> {
        self.variants.get(n).into_iter().flatten().filter_map(move |name| {
            let info = &self.types[name];
            let ShapeTy::Enum(vs) = &info.shape else { return None };
            let i = vs.iter().position(|v| v.0 == n)?;
            Some((name, info, i, &vs[i].1))
        })
    }

    fn parts(&self, name: &str) -> Vec<Ty> {
        self.types.get(name).map_or(Vec::new(), TypeInfo::parts)
    }

    /// Whether a value of this type is somewhere in itself, where `held` says what is directly in one.
    fn holds_itself(&self, name: &str, held: &dyn Fn(&str) -> Vec<Ty>) -> bool {
        let (mut todo, mut seen) = (held(name), Vec::new());
        while let Some(ty) = todo.pop() {
            let Ty::Named(n, _) = ty else { continue };
            if n == name {
                return true;
            }
            if self.types.contains_key(&n) && !seen.contains(&n) {
                todo.extend(held(&n));
                seen.push(n);
            }
        }
        false
    }

    /// The types of all that a value of the type `name` has inside, not looking into other types of the file. A type of the
    /// library has its type arguments inside if it `holds` them, and one of the file those that are `kept`.
    pub fn held(&self, name: &str, holds: &dyn Fn(&str) -> bool, kept: &Kept) -> Vec<Ty> {
        let (mut out, mut todo) = (Vec::new(), self.parts(name));
        while let Some(ty) = todo.pop() {
            match &ty {
                Ty::Named(n, args) => todo.extend(args.iter().enumerate().filter(|(i, _)| match self.types.get(n) {
                    // One with too many is refused elsewhere.
                    Some(t) => t.generics.get(*i).is_some_and(|g| kept.contains(&(n.clone(), g.name.text.clone()))),
                    None => holds(n),
                }).map(|a| a.1.clone())),
                Ty::Fn(f) if holds("fn") => todo.extend(f.params.iter().map(|p| &p.1).chain([&f.ret]).chain(&f.fails).cloned()),
                Ty::Fn(_) | Ty::Param(_) | Ty::Int(_) | Ty::Never => {}
            }
            out.push(ty);
        }
        out
    }

    /// The type parameters of which a value has one inside. Each round finds those that lead to one found before.
    pub fn kept(&self, holds: &dyn Fn(&str) -> bool) -> Kept {
        let mut kept = Kept::new();
        loop {
            let all = self.types.iter().flat_map(|(n, t)| t.generics.iter().map(move |g| (n.clone(), g.name.text.clone())));
            let more: Vec<_> = all.filter(|p| !kept.contains(p) && self.held(&p.0, holds, &kept).contains(&Ty::Param(p.1.clone()))).collect();
            if more.is_empty() {
                return kept;
            }
            kept.extend(more);
        }
    }

    /// Whether a call of `key` holds this argument of type `ty` as if it changed it: it waits in C, on a thread of its own,
    /// with what has a C object inside that is owned once. A pointer that is copied is for whoever binds the library.
    pub fn held_by_c(&self, key: &(String, String), ty: &Ty) -> bool {
        self.holding.contains_key(key) && self.class(ty) == Class::Linear && self.inside(ty).iter().any(|n| n == "cptr")
    }

    /// The class inside a generic body, where a parameter with the bound `any` may turn out linear.
    pub fn class_in(&self, ty: &Ty, generics: &[Generic]) -> Class {
        let any = generics.iter().filter(|g| g.bounds.iter().any(|b| b.text() == "any"));
        // `fs.file` stands in for the worst such type.
        self.class(&ty.with(&any.map(|g| (g.name.text.clone(), Ty::named("fs.file"))).collect()))
    }

    /// Whether a number stands at this place in the brackets of a type, and not a type.
    fn takes_size(&self, name: &str, i: usize) -> bool {
        if name == "array" { i == 1 } else { self.types.get(name).and_then(|t| t.generics.get(i)).is_some_and(is_int) }
    }

    /// The names of all types in `ty`, however far inside.
    pub fn inside(&self, ty: &Ty) -> Vec<String> {
        let (mut todo, mut seen) = (vec![ty.clone()], Vec::new());
        while let Some(ty) = todo.pop() {
            let Ty::Named(name, args) = ty else { continue };
            // A number says which hook it is, and has nothing of the state.
            if name != "hook.id" {
                todo.extend(args);
            }
            if !seen.contains(&name) {
                todo.extend(self.parts(&name));
                seen.push(name);
            }
        }
        seen
    }

    /// The rows of `SHARED` for what is in `ty`.
    fn shared(&self, ty: &Ty) -> Vec<&'static (&'static str, bool, bool)> {
        let inside = self.inside(ty);
        SHARED.iter().filter(|s| inside.iter().any(|n| n == s.0)).collect()
    }

    /// Whether there may be something in it that its type does not name.
    pub fn holds_dyn(&self, ty: &Ty) -> bool {
        self.inside(ty).iter().any(|n| n == "dyn")
    }

    /// Whether values of it may be inside each other without end, so that what goes through one needs any amount of stack.
    pub fn nests(&self, ty: &Ty) -> bool {
        self.inside(ty).iter().any(|n| n == "dyn" || self.parts(n).iter().any(|t| self.inside(t).contains(n)))
    }

    pub fn holds_shared(&self, ty: &Ty) -> bool {
        !self.shared(ty).is_empty()
    }

    /// Why no `ty` crosses the border of an isolate, if that is so, for the part of it that is nearest.
    pub fn stays_out(&self, ty: &Ty, generics: &[Generic]) -> Option<String> {
        let (mut todo, mut seen) = (VecDeque::from([(String::new(), ty.clone())]), Vec::new());
        while let Some((path, ty)) = todo.pop_front() {
            let part = if path.is_empty() { "it".into() } else { format!("its `{path}`") };
            let Ty::Named(name, args) = &ty else {
                if self.meets(&ty, CROSSES, generics) || matches!(ty, Ty::Int(_)) {
                    continue;
                }
                return Some(format!("{part} has a type that is not known here, so it may hold what others can change"));
            };
            if let Some((name, why)) = STAYS_OUT.iter().find(|s| s.0 == name) {
                return Some(format!("{part} holds a `{name}`, {why}"));
            }
            if SHARED.iter().any(|s| s.0 == name) {
                return Some(format!("{part} can change while others have it"));
            }
            // A number says which hook it is, and has nothing of the state.
            if name == "hook.id" {
                continue;
            }
            // By name, since a type may hold ever larger ones of its own kind. Whatever differs in those is an argument.
            if self.types.contains_key(name) && !seen.contains(name) {
                seen.push(name.clone());
                let variants = self.variants(&ty).into_iter().flat_map(|(_, _, own, tys)| tys.into_iter().map(move |t| (own.clone(), t)));
                let under = |(own, t): (String, Ty)| (if path.is_empty() { own } else { format!("{path}.{own}") }, t);
                todo.extend(self.fields(&ty).into_iter().flatten().chain(variants).map(under));
            }
            todo.extend(args.iter().map(|a| (path.clone(), a.clone())));
        }
        None
    }

    /// Whether it holds what the runtime of tasks looks after.
    pub fn on_tasks(&self, ty: &Ty) -> bool {
        self.shared(ty).iter().any(|s| s.2)
    }

    /// Whether there may be a second one. A type parameter without `any` stands only for such types.
    pub fn copyable(&self, ty: &Ty, generics: &[Generic]) -> bool {
        self.class_in(ty, generics) < Class::Linear && self.shared(ty).iter().all(|s| s.1)
    }

    /// Whether a copy takes the same time, and no memory, whatever is inside. A `blob` is only counted once more.
    pub fn copies_at_once(&self, ty: &Ty) -> bool {
        self.class(ty) == Class::Copy || ty.is("blob")
    }

    /// Whether reading a value takes a copy, which refers to nothing. A type parameter may stand for more, so never one.
    pub fn copied(&self, ty: &Ty) -> bool {
        self.class(ty) == Class::Copy && !self.holds_array(ty)
    }

    /// Whether a `Copy` type has an array inside. A slice of that must point at the original, so reading it lends it.
    pub fn holds_array(&self, ty: &Ty) -> bool {
        let (mut todo, mut seen) = (vec![ty.clone()], Vec::new());
        while let Some(ty) = todo.pop() {
            match ty {
                Ty::Named(n, args) if self.types.get(&n).is_some_and(|t| t.arrays.is_some()) => {
                    if self.types[&n].arrays == Some(true) {
                        return true;
                    }
                    todo.extend(args);
                }
                Ty::Named(n, _) if n == "array" => return true,
                Ty::Named(n, args) if n != "handle" => {
                    todo.extend(args);
                    if !seen.contains(&n) {
                        todo.extend(self.parts(&n));
                        seen.push(n);
                    }
                }
                Ty::Named(..) | Ty::Fn(_) | Ty::Param(_) | Ty::Int(_) | Ty::Never => {}
            }
        }
        false
    }

    /// A type of the program is what it is declared as, or worse where a type argument is. That its parts are no worse is
    /// checked where it is declared, so nobody looks into it here: it may hold others without end.
    pub fn class(&self, ty: &Ty) -> Class {
        let Ty::Named(name, args) = ty else {
            return match ty {
                Ty::Fn(f) if !f.pointer => Class::View,
                Ty::Param(_) => Class::Owned,
                Ty::Fn(_) | Ty::Int(_) | Ty::Never | Ty::Named(..) => Class::Copy,
            };
        };
        // How many there are says nothing of what they are.
        let of_args = args.iter().enumerate().filter(|(i, _)| !self.takes_size(name, *i)).map(|(_, a)| self.class(a)).max().unwrap_or(Class::Copy);
        // This is asked for each argument that the interpreter passes, and most names differ at their start.
        let start = name.as_bytes().first();
        if let Some((_, _, b)) = BUILTIN.iter().find(|b| b.0.as_bytes().first() == start && b.0 == name) {
            return match b {
                Builtin::Is(c) => *c,
                Builtin::Holds(c) => of_args.max(*c),
            };
        }
        let Some(info) = self.types.get(name) else { return Class::Owned };
        let declared = match (info.kind, &info.shape) {
            (_, ShapeTy::Id) | (Kind::Copy, _) => Class::Copy,
            (Kind::Linear | Kind::Extern { linear: true }, _) => Class::Linear,
            // Of an opaque one there are only pointers, and those are numbers.
            (Kind::Extern { linear: false }, ShapeTy::Struct(fields)) if fields.is_empty() => Class::Copy,
            (Kind::Plain | Kind::Extern { linear: false }, _) => Class::Owned,
        };
        declared.max(of_args)
    }

    /// Whether `ty` is an `extern struct {}`: C knows what is in it, and nobody here does.
    pub fn opaque(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Named(n, _) if matches!(self.types.get(n), Some(TypeInfo { kind: Kind::Extern { .. }, shape: ShapeTy::Struct(fields), .. }) if fields.is_empty()))
    }

    /// The module that alone can make and take apart a `ty`.
    pub fn sealed(&self, ty: &Ty) -> Option<&'static str> {
        SEALED.iter().find(|s| ty.is(s)).map(|s| s.split_once('.').unwrap().0)
    }

    /// Whether `ty` has a type in C where it `meets` it.
    pub fn in_c(&self, ty: &Ty, meets: Meets) -> bool {
        let Ty::Named(_, args) = ty else { return *ty == Ty::Never };
        let row = self.row_in_c(ty);
        let inside = match row {
            "slice" => self.in_c(&args[0], Meets::Element),
            // C has no array of nothing.
            "array" => self.in_c(&args[0], Meets::Field) && matches!(args[1], Ty::Int(1..)),
            "option of a view" => self.in_c(&args[0], Meets::Read),
            _ => true,
        };
        inside && IN_C.iter().any(|c| c.0 == row && c.1.contains(&meets))
    }

    /// The name of its row in `IN_C`, if it has one.
    fn row_in_c<'t>(&self, ty: &'t Ty) -> &'t str {
        let Ty::Named(name, args) = ty else { return "" };
        match self.types.get(name) {
            _ if is_number(ty) || name == "bool" => "a number",
            Some(TypeInfo { kind: Kind::Extern { .. }, .. }) if !self.opaque(ty) => "an extern struct",
            _ if name == "option" => match self.row_in_c(&args[0]) {
                "cptr" => "option of a cptr",
                "cstr" | "slice" => "option of a view",
                "an extern struct" => "option of an extern struct",
                _ => "option",
            },
            _ => name,
        }
    }

    /// What a declaration of a C function may say.
    fn foreign(&self, sig: &Sig, f: &FnDef, diags: &mut Vec<Diag>) {
        let h = &f.head;
        for ((_, mode, ty), p) in sig.params.iter().zip(&h.params) {
            let meets = match mode {
                Mode::Read => Meets::Read,
                Mode::Mut => Meets::Mut,
                Mode::Move => Meets::Move,
            };
            if let Ty::Fn(f) = ty {
                callback::taken(self, f, *mode, p.ty.at, diags);
            } else if callback::behind(*mode, ty).is_none() && !self.in_c(ty, meets) {
                let word = match mode { Mode::Read => "", Mode::Mut => "mut ", Mode::Move => "move " };
                let mut d = Diag::new("E0801", p.ty.at, format!("C has no type for a `{word}{ty}` that it is given"));
                if ty.is("string") && *mode == Mode::Read {
                    d.fix(Fixer::Semantic, "write `cstr`, which any `string` passes as", vec![Edit::Replace(p.ty.at, "cstr".into())]);
                }
                diags.push(d);
            } else if *mode == Mode::Move && self.class(ty) != Class::Linear {
                let mut d = Diag::new("E0801", p.ty.at, format!("a `{ty}` may be used again after C had it, so `move` would say nothing"));
                d.hint("leave the `move` out, or write `linear extern struct {}` for what has to be ended once");
                diags.push(d);
            } else if *mode == Mode::Move && sig.needs.iter().any(|n| n == "suspend") {
                diags.push(Diag::new("E0803", p.ty.at, format!("`{}` waits for a thread, and may be called off before it has one. Then nobody would end this", sig.name)));
            }
        }
        if let Some(r) = h.ret.as_ref().filter(|_| !self.in_c(&sig.ret, Meets::Result)) {
            diags.push(Diag::new("E0801", r.ty.at, format!("C cannot give back a `{}`", sig.ret)));
        }
        let unsaid = [
            (h.fails.first().map(|p| p.at), "does not fail as a Wave function does, so it has no `fails`; it gives back a number that says how it went"),
            (h.ret.as_ref().filter(|_| sig.lends.is_some()).map(|r| r.ty.at), "lends nothing that Wave could follow"),
            (f.clauses.iter().find(|c| matches!(c.kind, ClauseKind::Changes(_))).map(|c| c.at), "may change all it is given as `mut`, and nothing here could check a `changes`"),
        ];
        for (at, why) in unsaid.into_iter().filter_map(|(at, why)| Some((at?, why))) {
            diags.push(Diag::new("E0803", at, format!("a C function {why}")));
        }
        callback::tied(sig, diags);
        if !sig.needs.iter().any(|n| covers(n, "ffi")) {
            let mut d = Diag::new("E0803", h.name.at, format!("`{}` is a C function, so calling it needs `ffi`", sig.name));
            d.fix(Fixer::Authority, "add `ffi` to its `needs`", Vec::new());
            diags.push(d);
        }
    }

    pub fn ty(&self, t: &Type, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        let ty = self.argument(t, generics, diags);
        World::of_values(t, ty, generics, diags)
    }

    /// `ty`, unless it is a number.
    fn of_values(t: &Type, ty: Ty, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        if !is_size(&ty, generics) {
            return ty;
        }
        diags.push(Diag::new("E0103", t.at, format!("`{ty}` is a number and no type, so it stands only in the brackets of one, such as `array[u8, {ty}]`")));
        Ty::Never
    }

    /// A type or a number, as both stand in brackets.
    pub fn argument(&self, t: &Type, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        let ty = self.written(t, generics, diags);
        if self.opaque(&ty) {
            diags.push(Diag::new("E0801", t.at, format!("only C knows what a `{ty}` is, so it is always behind a `cptr[{ty}]`")));
        } else if ty.is("cstr") {
            diags.push(Diag::new("E0801", t.at, "`cstr` is how a `string` passes to C, so it stands only in the parameters of an `extern \"c\"`".into()));
        }
        ty
    }

    /// A type in a declaration of a C function. Only there a view may be absent, which C gets as null.
    fn given_to_c(&self, t: &Type, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        match &t.kind {
            TypeKind::Path(name, of) if *name == ["option"] && matches!(&of[..], [Type { kind: TypeKind::Path(view, _), .. }] if *view == ["cstr"] || *view == ["slice"]) => {
                Ty::of("option", self.written(&of[0], generics, diags))
            }
            _ => {
                let ty = self.written(t, generics, diags);
                World::of_values(t, ty, generics, diags)
            }
        }
    }

    /// Like `argument`, where also those types may stand that only C can use.
    fn written(&self, t: &Type, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        match &t.kind {
            TypeKind::Int(n) => Ty::Int(*n),
            TypeKind::Fn(f) => closed(self.function(t.at, f, generics, diags)),
            TypeKind::Path(parts, args) => {
                let name = parts.join(".");
                if let ("dyn", [Type { at, kind: TypeKind::Path(interface, inner) }]) = (name.as_str(), &args[..]) {
                    let interface = interface.join(".");
                    if DERIVES.contains(&interface.as_str()) {
                        diags.push(Diag::new("E0125", *at, format!("`{interface}` cannot be a `dyn`: it has no method that could be called")));
                    }
                    let found = if inner.is_empty() { self.interface_at(&interface, *at) } else { Err(self.unnamed("interface", &interface, *at)) };
                    return Ty::of("dyn", Ty::named(&found.unwrap_or_else(|d| {
                        diags.push(d);
                        interface
                    })));
                }
                if let ("cptr", [to]) = (name.as_str(), &args[..]) {
                    let ty = self.written(to, generics, diags);
                    // Text of C needs no name of its own.
                    if ty != Ty::Never && !self.opaque(&ty) && !ty.is("c_char") && !matches!(ty, Ty::Param(_)) {
                        diags.push(Diag::new("E0801", to.at, format!("`{ty}` is no `extern struct {{}}`, and a `cptr` points only to those and to `c_char`")));
                    }
                    return Ty::of("cptr", ty);
                }
                let given = args;
                let args: Vec<Ty> = given.iter().map(|a| self.argument(a, generics, diags)).collect();
                if generics.iter().any(|g| g.name.text == name) && args.is_empty() {
                    return Ty::Param(name);
                }
                let written = name;
                let name = self.whole(&written, t.at).unwrap_or_default();
                diags.extend(self.private(&name, Span { end: t.at.start + written.len(), ..t.at }));
                let arity = if let Some((_, n, _)) = BUILTIN.iter().find(|b| b.0 == name) {
                    *n
                } else if let Some(info) = self.types.get(&name) {
                    info.generics.len()
                } else {
                    let mut d = self.unnamed("type", &written, t.at);
                    d.habit(&written);
                    if let Some(found) = self.one_of_a_module(t.at, |_, own| own == written) {
                        let near = self.spelled(found, t.at);
                        d.fix(Fixer::Mechanical, format!("{} has `{near}`", self.whose(found)), vec![Edit::before(t.at, near.strip_suffix(written.as_str()).unwrap())]);
                    }
                    diags.push(d);
                    return Ty::Never;
                };
                if arity != args.len() {
                    // Whoever wrote a refused name meant their own type, which has been told.
                    if !self.refused.contains(&written) {
                        diags.push(Diag::new("E0103", t.at, format!("`{name}` takes {arity} type arguments, and here are {}", args.len())));
                    }
                    return Ty::Never;
                }
                for (i, (a, t)) in args.iter().zip(given).enumerate() {
                    let size = self.takes_size(&name, i);
                    if *a == Ty::Never {
                        if let Some(d) = diags.iter_mut().rev().find(|d| size && d.at == t.at) {
                            d.hint("write the number itself, or a parameter such as `[n: int]`; no constant and no variable stands in a type");
                        }
                    } else if is_size(a, generics) != size {
                        diags.push(mistaken(&name, a, size, t.at));
                        return Ty::Never;
                    }
                }
                let table = self.in_constant && self.may_keep_texts(&name);
                // A list and a caught value may hold views, and are then views themselves.
                // The first so many of them may be views.
                let holds = [("items", 1), ("slice.two", 1), ("map.view", 2), ("array", 1), ("result", 1)].iter().find(|h| h.0 == name).map_or(0, |h| h.1);
                for a in args.iter().skip(holds).filter(|a| self.class(a) == Class::View && !(table && self.is_text(a))) {
                    let mut d = Diag::new("E0201", t.at, format!("`{a}` is a reference and cannot be a type argument"));
                    if name == "option" {
                        let whole = if let Ty::Named(n, of) = a && n == "slice" { Ty::Named("vec".into(), of.clone()) } else { Ty::Named("string".into(), Vec::new()) };
                        d.hint(format!("`{whole}?` with a `from` is a result that lends one or nothing, and `option[{whole}]` gives one away"));
                    }
                    diags.push(d);
                }
                if let Some(a) = args.first().filter(|a| name == "atomic" && !self.meets(a, "atomic.value", generics)) {
                    let mut d = Diag::new("E0113", t.at, format!("an `atomic` holds a `bool`, a whole number or an id, and not a `{a}`"));
                    if let Ty::Param(p) = a {
                        d.hint(format!("write `[{p}: atomic.value]`"));
                    }
                    diags.push(d);
                }
                if let Some(a) = args.first().filter(|a| name == "mutex" && !self.meets(a, "mutex.value", generics)) {
                    let why = callback::stays(self, a).unwrap_or_else(|| "nothing says what a type parameter stands for".into());
                    let mut d = Diag::new("E0717", t.at, format!("a `{a}` cannot be in a `mutex`, which threads share: {why}"));
                    if let Ty::Param(p) = a {
                        d.hint(format!("write `[{p}: mutex.value]`"));
                    }
                    diags.push(d);
                }
                Ty::Named(name, args)
            }
        }
    }

    /// A function type as it is written. Without `needs` it is open here, see `closed`.
    fn function(&self, at: Span, f: &FnType, generics: &[Generic], diags: &mut Vec<Diag>) -> Ty {
        let mut one = |t: &Type| self.ty(t, generics, diags);
        let params = f.params.iter().map(|(m, t)| (*m, one(t).passed(*m))).collect();
        let ret = f.ret.as_ref().map_or_else(unit, one);
        if self.class(&ret) == Class::View {
            diags.push(Diag::new("E0201", at, "a function type may not return a reference".into()));
        }
        let fails = f.fails.iter().map(|p| self.ty(&path_type(p), generics, diags)).collect();
        let needs = f.needs.as_ref().map(|ps| ps.iter().filter_map(|p| self.effect(p, false, diags)).collect());
        Ty::Fn(Arc::new(FnTy { pointer: f.pointer, mode: f.mode, params, ret, fails, needs }))
    }

    /// An effect, or the name of something whose effects are meant, which is `given`.
    fn effect(&self, e: &Effect, given: bool, diags: &mut Vec<Diag>) -> Option<String> {
        let (p, name) = (&e.path, e.path.text());
        if given {
            return Some(if e.wait { format!("{WAITS}{name}") } else { name });
        }
        if e.wait {
            diags.push(Diag::new("E0501", p.at, format!("`await` in `needs` goes in front of a function that is passed in, and `{name}` is none")));
            return None;
        }
        if has(&name) {
            return Some(name);
        }
        diags.push(Diag::new("E0501", p.at, format!("there is no effect `{name}`")));
        None
    }

    /// `shown` says whether other modules see this signature, so that what `from` names is a promise to them.
    fn sig(&self, kind: FnKind, shown: bool, h: &Head, diags: &mut Vec<Diag>) -> Sig {
        for b in h.generics.iter().flat_map(|g| &g.bounds) {
            let name = b.text();
            if !DERIVES.contains(&name.as_str()) && !BOUNDS.contains(&name.as_str()) && closed_bound(&name).is_none() {
                diags.extend(self.interface_at(&name, b.at).err());
            }
        }
        let generics = self.bounded(&h.generics);
        let read = if kind == FnKind::C { World::given_to_c } else { World::ty };
        let params: Vec<_> = h.params.iter().map(|p| {
            let ty = match &p.ty.kind {
                TypeKind::Fn(f) => {
                    let ty = self.function(p.ty.at, f, &generics, diags);
                    // What the clause names may need what it likes. C says nothing of what it needs, and whoever passes a
                    // function to it needs what that function needs.
                    if kind == FnKind::C || h.needs.iter().any(|e| e.path.text() == p.name.text) { ty } else { closed(ty) }
                }
                TypeKind::Path(..) | TypeKind::Int(_) => read(self, &p.ty, &generics, diags),
            };
            (p.name.text.clone(), p.mode, ty.passed(p.mode))
        }).collect();
        for (i, p) in h.params.iter().enumerate().filter(|(i, p)| h.params[..*i].iter().any(|q| q.name.text == p.name.text)) {
            diags.push(Diag::new("E0102", p.name.at, format!("parameter {} is also called `{}`", i + 1, p.name.text)));
        }
        let function = |n: &str| h.params.iter().any(|p| p.name.text == n && matches!(p.ty.kind, TypeKind::Fn(_)));
        let generic = |n: &str| generics.iter().any(|g| g.name.text == n);
        // A function `f` or a method `s.get`, whose failures and effects are meant.
        let given = |p: &Path| match p.parts.as_slice() {
            [f] => function(f),
            [t, _] => generic(t),
            _ => false,
        };
        for (p, effect) in h.needs.iter().map(|e| (&e.path, true)).chain(h.fails.iter().map(|p| (p, false))) {
            let n = p.parts[0].as_str();
            let meanings = [function(n), generic(n), effect && EFFECTS.iter().any(|e| covers(n, e))];
            if let Some(m) = p.parts.get(1).filter(|_| given(p)) {
                let bounds = generics.iter().filter(|g| g.name.text == n).flat_map(|g| &g.bounds).map(Path::text);
                let all: Vec<&String> = bounds.filter_map(|b| self.methods.get(&b)).flatten().collect();
                match all.iter().filter(|have| **have == m).count() {
                    0 => {
                        let mut d = Diag::new("E0101", p.at, format!("no bound of `{n}` has a method `{m}`"));
                        match all.iter().min_by_key(|have| distance(have, m)) {
                            Some(near) => d.fix(Fixer::Semantic, format!("write `{n}.{near}`"), vec![Edit::Replace(p.at, format!("{n}.{near}"))]),
                            None => d.hint("a clause names only what the interfaces have that a type parameter is bound by, as in `[t: shape]`"),
                        };
                        diags.push(d);
                    }
                    1 => {}
                    _ => diags.push(Diag::new("E0118", p.at, format!("`{}` has two meanings here, because two interfaces of `{n}` have it", p.text()))),
                }
            }
            if meanings.iter().filter(|m| **m).count() > 1 {
                let mut d = Diag::new("E0118", p.at, format!("`{n}` has two meanings here"));
                d.hint("give the parameter another name");
                diags.push(d);
            }
        }
        let ret = h.ret.as_ref().map_or_else(unit, |r| read(self, &r.ty, &generics, diags));
        let lends = h.ret.as_ref().filter(|r| r.mutable || r.optional || !r.from.is_empty()).map(|r| (r.mutable, r.optional));
        if matches!(&ret, Ty::Fn(f) if !f.pointer) {
            diags.push(Diag::new("E0201", h.name.at, "a closure is only passed down, so no function returns one".into()));
        }
        if ["array", "result"].iter().any(|n| ret.is(n)) && self.class(&ret) == Class::View {
            diags.push(Diag::new("E0201", h.name.at, format!("`{ret}` holds references, and no function gives one back")));
        }
        let from: &[Path] = h.ret.as_ref().map_or(&[], |r| &r.from);
        if kind != FnKind::C && from.is_empty() && (lends.is_some() || self.class(&ret) == Class::View) {
            let mut d = Diag::new("E0301", h.name.at, format!("`{}` returns a reference, so it must say `from` which parameter", h.name.text));
            // What is moved in dies with the call, and a small value has no part to point at.
            let could = |p: &&(String, Mode, Ty)| p.1 != Mode::Move && self.class(&p.2) != Class::Copy && (p.1 == Mode::Mut || !matches!(lends, Some((true, _))));
            let could: Vec<_> = params.iter().filter(could).collect();
            if could.is_empty() && !matches!(lends, Some((true, _))) && !kind.opens() {
                d.fix(Fixer::Semantic, "write `from const` if it is a literal, a constant or a part of one", vec![Edit::after(h.ret.as_ref().unwrap().at, " from const")]);
            }
            let own = h.ret.as_ref().filter(|r| r.optional && !r.mutable);
            let class = if could.len() == 1 && own.is_none() { Fixer::Mechanical } else { Fixer::Semantic };
            for (name, ..) in could {
                d.fix(class, format!("write `from {name}` after the result's type"), vec![Edit::after(h.ret.as_ref().unwrap().at, &format!(" from {name}"))]);
            }
            if let Some(r) = own {
                d.fix(Fixer::Semantic, format!("`{ret}?` only lends; write `option[{ret}]` to give a value away"), vec![Edit::Replace(r.at, format!("-> option[{ret}]"))]);
            }
            diags.push(d);
        }
        let alone = from.len() == 1;
        let from: Vec<Reach> = from.iter().filter_map(|path| {
            let name = &path.parts[0];
            if name == LASTING {
                let refused = [
                    (matches!(lends, Some((true, _))), "nothing changes what lasts as long as the program, so `from const` gives no `mut`", None),
                    (kind.opens(), "an `access fn` and an `iter fn` lend while their body runs, so neither takes `from const`", None),
                    (!alone, "`const` stands alone in a `from`", Some("a result that comes from a parameter may be a literal as it is, so leave `const` out")),
                ];
                for (_, why, hint) in refused.into_iter().filter(|r| r.0) {
                    let mut d = Diag::new("E0306", path.at, why.into());
                    if let Some(hint) = hint {
                        d.hint(hint);
                    }
                    diags.push(d);
                }
                return Some(Reach { param: LASTING.into(), fields: vec![], written: LASTING.into() });
            }
            let Some(i) = params.iter().position(|p| p.0 == *name) else {
                diags.push(Diag::new("E0101", path.at, format!("there is no parameter `{name}`")));
                return None;
            };
            if params[i].1 == Mode::Move {
                diags.push(Diag::new("E0302", path.at, format!("`{name}` is moved in and dies with the call, so nothing can be returned from it")));
            }
            let fields = self.reach(&params[i].2, path, shown, diags)?;
            Some(Reach { param: name.clone(), fields, written: path.text() })
        }).collect();
        let (like, named): (Vec<&Path>, Vec<&Path>) = h.fails.iter().partition(|p| given(p));
        let fails: Vec<Ty> = named.iter().map(|p| self.ty(&path_type(p), &generics, diags)).collect();
        for (ty, p) in fails.iter().zip(&named).filter(|(ty, _)| self.class_in(ty, &generics) >= Class::Linear) {
            diags.push(Diag::new("E0401", p.at, format!("`{ty}` cannot be an error, because an error may be dropped")));
        }
        let needs = h.needs.iter().filter_map(|p| self.effect(p, given(&p.path), diags)).collect();
        Sig {
            kind,
            name: h.name.text.clone(),
            generics,
            params,
            ret,
            lends,
            from,
            fails,
            fails_like: like.iter().map(|p| p.text()).collect(),
            needs,
        }
    }
}

impl World {
    /// The numbers of the fields that `path` leads through, from the parameter of type `ty` that it begins with.
    fn reach(&self, ty: &Ty, path: &Path, shown: bool, diags: &mut Vec<Diag>) -> Option<Vec<usize>> {
        let mut ty = ty.clone();
        let mut fields = Vec::new();
        for (step, field) in path.parts.iter().enumerate().skip(1) {
            // One that was refused for its type has said so.
            if ty == Ty::Never {
                return None;
            }
            let of = crate::check::peel(&ty).clone();
            let Some(has) = self.fields(&of) else {
                diags.push(Diag::new("E0117", path.at, format!("`from` goes through the fields of structs, and `{}` is a `{of}`", path.parts[..step].join("."))));
                return None;
            };
            let Some(i) = has.iter().position(|f| f.0 == *field) else {
                diags.push(Diag::new("E0117", path.at, format!("`{of}` has no field `{field}`")));
                return None;
            };
            let Ty::Named(name, _) = &of else { return None };
            if let Some(d) = self.private_field(name, field, path.at) {
                diags.push(d);
            } else if shown && !self.open_field(name, field) {
                let mut d = Diag::new("E0305", path.at, format!("`from {}` shows callers the field `{field}` of `{name}`, which is private", path.text()));
                d.hint(format!("name `{}` as a whole, or write `pub` in front of the field", path.parts[..step].join(".")));
                diags.push(d);
            }
            fields.push(i);
            ty = has[i].1.clone();
        }
        Some(fields)
    }

    /// What an `access fn` and an `iter fn` may take and give.
    fn yields(&self, sig: &Sig, h: &Head, diags: &mut Vec<Diag>) {
        if sig.kind == FnKind::Access {
            if sig.lends.is_none() && self.class(&sig.ret) != Class::View {
                diags.push(Diag::new("E0301", h.name.at, format!("`{}` lends a place, so it must say `from` which parameter", sig.name)));
            }
            return;
        }
        let linear = |ty: &Ty| self.class_in(ty, &sig.generics) == Class::Linear;
        for (_, p) in sig.params.iter().zip(&h.params).filter(|(s, _)| s.1 == Mode::Move && linear(&s.2)) {
            diags.push(Diag::new("E0409", p.name.at, format!("`{}` must be used up, and a loop may leave this `iter fn` before that; take it as `mut`", p.name.text)));
        }
        if sig.from.is_empty() && linear(&sig.ret) {
            diags.push(Diag::new("E0409", h.name.at, format!("`{}` would hand out values that each round must use up; `drain` does that", sig.name)));
        }
        if matches!(sig.lends, Some((_, true))) {
            diags.push(Diag::new("E0114", h.name.at, "an `iter fn` ends when there is nothing more, so its result takes no `?`".into()));
        }
    }

    fn implement(&mut self, generics: &[Generic], interface: &Path, target: &Type, fns: &[FnDef], diags: &mut Vec<Diag>) {
        let ty = self.ty(target, &self.bounded(generics), diags);
        let Ty::Named(type_name, _) = &ty else {
            // Nothing would ask for its methods or check their bodies. A type that is not known is reported already.
            if ty != Ty::Never {
                diags.push(Diag::new("E0108", target.at, format!("an `impl` is for a type with a name, and `{ty}` is none")));
            }
            return;
        };
        let name = match self.interface_at(&interface.text(), interface.at) {
            Ok(name) => name,
            Err(d) => return diags.push(d),
        };
        let wanted = self.interfaces[&name].clone();
        let homes: Vec<&str> = [&name, type_name].iter().filter_map(|n| self.home(n)).collect();
        if !homes.is_empty() && !homes.contains(&self.source.module(interface.at)) {
            let mut d = Diag::new("E0128", interface.at, format!("neither `{}` nor `{}` is of this module, so another could implement it too", self.outside(&name), self.outside(type_name)));
            d.hint(format!("move this to {}", homes.iter().map(|h| format!("`{}`", self.source.called(h))).collect::<Vec<_>>().join(" or ")));
            diags.push(d);
        }
        if type_name == "dyn" {
            diags.push(Diag::new("E0108", target.at, format!("a `{ty}` has the methods of its interface and no others")));
            return;
        }
        let key = (name.clone(), type_name.clone());
        if self.impls.contains(&key) {
            diags.push(Diag::new("E0102", interface.at, format!("`{name}` is already implemented for `{type_name}`")));
        }
        self.impls.push(key);
        self.targets.push((self.bounded(generics), ty.clone()));
        if self.home(type_name) == Some(self.source.module(interface.at)) {
            self.given.entry(type_name.clone()).or_default().push(name.clone());
        }
        let this = HashMap::from([("self".to_string(), ty.clone())]);
        for want in &wanted {
            let Some(def) = fns.iter().find(|f| f.head.name.text == want.name) else {
                diags.push(Diag::new("E0108", interface.at, format!("`{name}` also needs `fn {}`", want.name)));
                continue;
            };
            let head = Head { generics: generics.iter().chain(&def.head.generics).cloned().collect(), ..def.head.clone() };
            let shown = self.items.get(&name).is_none_or(|known| known.public);
            let sig = self.sig(FnKind::Plain, shown, &head, diags);
            // Each place that it may lend from is one that the interface names, or lies in one, whatever the parameter is
            // called here.
            let of = |s: &Sig, r: &Reach| s.params.iter().position(|p| p.0 == r.param);
            // What lasts as long as the program is less than any place.
            let within = sig.from.iter().all(|r| r.param == LASTING || want.from.iter().any(|w| of(want, w) == of(&sig, r) && r.fields.starts_with(&w.fields)));
            let asks = |g: &Generic| g.bounds.iter().map(Path::text).collect::<Vec<_>>();
            let own = |s: &Sig| s.generics.iter().filter(|g| g.name.text != "self" && !generics.iter().any(|h| h.name.text == g.name.text)).map(asks).collect::<Vec<_>>();
            let same = sig.params.len() == want.params.len()
                && sig.params.iter().zip(&want.params).all(|(a, b)| a.1 == b.1 && a.2 == b.2.with(&this))
                && sig.ret == want.ret.with(&this)
                && sig.lends == want.lends
                && within
                && own(&sig) == own(want)
                && sig.fails.iter().all(|f| want.fails.contains(f));
            if !same {
                let mut d = Diag::new("E0108", def.head.name.at, format!("`{}` does not match its declaration in `{name}`", want.name));
                if name == "show" {
                    d.hint("write `fn show(x: …, out: mut string) needs { alloc }`; `out` is empty, and what it holds in the end is shown");
                }
                diags.push(d);
            }
            for n in sig.needs.iter().filter(|n| !want.needs.iter().any(|w| covers(w, n))) {
                diags.push(Diag::new("E0503", def.head.name.at, format!("`{}` needs `{n}`, which `{name}` does not allow", want.name)));
            }
            // Who calls it by the interface may give it a function that pauses or fails, where the interface says so.
            for ((mine, ..), (theirs, ..)) in sig.params.iter().zip(&want.params) {
                let says = |s: &Sig, name: &str| s.needs.iter().any(|n| n.strip_prefix(WAITS) == Some(name));
                if says(want, theirs) && !says(&sig, mine) {
                    diags.push(Diag::new("E0503", def.head.name.at, format!("`{name}` lets `{theirs}` pause, so this has to say `needs {{ await {theirs} }}` too")));
                }
                if want.fails_like.contains(theirs) && !sig.fails_like.contains(mine) {
                    diags.push(Diag::new("E0122", def.head.name.at, format!("`{name}` lets `{theirs}` fail, so this has to say `fails {theirs}` too")));
                }
            }
            self.fns.insert((impl_module(&name, type_name), want.name.clone()), Arc::new(sig));
        }
        for f in fns.iter().filter(|f| !wanted.iter().any(|w| w.name == f.head.name.text)) {
            diags.push(Diag::new("E0108", f.head.name.at, format!("`{name}` has no `fn {}`", f.head.name.text)));
        }
    }

    /// The function that `s.get` in the clauses of `sig` means, where `ty` stands for `s`. What is inside a `dyn` is not
    /// known, so that does all that its interface allows.
    pub fn behind(&self, sig: &Sig, ty: &Ty, of: &str, method: &str) -> Option<&Arc<Sig>> {
        let Ty::Named(name, args) = ty else { return None };
        if name == "dyn" {
            return self.interfaces.get(&args[0].to_string())?.iter().find(|s| s.name == method);
        }
        // Another interface of the same type may have a method of this name too.
        let asked = |i: &str| sig.generics.iter().filter(|g| g.name.text == of).flat_map(|g| &g.bounds).any(|b| b.text() == i);
        let mut found = self.impls.iter().filter(|(i, t)| t == name && asked(i));
        found.find_map(|(i, t)| self.fns.get(&(impl_module(i, t), method.to_string())))
    }

    /// The variants of an enum, an option, a result or a union of errors, with their owner.
    pub fn variants(&self, ty: &Ty) -> Vec<(String, usize, String, Vec<Ty>)> {
        let Ty::Named(name, args) = ty else { return Vec::new() };
        let own = |i, n: &str, tys: Vec<Ty>| (name.clone(), i, n.to_string(), tys);
        match name.as_str() {
            "option" | "maybe" => vec![own(0, "none", vec![]), own(1, "some", vec![args[0].clone()])],
            "result" => vec![own(0, "ok", vec![args[0].clone()]), own(1, "err", vec![args[1].clone()])],
            "one_of" => args.iter().flat_map(|a| self.variants(a)).collect(),
            _ => {
                let Some(TypeInfo { generics, shape: ShapeTy::Enum(vs), .. }) = self.types.get(name) else { return Vec::new() };
                let map = bind_args(generics, args);
                vs.iter().enumerate().map(|(i, (n, tys))| own(i, n, tys.iter().map(|t| t.with(&map)).collect())).collect()
            }
        }
    }

    /// An enum of two variants, of which one holds nothing and the other a box or a pointer of C, has no tag: the pointer is
    /// null for the first. This says which variant has it, and which of its parts that is.
    pub fn null_box(&self, ty: &Ty) -> Option<(usize, usize)> {
        let variants = self.variants(ty);
        let full = match &variants[..] {
            [a, b] if !ty.is("one_of") && a.3.is_empty() != b.3.is_empty() => usize::from(a.3.is_empty()),
            _ => return None,
        };
        variants[full].3.iter().position(|t| t.is("cptr") || t.is("box")).map(|part| (full, part))
    }

    /// An error of the union that has no variants, so that no pattern names it.
    pub fn caseless<'t>(&self, ty: &'t Ty) -> Option<&'t Ty> {
        let Ty::Named(_, all) = ty else { return None };
        all.iter().filter(|_| ty.is("one_of")).find_map(|t| if t.is("one_of") { self.caseless(t) } else { self.variants(t).is_empty().then_some(t) })
    }

    fn may_keep_texts(&self, name: &str) -> bool {
        ["array", "option"].contains(&name) || matches!(self.types.get(name), Some(TypeInfo { shape: ShapeTy::Struct(_), .. }))
    }

    /// Whether it is a `str`, or a table of texts: an `array`, `option` or struct with a `str` in it and no other
    /// reference. Only a constant is such a table, so nothing may change one.
    pub fn is_text(&self, ty: &Ty) -> bool {
        ty.is("str") || self.keeps_texts(ty)
    }

    pub fn keeps_texts(&self, ty: &Ty) -> bool {
        let Ty::Named(name, args) = ty else { return false };
        self.may_keep_texts(name) && self.class(ty) == Class::View && args.iter().all(|a| self.class(a) != Class::View || self.is_text(a))
    }

    /// The types of the values that a value of `ty` holds. One of the library's that may hold any number of them holds
    /// them only where `all` says so.
    pub fn contents(&self, ty: &Ty, all: bool) -> Vec<Ty> {
        let Ty::Named(name, args) = ty else { return Vec::new() };
        if name == "one_of" {
            return args.clone();
        }
        if let Some((_, kept, far)) = KEEPERS.iter().find(|k| k.0 == name) {
            return if all || !far { kept.iter().map(|i| args[*i].clone()).collect() } else { Vec::new() };
        }
        let fields = self.fields(ty).into_iter().flatten().map(|f| f.1);
        fields.chain(self.variants(ty).into_iter().flat_map(|v| v.3)).collect()
    }

    pub fn fields(&self, ty: &Ty) -> Option<Vec<(String, Ty)>> {
        let Ty::Named(name, args) = ty else { return None };
        let TypeInfo { generics, shape: ShapeTy::Struct(fs), .. } = self.types.get(name)? else { return None };
        let map = bind_args(generics, args);
        Some(fs.iter().map(|(n, t)| (n.clone(), t.with(&map))).collect())
    }

    /// The functions of its module that use up a `ty` of the library, and `await` where they wait.
    pub fn ends(&self, ty: &Ty) -> Vec<String> {
        let Ty::Named(name, _) = ty else { return Vec::new() };
        let Some(module) = self.modules.iter().find(|m| name.strip_prefix(m.as_str()).is_some_and(|n| n.starts_with('.'))) else { return Vec::new() };
        let ends = |sig: &Sig| matches!(sig.params.as_slice(), [(_, Mode::Move, first), ..] if first.is(name) || matches!(first, Ty::Param(p) if sig.generics.iter().any(|g| g.name.text == *p && g.bounds.iter().any(|b| b.text() != "any" && self.meets(ty, &b.text(), &[])))));
        let of = self.fns.iter().filter(|((m, _), sig)| m == module && ends(sig));
        of.map(|((m, f), sig)| format!("{}{m}.{f}", if sig.needs.iter().any(|n| n == "suspend") { "await " } else { "" })).collect()
    }

    /// Whether `ty` meets `bound`. `generics` are the parameters in scope.
    pub fn meets(&self, ty: &Ty, bound: &str, generics: &[Generic]) -> bool {
        let (name, args) = match ty {
            Ty::Never => return true,
            Ty::Int(_) => return bound == "int",
            // One that may be a closure has something with it.
            Ty::Fn(f) => return bound == "any" || [CROSSES, "mutex.value"].contains(&bound) && f.pointer,
            Ty::Param(p) => {
                let has = |b: &str| generics.iter().any(|g| g.name.text == *p && g.bounds.iter().any(|x| x.text() == b));
                return has(bound) || bound == "any" || (["eq", "order", "show", "hash"].contains(&bound) && has("number") && bound != "hash") || bound == CROSSES && ["number", "int", "atomic.value"].iter().any(|b| has(b));
            }
            Ty::Named(name, args) => (name.as_str(), args),
        };
        let all = |ts: &[Ty]| ts.iter().all(|t| self.meets(t, bound, generics));
        let float = name == "f32" || name == "f64";
        if let Some((_, types, _)) = closed_bound(bound) {
            return types.contains(&name);
        }
        match bound {
            "any" => true,
            "number" => is_number(ty),
            "int" => false,
            "atomic.value" => name == "bool" || int_range(ty).is_some() || matches!(self.types.get(name), Some(TypeInfo { shape: ShapeTy::Id, .. })),
            "atomic.bits" => name == "bool" || int_range(ty).is_some(),
            CROSSES => self.stays_out(ty, generics).is_none(),
            "mutex.value" => callback::stays(self, ty).is_none(),
            "eq" | "hash" | "order" | "show" => match name {
                "bool" | "string" | "str" | "blob" | "unit" => true,
                "handle" => bound != "order" && bound != "show",
                _ if self.sealed(ty).is_some() => false,
                "array" => all(&args[..1]),
                "option" | "result" | "box" | "vec" | "slice" | "one_of" => all(args),
                _ if is_number(ty) => !float || bound == "show",
                _ if bound == "show" && self.implemented(ty, bound, generics) => true,
                _ => match self.types.get(name) {
                    Some(TypeInfo { shape: ShapeTy::Id, .. }) => bound != "show",
                    Some(info) => info.derives.iter().any(|d| d == bound) && args.iter().enumerate().all(|(i, t)| self.takes_size(name, i) || self.meets(t, bound, generics)),
                    None => false,
                },
            },
            interface => {
                // A call through a table takes its frame from the heap.
                let boxes = |s: &Arc<Sig>| ["suspend", "alloc"].map(|e| s.needs.iter().any(|n| n == e)) == [true, false];
                let built = name == "dyn" && args[0].is(interface) && !self.interfaces[interface].iter().any(boxes);
                built || self.implemented(ty, interface, generics)
            }
        }
    }

    fn implemented(&self, ty: &Ty, interface: &str, generics: &[Generic]) -> bool {
        self.impls.iter().zip(&self.targets).any(|(i, (of, target))| i.0 == interface && ty.is(&i.1) && self.is_a(ty, target, of, generics))
    }

    /// Whether the program says itself how a `ty` looks.
    pub fn shows_itself(&self, ty: &Ty) -> bool {
        self.impls.iter().any(|i| i.0 == "show" && ty.is(&i.1))
    }

    /// The types in the text of a `ty` that show themselves, and its type parameters, which may stand for such a type.
    /// What is in one of them is its own affair.
    pub fn shown(&self, ty: &Ty) -> Vec<Ty> {
        let (mut todo, mut seen, mut out) = (vec![ty.clone()], Vec::new(), Vec::new());
        if !self.impls.iter().any(|i| i.0 == "show") {
            return out;
        }
        while let Some(ty) = todo.pop() {
            let Ty::Named(name, args) = &ty else {
                out.extend(matches!(ty, Ty::Param(_)).then_some(ty));
                continue;
            };
            if self.shows_itself(&ty) {
                out.push(ty);
                continue;
            }
            todo.extend(args.iter().cloned());
            // By name, since a type may hold ever larger ones of its own kind. Whatever differs in those is an argument.
            if !seen.contains(name) {
                seen.push(name.clone());
                todo.extend(self.fields(&ty).into_iter().flatten().map(|f| f.1));
                todo.extend(self.variants(&ty).into_iter().flat_map(|v| v.3));
            }
        }
        out
    }

    /// Whether `ty` is `target` with something allowed in place of each parameter in `of`.
    fn is_a(&self, ty: &Ty, target: &Ty, of: &[Generic], generics: &[Generic]) -> bool {
        let (Ty::Named(_, args), Ty::Named(_, params)) = (ty, target) else { return false };
        let named = |t: &Ty| if let Ty::Param(p) = t { of.iter().find(|g| g.name.text == *p) } else { None };
        // `pair[t, t]` takes one type twice.
        let map = params.iter().zip(args).filter_map(|(p, a)| Some((named(p)?.name.text.clone(), a.clone()))).collect();
        *ty == target.with(&map) && params.iter().zip(args).all(|(p, a)| {
            let Some(g) = named(p) else { return true };
            let any = g.bounds.iter().any(|b| b.text() == "any");
            (any || self.copyable(a, generics)) && g.bounds.iter().all(|b| self.meets(a, &b.text(), generics))
        })
    }
}

/// The row of a bound that no type of a program can meet.
pub fn closed_bound(bound: &str) -> Option<&'static (&'static str, &'static [&'static str], &'static str)> {
    OPENED_BY.iter().find(|b| b.0 == bound)
}

pub fn impl_module(interface: &str, ty: &str) -> String {
    format!("{interface} for {ty}")
}

pub fn bind_args(generics: &[Generic], args: &[Ty]) -> HashMap<String, Ty> {
    generics.iter().map(|g| g.name.text.clone()).zip(args.iter().cloned()).collect()
}

/// Integer types with their smallest and largest value. Those of C are as on the machine this runs on, which is the one it
/// compiles for.
pub const INTS: &[(&str, i128, i128)] = &[
    ("i8", i8::MIN as i128, i8::MAX as i128),
    ("i16", i16::MIN as i128, i16::MAX as i128),
    ("i32", i32::MIN as i128, i32::MAX as i128),
    ("i64", i64::MIN as i128, i64::MAX as i128),
    ("u8", 0, u8::MAX as i128),
    ("u16", 0, u16::MAX as i128),
    ("u32", 0, u32::MAX as i128),
    ("u64", 0, u64::MAX as i128),
    ("c_char", ffi::c_char::MIN as i128, ffi::c_char::MAX as i128),
    ("c_short", ffi::c_short::MIN as i128, ffi::c_short::MAX as i128),
    ("c_ushort", 0, ffi::c_ushort::MAX as i128),
    ("c_int", ffi::c_int::MIN as i128, ffi::c_int::MAX as i128),
    ("c_uint", 0, ffi::c_uint::MAX as i128),
    ("c_long", ffi::c_long::MIN as i128, ffi::c_long::MAX as i128),
    ("c_ulong", 0, ffi::c_ulong::MAX as i128),
    ("c_longlong", ffi::c_longlong::MIN as i128, ffi::c_longlong::MAX as i128),
    ("c_ulonglong", 0, ffi::c_ulonglong::MAX as i128),
    ("c_size", 0, usize::MAX as i128),
];

/// Whether this is a number whose size is up to the target's C.
pub fn varies(ty: &Ty) -> bool {
    int_range(ty).is_some() && matches!(ty, Ty::Named(n, _) if n.starts_with("c_"))
}

/// What the language writes like a call, and nothing with a name in front of it.
pub(crate) const MADE_BY: &[(&str, &str)] = &[("some", "an `option`"), ("none", "an `option`"), ("ok", "a `result`"), ("err", "a `result`")];

/// Whether `name` is a type of the language or the library.
pub fn is_builtin(name: &str) -> bool {
    BUILTIN.iter().any(|b| b.0 == name)
}

/// How many bits a range of whole numbers takes.
pub fn width((lo, hi): (i128, i128)) -> u32 {
    128 - (hi - lo).leading_zeros()
}

pub fn int_range(ty: &Ty) -> Option<(i128, i128)> {
    let Ty::Named(name, _) = ty else { return None };
    INTS.iter().find(|i| i.0 == name).map(|i| (i.1, i.2))
}

pub fn is_float(ty: &Ty) -> bool {
    matches!(ty, Ty::Named(n, _) if n == "f32" || n == "f64")
}

pub fn is_number(ty: &Ty) -> bool {
    int_range(ty).is_some() || is_float(ty)
}

impl Ty {
    pub fn named(name: &str) -> Ty {
        Ty::Named(name.into(), Vec::new())
    }

    pub fn of(name: &str, arg: Ty) -> Ty {
        Ty::Named(name.into(), vec![arg])
    }

    pub fn is(&self, name: &str) -> bool {
        matches!(self, Ty::Named(n, _) if n == name)
    }

    /// The view in an `option`, as only a parameter of a C function has one. Clauses see the view, which is empty if absent.
    pub fn absent_view(&self) -> Option<&Ty> {
        match self {
            Ty::Named(n, of) if n == "option" && (of[0].is("cstr") || of[0].is("slice")) => Some(&of[0]),
            _ => None,
        }
    }

    /// The names of the types it is made of, each once.
    pub fn names(&self, out: &mut Vec<String>) {
        match self {
            Ty::Named(n, args) => {
                if !out.contains(n) {
                    out.push(n.clone());
                }
                args.iter().for_each(|a| a.names(out));
            }
            Ty::Fn(f) => f.params.iter().map(|p| &p.1).chain([&f.ret]).for_each(|t| t.names(out)),
            Ty::Param(_) | Ty::Int(_) | Ty::Never => {}
        }
    }

    /// Whether a type that is not known is a part of it.
    pub fn holds_never(&self) -> bool {
        match self {
            Ty::Named(_, args) => args.iter().any(Ty::holds_never),
            Ty::Never => true,
            Ty::Fn(_) | Ty::Param(_) | Ty::Int(_) => false,
        }
    }

    /// A `move fn`: it is called exactly once, on every path.
    pub fn runs_once(&self) -> bool {
        matches!(self, Ty::Fn(f) if f.mode == Mode::Move && !f.pointer)
    }

    /// A type parameter among the errors of a union.
    pub fn stands_open(&self) -> Option<&str> {
        let Ty::Named(_, all) = self else { return None };
        all.iter().filter(|_| self.is("one_of")).find_map(|t| if let Ty::Param(p) = t { Some(p.as_str()) } else { t.stands_open() })
    }

    /// Second-class, and yet owned by whoever has it, who may give it away by `move`.
    pub fn changes_hands(&self) -> bool {
        self.runs_once() || self.is("channel.slot")
    }

    /// Whether it is a function that may pause.
    pub fn waits(&self) -> bool {
        matches!(self, Ty::Fn(f) if f.needs.iter().flatten().any(|n| pauses(n)))
    }

    /// `f: mut fn(t)` reads as a mode, and it is also part of the function type.
    pub fn passed(self, mode: Mode) -> Ty {
        match self {
            Ty::Fn(f) if mode != Mode::Read && !f.pointer => Ty::Fn(Arc::new(FnTy { mode, ..(*f).clone() })),
            ty => ty,
        }
    }

    /// Replaces type parameters. `map.view[string]` becomes `str`, and `map.view` of anything else that thing.
    pub fn with(&self, map: &HashMap<String, Ty>) -> Ty {
        match self {
            Ty::Param(p) => map.get(p).cloned().unwrap_or_else(|| self.clone()),
            Ty::Named(n, args) => {
                let args: Vec<Ty> = args.iter().map(|a| a.with(map)).collect();
                match (n.as_str(), args.first()) {
                    ("map.view", Some(Ty::Named(s, _))) if s == "string" => Ty::named("str"),
                    ("map.view", Some(Ty::Named(..))) => args[0].clone(),
                    _ => Ty::Named(n.clone(), args),
                }
            }
            Ty::Fn(f) => Ty::Fn(Arc::new(FnTy {
                pointer: f.pointer,
                mode: f.mode,
                params: f.params.iter().map(|(m, t)| (*m, t.with(map))).collect(),
                ret: f.ret.with(map),
                fails: f.fails.iter().map(|t| t.with(map)).collect(),
                needs: f.needs.clone(),
            })),
            Ty::Int(_) | Ty::Never => self.clone(),
        }
    }
}

/// How an effect starts that comes from a function that is passed in and may pause.
pub const WAITS: &str = "await ";
/// The function or method behind such an effect.
pub fn passed(effect: &str) -> &str {
    effect.strip_prefix(WAITS).unwrap_or(effect)
}

/// Whether a call that needs this may pause.
pub fn pauses(need: &str) -> bool {
    need == "suspend" || need.starts_with(WAITS)
}

/// `io.fs` covers `io.fs.read`.
pub fn covers(have: &str, need: &str) -> bool {
    // `await f` allows all that `f` does.
    let have = if need.starts_with(WAITS) { have } else { passed(have) };
    need.strip_prefix(have).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

fn path_type(p: &Path) -> Type {
    Type { at: p.at, kind: TypeKind::Path(p.parts.clone(), Vec::new()) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What belongs to the language. Any other type would take a word from programs, so it stands behind its module.
    const LANGUAGE: &[&str] = &[
        "bool", "unit", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "result", "box", "dyn", "handle", "timed_out", "cptr", "cstr",
        "c_char", "c_short", "c_ushort", "c_int", "c_uint", "c_long", "c_ulong", "c_longlong", "c_ulonglong", "c_size",
    ];

    #[test]
    fn types_of_the_library_show_their_module() {
        let (w, _) = collect(Arc::default());
        let built_in = BUILTIN.iter().map(|b| b.0);
        let bare: Vec<&str> = w.types.keys().map(String::as_str).chain(built_in).filter(|n| !LANGUAGE.contains(n) && w.module_of(n).is_none()).collect();
        assert!(bare.is_empty(), "in no module: {bare:?}");
    }

    /// What the tables of SPEC.md name besides the library and the types of the language. `bare` is the end of some names.
    const NO_NAMES: &[&str] = &["some", "none", "ok", "err", "main", "test", "bare"];

    /// The functions that programs may call, with their module.
    fn functions() -> Vec<(&'static str, String)> {
        let declared = library().items.iter().filter_map(|i| if let ItemKind::Interface(module, heads) = &i.kind { Some((module.text.as_str(), heads)) } else { None });
        let declared = declared.filter(|(module, _)| !DERIVES.contains(module)).flat_map(|(module, heads)| heads.iter().map(move |h| (module, h.name.text.clone())));
        let in_wave = |(module, text): &(&'static str, &str)| {
            let (file, _) = crate::parse::parse(text).expect("the library parses");
            let public = file.items.into_iter().filter(|i| i.public);
            public.filter_map(|i| if let ItemKind::Fn(f) = i.kind { Some((*module, f.head.name.text)) } else { None }).collect::<Vec<_>>()
        };
        declared.chain(WRITTEN.iter().flat_map(in_wave)).collect()
    }

    /// What the guide shows of the library's functions: each is there, takes as many, gives what is said, and every error that
    /// it can fail with is named in its row.
    #[test]
    fn the_guide_and_the_library_agree() {
        let (w, _) = collect(Arc::default());
        let guide = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/experiments/agent/GUIDE.md")).unwrap();
        let mut wrong = vec![];
        for row in guide.split("\n## The library").nth(1).unwrap().lines().filter(|l| l.starts_with('|')).skip(2) {
            for quoted in row.split('`').skip(1).step_by(2) {
                let Some((called, rest)) = quoted.split_once('(') else { continue };
                let called = called.split('[').next().unwrap();
                let (module, name) = called.split_once('.').map_or((None, called), |(m, n)| (Some(m), n));
                if !name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_') || w.variants.contains_key(name) {
                    continue;
                }
                let mut depth = 0;
                let (mut commas, mut end) = (0, rest.len());
                for (i, c) in rest.char_indices() {
                    match c {
                        '(' | '[' | '{' => depth += 1,
                        ')' if depth == 0 => {
                            end = i;
                            break;
                        }
                        ')' | ']' | '}' => depth -= 1,
                        ',' if depth == 0 => commas += 1,
                        _ => {}
                    }
                }
                // `…` stands for arguments that are left out, and what is given to `…` is not counted.
                let count = (!rest[..end].contains('…')).then_some(if end == 0 { 0 } else { commas + 1 });
                let gives = rest[end..].split_once("-> ").map(|g| g.1);
                let found: Vec<_> = w.fns.iter().filter(|((m, n), _)| n == name && module.is_none_or(|own| own == m)).map(|f| f.1).collect();
                let fits = |s: &&Arc<Sig>| {
                    count.is_none_or(|c| c == s.params.len())
                        && gives.is_none_or(|g| s.ret.to_string().starts_with(g))
                        && s.fails.iter().all(|e| row.contains(&format!("`{e}`")))
                };
                if !found.iter().any(fits) {
                    wrong.push(quoted.to_string());
                }
            }
        }
        assert!(wrong.is_empty(), "not as the library has it: {wrong:?}");
    }

    #[test]
    fn the_spec_and_the_library_name_the_same() {
        let words = |text: &str| -> Vec<String> { text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').map(str::to_string).collect() };
        let has = |module: &str| -> Vec<String> { crate::explain::module(module).unwrap_or_default().lines().filter(|l| !l.trim_start().starts_with("//")).flat_map(words).collect() };
        // What stands between two of these, without what a call is given: `name`, `name(…)` or `module.name`.
        let quoted = |text: &str| -> Vec<String> { text.split('`').skip(1).step_by(2).map(|q| q.split('(').next().unwrap().to_string()).collect() };
        let spec = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/SPEC.md")).unwrap();
        let (mut unknown, mut named) = (vec![], HashMap::new());
        for row in spec.split("\n| Module | ").skip(1).flat_map(|table| table.lines().skip(2).take_while(|l| l.starts_with('|'))) {
            let modules = quoted(row.split('|').nth(1).unwrap());
            let known: Vec<String> = modules.iter().map(String::as_str).chain(["core", "vec", "slice", "items"]).flat_map(has).collect();
            let own = |q: &String| q.split_once('.').filter(|(m, _)| modules.iter().any(|own| own == m)).map_or(q.clone(), |(_, name)| name.to_string());
            for name in quoted(row).iter().map(own) {
                let word = name.len() > 1 && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
                if word && !known.contains(&name) && ![LANGUAGE, NO_NAMES].concat().contains(&&*name) && !library_modules().any(|m| m == name) {
                    unknown.push(format!("{}: {name}", modules.join(", ")));
                }
            }
            // A row may leave names to the section that it points to.
            let sections = spec.split("\n**").skip(1).filter(|s| s.split_once(".**").is_some_and(|(title, _)| row.contains(&format!("see {title}"))));
            let all: Vec<String> = [row].into_iter().chain(sections).flat_map(quoted).map(|q| own(&q)).collect();
            modules.into_iter().for_each(|m| named.entry(m).or_insert(vec![]).extend(all.clone()));
        }
        let unnamed: Vec<_> = functions().into_iter().filter(|(module, name)| !named.get(*module).is_some_and(|all| all.contains(name))).collect();
        assert!(unknown.is_empty() && unnamed.is_empty(), "not in the library: {unknown:?}; not in the tables: {unnamed:?}");
    }
}
