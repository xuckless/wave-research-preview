//! C types for Wave types, and the functions every type needs: drop, copy, eq, order, show and hash.

use crate::source::by_name;
use super::*;

/// Wave types with a C type of their own name. A `temp_file` is the bytes that it will have.
const NAMED: &[(&str, &str)] = &[
    ("bool", "bool"), ("unit", "unit"), ("i8", "int8_t"), ("i16", "int16_t"), ("i32", "int32_t"), ("i64", "int64_t"), ("u8", "uint8_t"),
    ("u16", "uint16_t"), ("u32", "uint32_t"), ("u64", "uint64_t"), ("f32", "float"), ("f64", "double"), ("handle", "handle"),
    ("string", "string"), ("str", "str"), ("items[str]", "pieces"), ("fs.file", "wave_source"), ("fs.temp_file", "string"), ("fs.appended", "int32_t"), ("net.reading", "int32_t"), ("net.writing", "int32_t"), ("net.listener", "int32_t"),
    ("cstr", "str"), ("signal", "wave_signal"), ("rand.repeatable", "wave_repeatable"), ("simd.u8x16", "wave_u8x16"), ("channel.sender", "wave_tx"), ("channel.receiver", "wave_rx"), ("channel.slot", "wave_slot"),
    ("clock.duration", "int64_t"), ("proc.child", "void *"), ("hook", "uint64_t"), ("hook.id", "void *"), ("mutex.word", "wave_mutex"),
    ("c_char", "c_char"), ("c_short", "c_short"), ("c_ushort", "c_ushort"), ("c_int", "c_int"), ("c_uint", "c_uint"),
    ("c_long", "c_long"), ("c_ulong", "c_ulong"), ("c_longlong", "c_longlong"), ("c_ulonglong", "c_ulonglong"), ("c_size", "c_size"),
];

/// Frees what a map and a pool have beside their elements.
const FREE_PLACES: &str = "wave_free(x->places, 2 * x->cap, sizeof *x->places)";
const FREE_SLOTS: &str = "if (x->free.cap) wave_free(x->free.data, x->free.cap, sizeof *x->free.data);";

/// What takes part in a channel, and how it stops doing so.
const ENDS: &[(&str, &str)] = &[("channel.sender", "wave_sender_drop(*x);"), ("channel.receiver", "wave_receiver_drop(*x);"), ("channel.slot", "wave_slot_drop(x);")];

pub fn named(ty: &str) -> Option<&'static str> {
    NAMED.iter().find(|k| k.0 == ty).map(|k| k.1)
}

/// Who owns the elements of a list.
#[derive(Clone, Copy, PartialEq)]
pub enum Kept {
    /// Somebody else.
    Lent,
    /// The same, while one of them is taken out: `slice.gap`.
    Lifted,
    /// This list, which grows when it is full.
    Grows,
    /// This list, which never moves: `buf`.
    Fixed,
    /// The same, and the first may lie anywhere, with the last ones in front of it: `ringbuf`.
    Round,
    /// All copies together: `blob`. The count of them lies in front of the elements.
    Shared,
}

impl Kept {
    /// Where the element `i` of the list at `x` is.
    fn nth(self) -> &'static str {
        match self {
            Kept::Round => "x->data[RING(*x, i)]",
            Kept::Lent | Kept::Lifted | Kept::Grows | Kept::Fixed | Kept::Shared => "x->data[i]",
        }
    }
}

/// How a type is laid out. Names that start with `$` are made here and never come from a program.
enum Shape {
    Scalar,
    Text,
    /// Bytes that only the library looks into.
    Opaque,
    List(Ty, Kept),
    Array(Ty, i128),
    Struct(Vec<(String, Ty)>),
    Enum(Vec<(String, Vec<Ty>)>),
    OneOf(Vec<Ty>),
    Box(Ty),
    /// `$ref[t]`: a pointer that owns nothing.
    Ref(Ty),
    /// `$out[t, e]`: what a function that can fail gives back.
    Out(Ty, Ty),
    Two(Ty),
    /// What is left of a slice that is handed out piece by piece. The type is that of a piece.
    Chunks(Ty),
    Map(Ty, Ty),
    Pool(Ty),
    Fn(Arc<FnTy>),
    /// A box and what its value can do, for the interface with this name.
    Dyn(String),
    /// An end of a channel or room in it, with what drops it.
    End(&'static str),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Glue {
    Drop,
    /// Drops what cannot nest in a value, and writes rows for the blocks that hang in it, see `wave_drop_deep`.
    Find,
    /// Gives the senders in a value to a task.
    Hold,
    Copy,
    Eq,
    Order,
    Show,
    /// Traps and shows both sides of a comparison. It is a call, so that a function with a contract stays short enough to be
    /// built in where it is called.
    Sides,
    Hash,
}

/// How a value is written out.
#[derive(Clone, Copy, PartialEq)]
pub enum Shown {
    /// Its parts, for the message of a failure. No code of the program runs.
    Parts,
    /// As `"{x}"` has it, where the program may say so itself. In a clause its contracts rest.
    Text { rests: bool },
}

pub fn reference(ty: &Ty) -> Ty {
    Ty::of("$ref", ty.clone())
}

pub fn number(ty: &Ty) -> &str {
    match ty {
        Ty::Named(n, _) => n,
        _ => unreachable!("a number type"),
    }
}

/// A C string literal. Octal escapes end after three digits, and `\?` avoids trigraphs.
pub fn quoted(s: &str) -> String {
    let one = |b: u8| match b {
        b'"' | b'\\' | b'?' => format!("\\{}", b as char),
        b' '..=b'~' => (b as char).to_string(),
        _ => format!("\\{b:03o}"),
    };
    format!("\"{}\"", s.bytes().map(one).collect::<String>())
}

/// Part of a C name that shows where it came from.
pub fn hint(s: &str) -> String {
    let words: Vec<&str> = s.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| !w.is_empty()).take(4).collect();
    words.join("_")
}

/// What a pointer leads to: of one to a place, as `lent` writes it, the place itself.
pub(super) fn pointee(pointer: &str) -> String {
    pointer.strip_prefix("(&").and_then(|p| p.strip_suffix(')')).map_or_else(|| format!("*{pointer}"), str::to_string)
}

impl<'a> Emit<'a> {
    fn shape(&self, ty: &Ty) -> Shape {
        let (name, args) = match ty {
            Ty::Named(name, args) => (name.as_str(), args),
            Ty::Fn(f) => return Shape::Fn(f.clone()),
            Ty::Param(_) | Ty::Int(_) | Ty::Never => return Shape::Scalar,
        };
        if let Some(end) = ENDS.iter().find(|e| e.0 == name) {
            return Shape::End(end.1);
        }
        match name {
            "string" | "str" => Shape::Text,
            "fs.file" | "fs.temp_file" | "fs.appended" | "net.reading" | "net.writing" | "net.listener" | "cstr" | "signal" | "rand.repeatable" | "simd.u8x16" | "proc.child" | "hook" | "hook.id" | "mutex.word" => Shape::Opaque,
            "vec" => Shape::List(args[0].clone(), Kept::Grows),
            "store" => Shape::List(args[1].clone(), Kept::Grows),
            "buf" => Shape::List(args[0].clone(), Kept::Fixed),
            "ringbuf" => Shape::List(args[0].clone(), Kept::Round),
            "blob" => Shape::List(Ty::named("u8"), Kept::Shared),
            "slice" => Shape::List(args[0].clone(), Kept::Lent),
            "items" if !args[0].is("str") => Shape::Chunks(args[0].clone()),
            "array" => Shape::Array(args[0].clone(), if let Ty::Int(n) = args[1] { n } else { unreachable!("lengths are known here") }),
            "box" => Shape::Box(args[0].clone()),
            "$ref" | "cptr" => Shape::Ref(args[0].clone()),
            "$out" => Shape::Out(args[0].clone(), args[1].clone()),
            "slice.gap" => Shape::List(args[0].clone(), Kept::Lifted),
            "slice.two" => Shape::Two(args[0].clone()),
            "atomic" => Shape::Struct(vec![("value".into(), args[0].clone())]),
            "mutex" => Shape::Struct(vec![("lock".into(), Ty::named("mutex.word")), ("value".into(), args[0].clone())]),
            "map" => Shape::Map(args[0].clone(), args[1].clone()),
            "pool" => Shape::Pool(args[0].clone()),
            "one_of" => Shape::OneOf(args.clone()),
            "dyn" => Shape::Dyn(args[0].to_string()),
            _ => {
                if let Some(fields) = self.w.fields(ty) {
                    return Shape::Struct(fields.into_iter().map(|(n, t)| (n, self.real(&t))).collect());
                }
                let variants = self.w.variants(ty);
                if variants.is_empty() { Shape::Scalar } else { Shape::Enum(variants.into_iter().map(|v| (v.2, v.3.iter().map(|t| self.real(t)).collect())).collect()) }
            }
        }
    }

    pub fn is_id(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Named(n, _) if matches!(self.w.types.get(n), Some(t) if matches!(t.shape, ShapeTy::Id)))
    }

    /// The number of the variant that the enum at `place` is.
    pub fn tag(&self, ty: &Ty, place: &str) -> String {
        match self.w.null_box(ty) {
            Some((full, part)) => format!("({place}.as.v{full}._{part} ? {full} : {})", 1 - full),
            None => format!("{place}.tag"),
        }
    }

    /// The variant `i` of an enum as a C initialiser.
    pub fn variant_of(&self, ty: &Ty, i: usize, parts: &[String]) -> String {
        let tag = self.w.null_box(ty).is_none().then(|| format!(".tag = {i}"));
        let parts = (!parts.is_empty()).then(|| format!(".as.v{i} = {{{}}}", parts.join(", ")));
        let said: Vec<String> = tag.into_iter().chain(parts).collect();
        format!("{{{}}}", if said.is_empty() { "0".into() } else { said.join(", ") })
    }

    /// The C name of a type. Its definition comes later, unless a value of it is needed first.
    pub fn c(&mut self, ty: &Ty) -> String {
        match ty {
            Ty::Never => return "unit".into(),
            Ty::Named(n, _) => {
                if let Some(c) = named(n).or_else(|| named(&ty.to_string())) {
                    return c.into();
                }
                if self.is_id(ty) {
                    return "uint32_t".into();
                }
            }
            Ty::Param(_) | Ty::Fn(_) | Ty::Int(_) => {}
        }
        let key = format!("{ty:?}");
        if let Some(name) = self.types.get(&key) {
            return name.clone();
        }
        let pointed = match self.shape(ty) {
            Shape::Ref(inner) => return format!("{} *", self.c(&inner)),
            Shape::Box(inner) => Some(self.c(&inner)),
            _ => None,
        };
        let name = known(&hint(&ty.to_string()), &key);
        self.types.insert(key, name.clone());
        let line = match (pointed, ty) {
            (Some(inner), _) => format!("typedef {inner} *{name};\n"),
            (None, Ty::Fn(f)) if f.needs.is_some() => {
                self.waiting_type(&name, f);
                if f.pointer { format!("typedef const wave_code *{name};\n") } else { format!("typedef struct {name} {name};\n") }
            }
            (None, Ty::Fn(f)) if f.pointer => {
                let (ret, params) = self.fn_parts(f);
                format!("typedef {ret} (*{name})({params});\n")
            }
            _ => format!("typedef struct {name} {name};\n"),
        };
        self.item(Part::Types, &name, line);
        self.undefined.push(ty.clone());
        name
    }

    /// Defines how the frame of any function of this type begins, for those who call it through a value.
    fn waiting_type(&mut self, name: &str, f: &FnTy) {
        let s = Signature::of_type(f);
        let ret = self.out_type(&s);
        let ret = self.c(&ret);
        let head = self.call_head(&s.params, &ret, true);
        self.define_frame(name, vec![], "", &head);
    }

    /// The C result and parameter list of a function type.
    pub fn fn_parts(&mut self, f: &FnTy) -> (String, String) {
        let s = Signature::of_type(f);
        let ret = self.out_type(&s);
        let ret = self.c(&ret);
        let params: String = s.params.iter().map(|(mode, ty)| format!(", {}", self.param_types(*mode, ty).join(", "))).collect();
        (ret, format!("void *, {}{params}", if self.p.tasks { "task *, int64_t" } else { "int64_t" }))
    }

    /// Writes every definition still missing. Defining one may name more.
    pub fn define_all(&mut self) {
        while let Some(ty) = self.undefined.pop() {
            self.define(&ty);
        }
    }

    fn define(&mut self, ty: &Ty) {
        let name = self.c(ty);
        self.whole.push(name.clone());
        if self.defined.insert(format!("{ty:?}")) {
            // What is held by value has to be complete first.
            let around = std::mem::take(&mut self.whole);
            let mut text = self.definition(ty, &name);
            // What is second-class is in nothing else.
            if let Some(text) = &mut text && matches!(ty, Ty::Named(n, _) if !n.starts_with('$')) && !self.is_view(ty) {
                text.push_str(&format!("WAVE_SIZED({name}, {});\n", Sizes::new(self.w).layout(ty).0));
            }
            let after = Some(std::mem::replace(&mut self.whole, around));
            self.items.extend(text.map(|text| Item { part: Part::Definitions, name, text, after }));
        }
    }

    fn definition(&mut self, ty: &Ty, name: &str) -> Option<String> {
        Some(match self.shape(ty) {
            Shape::Scalar | Shape::Text | Shape::Opaque | Shape::Box(_) | Shape::Ref(_) | Shape::End(_) => return None,
            Shape::List(elem, kept) => {
                let c = self.c(&elem);
                if kept == Kept::Grows {
                    self.item(Part::Methods, name, format!("WAVE_VEC({name}, {c})\n"));
                }
                let more = match kept {
                    Kept::Lent => "".into(),
                    Kept::Lifted => format!(", *at; {c} *lifted"),
                    Kept::Grows | Kept::Fixed => ", cap".into(),
                    // In this order, no two that change at different times are read as one.
                    Kept::Round => ", first, cap".into(),
                    Kept::Shared => ", *copies".into(),
                };
                format!("struct {name} {{ {c} *data; int64_t len{more}; }};\n")
            }
            Shape::Array(elem, n) => {
                self.define(&elem);
                format!("struct {name} {{ {} at[{}]; }};\n", self.c(&elem), n.max(1))
            }
            Shape::Struct(fields) => {
                let fields: String = fields.iter().map(|(n, t)| self.part(t, &format!("f_{n}"))).collect();
                let more = if ty.is("atomic.padded") { " char room[PADDED - 1];" } else { "" };
                let locks = if ty.is("atomic") { format!("NO_LOCK({name})\n") } else { String::new() };
                format!("struct {name} {{ {}{more} }};\n{locks}", if fields.is_empty() { "char none;" } else { &fields })
            }
            Shape::Enum(variants) => {
                let mut parts = String::new();
                for (i, (_, tys)) in variants.iter().enumerate().filter(|v| !v.1.1.is_empty()) {
                    let fields: String = tys.iter().enumerate().map(|(k, t)| self.part(t, &format!("_{k}"))).collect();
                    parts.push_str(&format!("struct {{ {fields} }} v{i}; "));
                }
                let tag = if self.w.null_box(ty).is_some() { "" } else if variants.len() > 256 { "uint32_t tag;" } else { "uint8_t tag;" };
                format!("struct {name} {{ {tag}{} }};\n", if parts.is_empty() { String::new() } else { format!(" union {{ {parts}}} as;") })
            }
            Shape::OneOf(tys) => {
                let parts: String = tys.iter().enumerate().map(|(k, t)| self.part(t, &format!("e{k}"))).collect();
                format!("struct {name} {{ uint8_t tag; union {{ {parts} }} as; }};\n")
            }
            Shape::Out(ok, err) => {
                let parts = self.part(&ok, "ok") + &self.part(&err, "err");
                format!("struct {name} {{ union {{ {parts} }}; bool failed; }};\n")
            }
            Shape::Two(elem) => {
                // Two views, or two pointers.
                let (c, star) = (self.part(&elem, "").replace(" ;", ""), if self.is_view(&elem) { "" } else { "*" });
                format!("struct {name} {{ {c} {star}a, {star}b; }};\n")
            }
            Shape::Chunks(piece) => format!("struct {name} {{ {} int64_t size; }};\n", self.part(&piece, "left")),
            Shape::Map(k, v) => {
                let (kc, vc) = (self.c(&k), self.c(&v));
                let (hash, eq) = (self.glue(Glue::Hash, &k), self.glue(Glue::Eq, &k));
                self.item(Part::Entries, name, format!("WAVE_MAP_ENTRY({name}, {kc}, {vc})\n"));
                self.item(Part::Methods, name, format!("WAVE_MAP({name}, {kc}, {vc}, {hash}, {eq})\n"));
                format!("WAVE_MAP_TYPE({name})\n")
            }
            Shape::Pool(elem) => {
                let c = self.c(&elem);
                self.item(Part::Entries, name, format!("WAVE_POOL_SLOT({name}, {c})\n"));
                self.item(Part::Methods, name, format!("WAVE_POOL({name}, {c})\n"));
                format!("WAVE_POOL_TYPE({name})\n")
            }
            Shape::Fn(f) if f.needs.is_some() => {
                if f.pointer {
                    return None;
                }
                format!("struct {name} {{ const wave_code *code; void *env; wave_box *room; }};\n")
            }
            Shape::Fn(f) => {
                let (ret, params) = self.fn_parts(&f);
                if f.pointer {
                    return None;
                }
                format!("struct {name} {{ {ret} (*call)({params}); void *env; }};\n")
            }
            Shape::Dyn(interface) => {
                let mut rows = String::new();
                for (method, f) in self.slots(&interface) {
                    if f.needs.is_some() {
                        rows.push_str(&format!(" const wave_code *m_{method}[2];"));
                        continue;
                    }
                    let (ret, params) = self.fn_parts(&f);
                    rows.push_str(&format!(" {ret} (*m_{method}[2])({params});"));
                }
                format!("struct {name}_table {{ size_t size; wave_sift *look; void *(*copy)(const void *);{rows} }};\nstruct {name} {{ void *self; const struct {name}_table *of; }};\n")
            }
        })
    }

    fn part(&mut self, ty: &Ty, name: &str) -> String {
        self.define(ty);
        format!("{} {name};", self.c(ty))
    }

    // ---- what a type can do

    pub fn needs_drop(&self, ty: &Ty) -> bool {
        // Each type once, or the time would double with each type that holds two of the next.
        let (mut todo, mut seen) = (vec![ty.clone()], Vec::new());
        while let Some(ty) = todo.pop() {
            if seen.contains(&ty) {
                continue;
            }
            match self.shape(&ty) {
                Shape::Text if ty.is("string") => return true,
                Shape::List(_, Kept::Grows | Kept::Fixed | Kept::Round | Kept::Shared) => return true,
                Shape::Box(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Dyn(_) | Shape::End(_) => return true,
                Shape::Array(elem, _) => todo.push(elem),
                Shape::Struct(fields) => todo.extend(fields.into_iter().map(|f| f.1)),
                Shape::Enum(variants) => todo.extend(variants.into_iter().flat_map(|v| v.1)),
                Shape::OneOf(tys) => todo.extend(tys),
                Shape::Text | Shape::List(..) | Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) => {}
            }
            seen.push(ty);
        }
        false
    }

    /// Whether `ty` holds a type that `is` one somewhere below.
    fn reaches(&self, ty: &Ty, is: &dyn Fn(&Ty) -> bool, seen: &mut Vec<Ty>) -> bool {
        let parts = match self.shape(ty) {
            Shape::List(t, Kept::Grows | Kept::Fixed | Kept::Round) | Shape::Array(t, _) | Shape::Box(t) | Shape::Pool(t) => vec![t],
            Shape::Struct(fields) => fields.into_iter().map(|f| f.1).collect(),
            Shape::Enum(variants) => variants.into_iter().flat_map(|v| v.1).collect(),
            Shape::OneOf(tys) => tys,
            Shape::Map(k, v) => vec![k, v],
            Shape::Scalar | Shape::Text | Shape::Opaque | Shape::List(_, Kept::Lent | Kept::Lifted | Kept::Shared) | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => vec![],
        };
        parts.into_iter().any(|p| {
            let new = !seen.contains(&p);
            if new {
                seen.push(p.clone());
            }
            is(&p) || new && self.reaches(&p, is, seen)
        })
    }

    /// The first statement of a function that calls itself for what is inside a value. A program has room for a very long
    /// chain of them, and the stack of C that calls may be small.
    pub(super) fn goes_down(&self, ty: &Ty) -> &'static str {
        let again = |t: &Ty| t == ty || matches!(self.shape(t), Shape::Dyn(_));
        let again = (matches!(self.root, Root::Library(_)) || self.p.called_back) && (matches!(self.shape(ty), Shape::Dyn(_)) || self.reaches(ty, &again, &mut vec![]));
        if again { "wave_go_down(); " } else { "" }
    }

    /// The name of the function that does `what` for `ty`, written on first use.
    pub fn glue(&mut self, what: Glue, ty: &Ty) -> String {
        let c = self.c(ty);
        let word = format!("{what:?}").to_lowercase();
        let name = if self.is_id(ty) { format!("{word}$id") } else if c.contains('$') { known(&format!("{word}_{}", hint(&ty.to_string())), &format!("{word} {ty:?}")) } else { format!("{word}${c}") };
        if self.glued.insert(name.clone()) {
            self.writing(&name, None, |cx| cx.write_glue(what, ty, &c, &name));
        }
        name
    }

    fn write_glue(&mut self, what: Glue, ty: &Ty, c: &str, name: &str) {
        let head = match what {
            Glue::Drop => format!("static void {name}(void *at)"),
            Glue::Find => format!("static uint64_t *{name}({c} *x, uint64_t *found)"),
            Glue::Hold => format!("static void {name}(void *at, uint64_t who)"),
            Glue::Copy => format!("static {c} {name}(const {c} *x)"),
            Glue::Eq => format!("static bool {name}(const {c} *x, const {c} *y)"),
            Glue::Order => format!("static int {name}(const {c} *x, const {c} *y)"),
            Glue::Show => format!("static void {name}(string *out, const {c} *x)"),
            Glue::Sides => {
                let taken = if self.by_pointer(ty, false) { format!("const {c} *") } else { format!("{c} ") };
                format!("static COLD void {name}(const char *what, {taken}a, {taken}b, wave_at at)")
            }
            Glue::Hash => format!("static uint64_t {name}(uint64_t h, const {c} *x)"),
        };
        let body = match what {
            Glue::Drop => format!("{c} *x = at; {}", self.drop_body(ty)),
            Glue::Find => self.find_body(ty) + "\nreturn found;",
            Glue::Hold => format!("{c} *x = at; {}", self.hold_body(ty)),
            Glue::Copy => self.copy_body(ty, c),
            Glue::Eq => self.eq_body(ty),
            Glue::Order => self.order_body(ty),
            Glue::Show => self.show_body(ty, Shown::Parts),
            Glue::Sides => {
                let (show, to) = (self.glue(Glue::Show, ty), if self.by_pointer(ty, false) { "" } else { "&" });
                format!("string text = string_empty, first = string_empty, second = string_empty; {show}(&first, {to}a); {show}(&second, {to}b);\nstring_c(&text, what); string_c(&text, \": the sides are \"); string_sides(&text, first, second);\nwave_trap_text(at, text);")
            }
            Glue::Hash => self.hash_body(ty),
        };
        let down = match what {
            Glue::Drop | Glue::Find | Glue::Sides => "",
            Glue::Hold | Glue::Copy | Glue::Eq | Glue::Order | Glue::Show | Glue::Hash => self.goes_down(ty),
        };
        self.function(name, &head, &format!("{down}{body}\n"));
    }

    /// A statement that drops what `place` holds, or nothing.
    pub fn drop_of(&mut self, ty: &Ty, place: &str) -> String {
        if !self.needs_drop(ty) {
            return String::new();
        }
        format!("{}(&{place});", self.glue(Glue::Drop, ty))
    }

    /// Whether a value of this type may have a sender in it that a deadlock would name. What is in a `dyn` or in a closure
    /// is not known, and what is in a channel belongs to nobody.
    pub fn sends(&self, ty: &Ty) -> bool {
        let sender = |t: &Ty| t.is("channel.sender");
        sender(ty) || self.reaches(ty, &sender, &mut vec![])
    }

    /// A statement that gives the senders at `place` to the task `who`, or nothing.
    pub fn hold_of(&mut self, ty: &Ty, place: &str, who: &str) -> String {
        if !self.sends(ty) {
            return String::new();
        }
        format!("{}(&{place}, {who});", self.glue(Glue::Hold, ty))
    }

    fn hold_body(&mut self, ty: &Ty) -> String {
        match self.shape(ty) {
            Shape::End(_) => "wave_sender_hold(*x, who);".into(),
            Shape::List(elem, kept) => format!("for (int64_t i = 0; i < x->len; i++) {}", self.hold_of(&elem, kept.nth(), "who")),
            Shape::Array(elem, n) => format!("for (int64_t i = 0; i < {n}; i++) {}", self.hold_of(&elem, "x->at[i]", "who")),
            Shape::Struct(fields) => fields.iter().map(|(n, t)| self.hold_of(t, &format!("x->f_{n}"), "who")).collect(),
            Shape::Enum(variants) => Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| tys.iter().enumerate().map(|(k, t)| self.hold_of(t, &format!("x->as.v{i}._{k}"), "who")).collect()),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| self.hold_of(&tys[0], &format!("x->as.e{i}"), "who"))
            }
            Shape::Box(inner) => format!("if (*x) {}", self.hold_of(&inner, "**x", "who")),
            Shape::Map(k, v) => {
                let each = self.hold_of(&k, "x->data[i].key", "who") + &self.hold_of(&v, "x->data[i].value", "who");
                format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {{ {each} }}")
            }
            Shape::Pool(elem) => format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {}", self.hold_of(&elem, "x->data[i].value", "who")),
            Shape::Scalar | Shape::Text | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) | Shape::Dyn(_) => unreachable!("no sender in it"),
        }
    }

    /// `case` lines for the variants that have something to do.
    fn switch(tag: &str, variants: &[(String, Vec<Ty>)], mut one: impl FnMut(usize, &str, &[Ty]) -> String) -> String {
        let arms: String = variants.iter().enumerate().map(|(i, (name, tys))| (i, one(i, name, tys))).filter(|a| !a.1.is_empty()).map(|(i, s)| format!("case {i}: {s} break; ")).collect();
        if arms.is_empty() { arms } else { format!("switch ({tag}) {{ {arms}}}") }
    }

    /// Whether something in a value of this type may lie in itself, at any depth, so that a loop has to free it.
    fn nests(&self, ty: &Ty) -> bool {
        let mut under = vec![ty.clone()];
        self.reaches(ty, &|_| false, &mut under);
        under.iter().any(|t| matches!(self.shape(t), Shape::Dyn(_)) || self.reaches(t, &|p| p == t, &mut vec![]))
    }

    fn drop_body(&mut self, ty: &Ty) -> String {
        match self.shape(ty) {
            Shape::Box(_) | Shape::Map(..) | Shape::Pool(_) | Shape::List(_, Kept::Grows | Kept::Fixed | Kept::Round) | Shape::Dyn(_) if self.nests(ty) => {
                format!("uint64_t own[LIST_ROW]; if ({}(x, own) != own) wave_drop_deep(own);", self.glue(Glue::Find, ty))
            }
            Shape::Text => "string_drop(x);".into(),
            Shape::List(_, Kept::Shared) => "if (x->copies && !COUNT_DOWN(x->copies)) wave_free(x->copies, 8 + x->len, 1);".into(),
            Shape::List(elem, kept) => {
                let each = self.drop_of(&elem, kept.nth());
                let each = if each.is_empty() { each } else { format!("for (int64_t i = 0; i < x->len; i++) {each} ") };
                format!("{each}if (x->cap) wave_free(ROOM(*x));")
            }
            Shape::Array(..) | Shape::Struct(_) | Shape::Enum(_) | Shape::OneOf(_) => self.each_part(ty, Self::drop_of),
            Shape::Box(inner) => {
                let inside = self.drop_of(&inner, "**x");
                format!("if (*x) {{ {inside} wave_free(*x, 1, sizeof **x); }}")
            }
            Shape::End(drop) => drop.into(),
            Shape::Map(k, v) => {
                let each = self.drop_of(&k, "x->data[i].key") + &self.drop_of(&v, "x->data[i].value");
                format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {{ {each} }} if (x->cap) wave_free(ROOM(*x)), {FREE_PLACES};")
            }
            Shape::Pool(elem) => {
                let each = self.drop_of(&elem, "x->data[i].value");
                format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {{ {each} }} if (x->cap) wave_free(ROOM(*x)); {FREE_SLOTS}")
            }
            Shape::Dyn(_) => unreachable!("anything may be in it, also another one"),
            Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) => unreachable!("nothing to drop"),
        }
    }

    /// Checks what the value at `x` holds, for `invariants_of`. Its blocks on the heap are looked into with `--audit`.
    pub(super) fn held_invariants(&mut self, f: &Func, ty: &Ty) -> String {
        let check = |cx: &mut Self, ty: &Ty, place: &str| {
            if f.guarded(cx.w, cx.p, ty, cx.audit).is_empty() {
                return String::new();
            }
            format!("{}(&{place}, message, {}); ", cx.invariants_of(f, ty), cx.passed("depth"))
        };
        if self.w.contents(ty, self.audit).is_empty() {
            return String::new();
        }
        match self.shape(ty) {
            Shape::Array(..) | Shape::Struct(_) | Shape::Enum(_) | Shape::OneOf(_) => self.each_part(ty, check),
            Shape::Box(inner) => {
                let inside = check(self, &inner, "**x");
                format!("if (*x) {{ {inside}}}")
            }
            Shape::List(elem, kept) => {
                let each = check(self, &elem, kept.nth());
                format!("for (int64_t i = 0; i < x->len; i++) {{ {each}}}")
            }
            Shape::Map(k, v) => {
                let each = check(self, &k, "x->data[i].key") + &check(self, &v, "x->data[i].value");
                format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {{ {each}}}")
            }
            Shape::Pool(elem) => {
                let each = check(self, &elem, "x->data[i].value");
                format!("for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) {{ {each}}}")
            }
            Shape::Text | Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => unreachable!("it holds no value of the program"),
        }
    }

    /// What `one` writes for each part that lies in the value itself, in the order in which they lie there.
    fn each_part(&mut self, ty: &Ty, one: impl Fn(&mut Self, &Ty, &str) -> String) -> String {
        match self.shape(ty) {
            Shape::Array(elem, n) => format!("for (int64_t i = 0; i < {n}; i++) {{ {} }}", one(self, &elem, "x->at[i]")),
            Shape::Struct(fields) => fields.iter().map(|(n, t)| one(self, t, &format!("x->f_{n}"))).collect(),
            Shape::Enum(variants) => Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| tys.iter().enumerate().map(|(k, t)| one(self, t, &format!("x->as.v{i}._{k}"))).collect()),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| one(self, &tys[0], &format!("x->as.e{i}")))
            }
            Shape::Text | Shape::List(..) | Shape::Box(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Dyn(_) | Shape::End(_) | Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_)
            | Shape::Chunks(_) | Shape::Fn(_) => unreachable!("not made of parts"),
        }
    }

    /// A statement that drops what `place` holds but for the blocks that may nest, which get rows.
    fn find_of(&mut self, ty: &Ty, place: &str) -> String {
        if self.nests(ty) { format!("found = {}(&{place}, found);", self.glue(Glue::Find, ty)) } else { self.drop_of(ty, place) }
    }

    /// A row may be written over `x` itself, so everything is read before.
    fn find_body(&mut self, ty: &Ty) -> String {
        match self.shape(ty) {
            Shape::Array(..) | Shape::Struct(_) | Shape::Enum(_) | Shape::OneOf(_) => self.each_part(ty, Self::find_of),
            Shape::Dyn(_) => "if (x->self) found = wave_found_dyn(found, x->self, x->of);".into(),
            Shape::Box(inner) => {
                let c = self.c(&inner);
                let kind = self.kind_of_block(&c, "BOX_ROW", |cx| cx.find_of(&inner, "x[i]"));
                format!("if (*x) found = wave_found_box(found, &{kind}, *x);")
            }
            Shape::List(elem, kept) => {
                let c = self.c(&elem);
                let kind = self.kind_of_block(&c, "LIST_ROW", |cx| cx.find_of(&elem, "x[i]"));
                format!("if (x->cap) {{ {}found = wave_found_list(found, &{kind}, x->data, x->len, x->cap); }}", if kept == Kept::Round { "WAVE_FROM_START(x); " } else { "" })
            }
            Shape::Map(k, v) => {
                let c = format!("{}_entry", self.c(ty));
                let kind = self.kind_of_block(&c, "LIST_ROW", |cx| format!("if (x[i].live) {{ {}{} }}", cx.find_of(&k, "x[i].key"), cx.find_of(&v, "x[i].value")));
                format!("if (x->cap) {{ {FREE_PLACES}; found = wave_found_list(found, &{kind}, x->data, x->len, x->cap); }}")
            }
            Shape::Pool(elem) => {
                let c = format!("{}_slot", self.c(ty));
                let kind = self.kind_of_block(&c, "LIST_ROW", |cx| format!("if (x[i].live) {{ {} }}", cx.find_of(&elem, "x[i].value")));
                format!("{FREE_SLOTS} if (x->cap) found = wave_found_list(found, &{kind}, x->data, x->len, x->cap);")
            }
            Shape::Text | Shape::End(_) | Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) => unreachable!("it cannot nest"),
        }
    }

    /// What `wave_drop_deep` has to know of the blocks with elements of the C type `c`. `each` drops the one at `x[i]`.
    fn kind_of_block(&mut self, c: &str, row: &str, each: impl FnOnce(&mut Self) -> String) -> String {
        let (look, name) = (self.looks_through(c, each), known("kind", &format!("{row} {c}")));
        self.data(&name, format!("static WAVE_KIND wave_kind {name} = {{{look}, sizeof({c}), {row}}};\n"));
        name
    }

    fn looks_through(&mut self, c: &str, each: impl FnOnce(&mut Self) -> String) -> String {
        let name = known("look", c);
        if self.glued.insert(name.clone()) {
            self.writing(&name, None, |cx| {
                let each = each(cx);
                cx.function(&name, &format!("static uint64_t *{name}(void *data, int64_t len, uint64_t *found)"), &format!("{c} *x = data; (void)x;\nfor (int64_t i = 0; i < len; i++) {{ {each} }}\nreturn found;\n"));
            });
        }
        name
    }

    /// A copy of the value at the pointer `from`.
    pub fn copy_of(&mut self, ty: &Ty, from: &str) -> String {
        if self.needs_drop(ty) { format!("{}({from})", self.glue(Glue::Copy, ty)) } else { pointee(from) }
    }

    /// What the work gave, for the caller to own. A large list of plain values changes its owner, and all else is copied.
    pub fn taken_out(&mut self, ty: &Ty, from: &str) -> String {
        let copy = self.copy_of(ty, from);
        match self.shape(ty) {
            Shape::Text => {}
            Shape::List(elem, Kept::Grows | Kept::Fixed | Kept::Round) if !self.needs_drop(&elem) => {}
            _ => return copy,
        }
        format!("wave_let_out(ROOM(*({from}))) ? *({from}) : {copy}")
    }

    /// Starts from the same bytes, and replaces what is owned.
    fn copy_body(&mut self, ty: &Ty, c: &str) -> String {
        let parts = match self.shape(ty) {
            Shape::Text => return "return string_copy(str_of(*x));".into(),
            Shape::List(_, Kept::Shared) => "if (x->copies) COUNT_UP(x->copies);".into(),
            Shape::List(elem, kept) => {
                let (plain, each) = (!self.needs_drop(&elem) && kept != Kept::Round, self.copy_of(&elem, &format!("&{}", kept.nth())));
                let elem = self.c(&elem);
                // In a loop Clang would have to expect that each element changes `y`.
                let all = if plain { format!("memcpy(y.data, x->data, (size_t)x->len * sizeof({elem}));") } else { format!("for (int64_t i = 0; i < x->len; i++) y.data[i] = {each};") };
                if kept == Kept::Fixed || kept == Kept::Round {
                    let first = if kept == Kept::Round { "y.first = 0; " } else { "" };
                    return format!("{c} y = *x; if (!y.cap) return y; {first}y.data = wave_alloc(y.cap, sizeof({elem})); {all} return y;");
                }
                return format!("{c} y = {{(void *)wave_nowhere, x->len, x->len}}; if (!y.cap) return y; y.data = wave_alloc(y.cap, sizeof({elem})); {all} return y;");
            }
            Shape::Array(elem, n) => format!("for (int64_t i = 0; i < {n}; i++) y.at[i] = {};", self.copy_of(&elem, "&x->at[i]")),
            Shape::Struct(fields) => fields.iter().filter(|f| self.needs_drop(&f.1)).cloned().collect::<Vec<_>>().iter().map(|(n, t)| format!("y.f_{n} = {}; ", self.copy_of(t, &format!("&x->f_{n}")))).collect(),
            Shape::Enum(variants) => Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| {
                tys.iter().enumerate().map(|(k, t)| if self.needs_drop(t) { format!("y.as.v{i}._{k} = {}; ", self.copy_of(t, &format!("&x->as.v{i}._{k}"))) } else { String::new() }).collect()
            }),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| format!("y.as.e{i} = {};", self.copy_of(&tys[0], &format!("&x->as.e{i}"))))
            }
            Shape::Box(inner) => {
                let copy = self.copy_of(&inner, "*x");
                format!("y = wave_alloc(1, sizeof *y); *y = {copy};")
            }
            Shape::Dyn(_) => "y.self = x->of->copy(x->self);".into(),
            // The checker keeps the other end and the room from being copied.
            Shape::End(_) => "y = wave_sender_copy(*x);".into(),
            Shape::Map(k, v) => {
                let (k, v) = (self.copy_of(&k, "&e->key"), self.copy_of(&v, "&e->value"));
                format!("y = {c}_new(); for (int64_t i = 0; i < x->len; i++) {{ {c}_entry *e = &x->data[i]; if (e->live) {c}_append(&y, {k}, {v}, {c}_hash(&e->key)); }}")
            }
            Shape::Pool(elem) => {
                let each = self.copy_of(&elem, "&x->data[i].value");
                format!(
                    "if (x->cap) {{ y.data = wave_alloc(x->cap, sizeof({c}_slot)); memcpy(y.data, x->data, (size_t)x->len * sizeof({c}_slot)); for (int64_t i = 0; i < x->len; i++) if (x->data[i].live) y.data[i].value = {each}; }} \
                     if (x->free.cap) {{ y.free.data = wave_alloc(x->free.cap, 4); memcpy(y.free.data, x->free.data, (size_t)x->free.len * 4); }}"
                )
            }
            Shape::Scalar | Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Fn(_) => String::new(),
        };
        format!("{c} y = *x; {parts} return y;")
    }

    /// Whether C compares these with its own operators.
    pub fn is_scalar(&self, ty: &Ty) -> bool {
        matches!(self.shape(ty), Shape::Scalar) && !ty.is("handle")
    }

    /// Whether the places `a` and `b` hold equal values.
    fn eq_of(&mut self, ty: &Ty, a: &str, b: &str) -> String {
        if self.is_scalar(ty) { format!("{a} == {b}") } else { format!("{}(&{a}, &{b})", self.glue(Glue::Eq, ty)) }
    }

    fn eq_body(&mut self, ty: &Ty) -> String {
        let all = |parts: Vec<String>| if parts.is_empty() { "true".to_string() } else { parts.join(" && ") };
        let list = |cx: &mut Self, elem: &Ty, at: &str, len: &str| format!("for (int64_t i = 0; i < {len}; i++) if (!({})) return false; return true;", cx.eq_of(elem, &format!("x->{at}[i]"), &format!("y->{at}[i]")));
        match self.shape(ty) {
            Shape::Text if ty.is("str") => "return str_eq(*x, *y);".into(),
            Shape::Text => "return str_eq(str_of(*x), str_of(*y));".into(),
            // Where equal means the same bytes, the system's search looks at many at once.
            Shape::List(elem, _) if elem.is("bool") || library::whole_number(&elem).is_some() => {
                "return x->len == y->len && (!x->len || memcmp(x->data, y->data, (size_t)x->len * sizeof *x->data) == 0);".into()
            }
            Shape::List(elem, _) => format!("if (x->len != y->len) return false; {}", list(self, &elem, "data", "x->len")),
            Shape::Array(elem, n) => list(self, &elem, "at", &n.to_string()),
            Shape::Struct(_) if ty.is(FLOAT) => "return wave_total(x->f_value) == wave_total(y->f_value);".into(),
            Shape::Struct(fields) => format!("return {};", all(fields.iter().map(|(n, t)| self.eq_of(t, &format!("x->f_{n}"), &format!("y->f_{n}"))).collect())),
            Shape::Enum(variants) => format!(
                "if ({} != {}) return false; {} return true;",
                self.tag(ty, "(*x)"),
                self.tag(ty, "(*y)"),
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| if tys.is_empty() { String::new() } else { format!("return {};", all(tys.iter().enumerate().map(|(k, t)| self.eq_of(t, &format!("x->as.v{i}._{k}"), &format!("y->as.v{i}._{k}"))).collect())) })
            ),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                format!("if (x->tag != y->tag) return false; {} return true;", Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| format!("return {};", self.eq_of(&tys[0], &format!("x->as.e{i}"), &format!("y->as.e{i}")))))
            }
            Shape::Box(inner) => format!("return {};", self.eq_of(&inner, "**x", "**y")),
            Shape::Scalar if ty.is("handle") => "return x->index == y->index && x->generation == y->generation;".into(),
            Shape::Scalar => "return *x == *y;".into(),
            Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => unreachable!("the checker asked for `eq`"),
        }
    }

    fn order_of(&mut self, ty: &Ty, a: &str, b: &str) -> String {
        format!("{}(&{a}, &{b})", self.glue(Glue::Order, ty))
    }

    /// The first part that differs decides.
    fn order_body(&mut self, ty: &Ty) -> String {
        let first = |parts: Vec<String>| parts.iter().map(|p| format!("if ((c = {p})) return c; ")).collect::<String>();
        let steps = match self.shape(ty) {
            Shape::Text if ty.is("str") => return "return str_order(*x, *y);".into(),
            Shape::Text => return "return str_order(str_of(*x), str_of(*y));".into(),
            Shape::List(elem, _) => {
                let each = self.order_of(&elem, "x->data[i]", "y->data[i]");
                return format!("for (int64_t i = 0; i < x->len && i < y->len; i++) {{ int c = {each}; if (c) return c; }} return (x->len > y->len) - (x->len < y->len);");
            }
            Shape::Array(elem, n) => format!("for (int64_t i = 0; i < {n}; i++) {}", first(vec![self.order_of(&elem, "x->at[i]", "y->at[i]")])),
            Shape::Struct(_) if ty.is(FLOAT) => return "int64_t a = wave_total(x->f_value), b = wave_total(y->f_value); return (a > b) - (a < b);".into(),
            Shape::Struct(fields) if ty.is(DOWN) => return format!("return {};", self.order_of(&fields[0].1, "y->f_value", "x->f_value")),
            Shape::Struct(fields) => first(fields.iter().map(|(n, t)| self.order_of(t, &format!("x->f_{n}"), &format!("y->f_{n}"))).collect()),
            Shape::Enum(variants) => format!(
                "if ((c = (int){} - (int){})) return c < 0 ? -1 : 1; {}",
                self.tag(ty, "(*x)"),
                self.tag(ty, "(*y)"),
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| first(tys.iter().enumerate().map(|(k, t)| self.order_of(t, &format!("x->as.v{i}._{k}"), &format!("y->as.v{i}._{k}"))).collect()))
            ),
            Shape::OneOf(tys) => {
                // Errors of different types go by the names of the types.
                let rank = |t: &Ty| tys.iter().filter(|o| by_name(number(o), number(t)).is_lt()).count().to_string();
                let ranks = tys.iter().map(rank).collect::<Vec<_>>().join(", ");
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                let same = Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| first(vec![self.order_of(&tys[0], &format!("x->as.e{i}"), &format!("y->as.e{i}"))]));
                format!("static const uint8_t rank[] = {{{ranks}}}; if (x->tag != y->tag) return rank[x->tag] < rank[y->tag] ? -1 : 1; {same}")
            }
            Shape::Box(inner) => return format!("return {};", self.order_of(&inner, "**x", "**y")),
            Shape::Scalar => return "return (*x > *y) - (*x < *y);".into(),
            Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => unreachable!("the checker asked for `order`"),
        };
        format!("int c; (void)c; {steps} return 0;")
    }

    /// How to call the function that writes a `ty` as `shown`, up to its arguments, and what to pass it at the end.
    pub(super) fn writer(&mut self, ty: &Ty, shown: Shown, depth: &str) -> (String, String) {
        let Shown::Text { rests } = shown else { return (self.glue(Glue::Show, ty), String::new()) };
        if self.w.shown(ty).is_empty() {
            return (self.glue(Glue::Show, ty), String::new());
        }
        let passed = format!(", {}", self.passed(depth));
        // Ids of different types are the same in C, and here they are not.
        let key = format!("text {ty:?} {rests}");
        if let Some(name) = self.instances.get(&key) {
            return (name.clone(), passed);
        }
        let name = known("text", &key);
        self.instances.insert(key, name.clone());
        let head = format!("static void {name}(string *out, const {} *x, {})", self.c(ty), self.context());
        let body = self.writing(&name, None, |cx| if cx.w.shows_itself(ty) { cx.own_show(ty, rests) } else { cx.show_body(ty, shown) });
        let down = self.goes_down(ty);
        self.function(&name, &head, &format!("{down}{body}\n"));
        (name, passed)
    }

    /// Calls the `show` of the program. It is promised an empty text, so it gets one unless it only appends.
    fn own_show(&mut self, ty: &Ty, rests: bool) -> String {
        let f = self.fns[&(impl_module("show", number(ty)).as_str(), "show")];
        let declared = self.w.interfaces["show"][0].clone();
        // The function that first shows this may be one where contracts rest.
        let outer = std::mem::take(&mut self.bare);
        let made = self.implementation(&declared, f, std::slice::from_ref(ty), &[], rests, f.at);
        self.bare = outer;
        let Some((name, _)) = made else { return String::new() };
        let x = if self.by_pointer(ty, false) { "x" } else { "*x" };
        let passed = self.passed("depth");
        if text::only_appends(f) {
            return format!("{name}({passed}, {x}, out);");
        }
        format!("string part = string_empty; {name}({passed}, {x}, &part); string_push(out, str_of(part)); string_drop(&part);")
    }

    fn show_of(&mut self, ty: &Ty, place: &str, shown: Shown) -> String {
        let (show, passed) = self.writer(ty, shown, "depth");
        format!("{show}(out, &{place}{passed}); ")
    }

    /// As `show_of`, for a value that stands in another: a text goes in quotes.
    fn show_part(&mut self, ty: &Ty, place: &str, shown: Shown) -> String {
        match self.shape(ty) {
            Shape::Text if ty.is("str") => format!("show_quoted(out, {place}); "),
            Shape::Text => format!("show_quoted(out, str_of({place})); "),
            Shape::Box(inner) => self.show_part(&inner, &format!("*{place}"), shown),
            _ => self.show_of(ty, place, shown),
        }
    }

    /// Text around the parts, with commas between.
    fn show_parts(&mut self, before: &str, parts: Vec<(String, Ty, String)>, after: &str, shown: Shown) -> String {
        let mut out = format!("string_c(out, {}); ", quoted(before));
        for (i, (label, ty, place)) in parts.iter().enumerate() {
            let label = format!("{}{label}", if i > 0 { ", " } else { "" });
            if !label.is_empty() {
                out.push_str(&format!("string_c(out, {}); ", quoted(&label)));
            }
            out.push_str(&self.show_part(ty, place, shown));
        }
        out + &format!("string_c(out, {});", quoted(after))
    }

    fn show_body(&mut self, ty: &Ty, shown: Shown) -> String {
        let list = |cx: &mut Self, elem: &Ty, at: &str, len: &str| {
            let each = cx.show_part(elem, &format!("x->{at}[i]"), shown);
            format!("string_c(out, \"[\"); for (int64_t i = 0; i < {len}; i++) {{ if (i) string_c(out, \", \"); {each} }} string_c(out, \"]\");")
        };
        match self.shape(ty) {
            Shape::Text if ty.is("str") => "string_push(out, *x);".into(),
            Shape::Text => "string_push(out, str_of(*x));".into(),
            Shape::List(elem, _) => list(self, &elem, "data", "x->len"),
            Shape::Array(elem, n) => list(self, &elem, "at", &n.to_string()),
            Shape::Struct(fields) => {
                let parts = fields.into_iter().map(|(n, t)| (format!("{n}: "), t, format!("x->f_{n}"))).collect();
                self.show_parts(&format!("{}(", self.w.outside(number(ty))), parts, ")", shown)
            }
            Shape::Enum(variants) => Self::switch(&self.tag(ty, "(*x)"), &variants, |i, name, tys| {
                if tys.is_empty() {
                    return format!("string_c(out, {});", quoted(name));
                }
                self.show_parts(&format!("{name}("), tys.iter().enumerate().map(|(k, t)| (String::new(), t.clone(), format!("x->as.v{i}._{k}"))).collect(), ")", shown)
            }),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| self.show_of(&tys[0], &format!("x->as.e{i}"), shown))
            }
            Shape::Box(inner) => self.show_of(&inner, "**x", shown),
            Shape::Scalar => match ty {
                _ if self.is_id(ty) => "string_c(out, \"id \"); show_int(out, *x);".into(),
                Ty::Named(n, _) if n == "handle" => "string_c(out, \"handle \"); show_int(out, x->index); string_c(out, \".\"); show_int(out, x->generation);".into(),
                Ty::Named(n, _) if n == "bool" || n == "f32" || n == "f64" => format!("show_{n}(out, *x);"),
                _ if int_range(ty).is_some_and(|r| r.1 > i64::MAX.into()) => "show_big(out, *x);".into(),
                _ if int_range(ty).is_some() => "show_int(out, *x);".into(),
                _ => "string_c(out, \"unit\");".into(),
            },
            // As in the interpreter: these are only ever shown when an assertion about their owner fails.
            Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => format!("string_c(out, {});", quoted("…")),
        }
    }

    fn hash_of(&mut self, ty: &Ty, place: &str) -> String {
        format!("h = {}(h, &{place}); ", self.glue(Glue::Hash, ty))
    }

    fn hash_body(&mut self, ty: &Ty) -> String {
        let steps = match self.shape(ty) {
            Shape::Text if ty.is("str") => return "return hash_text(h, *x);".into(),
            Shape::Text => return "return hash_text(h, str_of(*x));".into(),
            Shape::List(elem, _) => format!("h = wave_mix(h, (uint64_t)x->len); for (int64_t i = 0; i < x->len; i++) {}", self.hash_of(&elem, "x->data[i]")),
            Shape::Array(elem, n) => format!("for (int64_t i = 0; i < {n}; i++) {}", self.hash_of(&elem, "x->at[i]")),
            Shape::Struct(_) if ty.is(FLOAT) => "h = wave_mix(h, (uint64_t)wave_total(x->f_value));".into(),
            Shape::Struct(fields) => fields.iter().map(|(n, t)| self.hash_of(t, &format!("x->f_{n}"))).collect(),
            Shape::Enum(variants) => format!("h = wave_mix(h, {}); {}", self.tag(ty, "(*x)"), Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| tys.iter().enumerate().map(|(k, t)| self.hash_of(t, &format!("x->as.v{i}._{k}"))).collect())),
            Shape::OneOf(tys) => {
                let variants: Vec<_> = tys.iter().map(|t| (String::new(), vec![t.clone()])).collect();
                format!("h = wave_mix(h, x->tag); {}", Self::switch(&self.tag(ty, "(*x)"), &variants, |i, _, tys| self.hash_of(&tys[0], &format!("x->as.e{i}"))))
            }
            Shape::Box(inner) => self.hash_of(&inner, "**x"),
            Shape::Scalar if ty.is("handle") => "h = wave_mix(h, (uint64_t)x->index << 32 | x->generation);".into(),
            Shape::Scalar => "h = wave_mix(h, (uint64_t)*x);".into(),
            Shape::Opaque | Shape::Ref(_) | Shape::Out(..) | Shape::Two(_) | Shape::Chunks(_) | Shape::Map(..) | Shape::Pool(_) | Shape::Fn(_) | Shape::Dyn(_) | Shape::End(_) => unreachable!("the checker asked for `hash`"),
        };
        format!("{steps} return h;")
    }

    // ---- `dyn`

    /// The methods of an interface, as functions on what a `dyn` points to.
    fn slots(&mut self, interface: &str) -> Vec<(String, FnTy)> {
        let sigs = self.w.interfaces[interface].clone();
        sigs.iter().map(|sig| {
            // `self` is mentioned as the first parameter only, so what it stands for does not show.
            let s = self.signature(sig, &[Ty::Never], &[]).1;
            let fails = if s.err == Ty::Never { vec![] } else { vec![s.err] };
            (sig.name.clone(), FnTy { pointer: false, mode: Mode::Read, params: s.params[1..].to_vec(), ret: self.carried(&s.ret, s.how), fails, needs: s.waits.then(|| vec!["suspend".into()]) })
        }).collect()
    }

    /// The type of a method in the `dyn` that is the last of `types`, as a function value.
    pub fn slot_type(&mut self, types: &[Ty], method: &str) -> String {
        let Some(Shape::Dyn(interface)) = types.last().map(|t| self.shape(t)) else { unreachable!("a `dyn`") };
        let f = self.slots(&interface).into_iter().find(|s| s.0 == method).unwrap().1;
        self.c(&Ty::Fn(Arc::new(f)))
    }

    /// The table for values of type `ty` in a `dyn`. Each method is there twice: the second one leaves its contracts out,
    /// for a call from inside a clause.
    pub fn table(&mut self, dynamic: &Ty, ty: &Ty, span: Span) -> String {
        let key = format!("table {dynamic:?} {ty:?}");
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let name = known("table", &key);
        self.instances.insert(key, name.clone());
        let Shape::Dyn(interface) = self.shape(dynamic) else { unreachable!("only a `dyn` has a table") };
        let (d, c, copy) = (self.c(dynamic), self.c(ty), known("copy", &format!("copy {ty:?}")));
        let one = self.copy_of(ty, &format!("(const {c} *)x"));
        self.function(&copy, &format!("static void *{copy}(const void *x)"), &format!("{c} *y = wave_alloc(1, sizeof *y);\n*y = {one};\nreturn y;\n"));
        let look = self.looks_through(&c, |cx| cx.find_of(ty, "x[i]"));
        let mut row = format!("sizeof({c}), {look}, {copy}");
        // The function that first needs the table may be one where contracts rest.
        let rests = std::mem::take(&mut self.bare);
        for (sig, (method, to)) in self.w.interfaces[&interface].clone().iter().zip(self.slots(&interface)) {
            let f = self.fns[&(impl_module(&interface, number(ty)).as_str(), method.as_str())];
            let both: Vec<String> = [false, true].map(|bare| self.method(sig, f, ty, bare, span).map(|(first, call, from)| self.bridge(&from, &first, call, &to)).unwrap_or_default()).into();
            row.push_str(&format!(", {{{}}}", both.join(", ")));
        }
        self.bare = rests;
        self.item(Part::Data, &name, format!("static const struct {d}_table {name} = {{{row}}};\n"));
        name
    }

    /// The start of a call of `f` on the value in a box: what comes before, and the call with its first argument.
    fn method(&mut self, declared: &Sig, f: &'a Func, ty: &Ty, bare: bool, span: Span) -> Option<(String, Bridged, Signature)> {
        let (name, sig) = self.implementation(declared, f, std::slice::from_ref(ty), &[], bare, span)?;
        let (c, mode) = (self.c(ty), sig.params[0].0);
        let (first, value) = match mode {
            Mode::Move => (format!("{c} x = *({c} *)env; wave_free(env, 1, sizeof({c})); "), "x".to_string()),
            Mode::Read | Mode::Mut if self.by_pointer(ty, mode == Mode::Mut) => (String::new(), format!("({c} *)env")),
            Mode::Read | Mode::Mut => (String::new(), format!("*({c} *)env")),
        };
        Some((first, Bridged::Name(name, Some(value)), sig))
    }
}
