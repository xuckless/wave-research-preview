//! Expressions. Each is wanted as some type, to keep or to look at. What comes back is C that has no effects and stays
//! the same for the rest of the statement, so the order of evaluation is the order of the lines.

use super::room::same;
use super::*;
use crate::callback::{Behind, behind};

/// The value operands inside a place, evaluated before the place itself is looked at.
pub(super) enum Key {
    /// What a place without a name starts at.
    Base(String),
    One(String),
    /// From where, to where, and how long that is. The last holds once the first two have been looked at.
    Span(String, String, String),
    /// From there to the end, whose place is the length of what is sliced.
    From(String),
}

/// A finished call.
struct Done {
    got: Got,
    /// Whether it failed, what with, and the type of that. `None` for a call that cannot fail.
    failed: Option<(String, String, Ty)>,
    /// Whether it may end without a failure. A nursery whose block always leaves for somewhere else does not.
    ends: bool,
}

pub(super) fn literal(n: i128) -> String {
    match n {
        _ if n == i64::MIN as i128 => "INT64_MIN".into(),
        _ if n > i64::MAX as i128 => format!("{n}u"),
        _ if n < 0 => format!("({n})"),
        _ => n.to_string(),
    }
}

/// Written in base 16, which is exact.
pub(super) fn fraction(x: f64, single: bool) -> String {
    if x.is_nan() {
        return "NAN".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "INFINITY".into() } else { "(-INFINITY)".into() };
    }
    let (bits, suffix) = (if single { f64::from(x as f32) } else { x }.to_bits(), if single { "f" } else { "" });
    let (sign, power, digits) = (bits >> 63, (bits >> 52 & 0x7ff) as i64, bits & ((1 << 52) - 1));
    let (whole, power) = if power == 0 { (0, -1022) } else { (1, power - 1023) };
    format!("({}0x{whole}.{digits:013x}p{power}{suffix})", if sign == 1 { "-" } else { "" })
}

/// A value and not a pointer, of a `string` that is never freed.
fn text(s: &str) -> String {
    format!("(uint8_t *){}, {}, 0", quoted(s), s.len())
}

/// Whether `c` ends in the question which of two elements is greater, and `then` only steps a number on by it, as in a
/// heap. The answer is mostly a coin toss, so a jump would be guessed wrong half the time. A search for the greatest element
/// is none: there `then` sets the place of the best one, which is seldom.
fn is_toss(c: &Ex, then: &Block, other: bool) -> bool {
    let last = match &c.kind {
        ExKind::Binary(BinOp::And, _, b) => b,
        _ => c,
    };
    let ExKind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, b) = &last.kind else { return false };
    let is_element = |e: &Ex| matches!(e.kind, ExKind::Index(..)) && int_range(&e.ty).is_some();
    let [only] = &then.stmts[..] else { return false };
    let StKind::Assign(Some(BinOp::Add | BinOp::Sub), to, by) = &only.kind else { return false };
    !other && then.value.is_none() && is_element(a) && is_element(b) && matches!((&to.kind, &by.kind), (ExKind::Local(_), ExKind::Int(_)))
}

impl<'a> Emit<'a> {
    // ---- what comes back

    /// Evaluates `e` as a `want`.
    pub(super) fn value(&mut self, e: &'a Ex, want: &Ty, how: How) -> String {
        match &e.kind {
            ExKind::Block(b) => self.block(b, want, how),
            ExKind::If(c, then, other) => {
                let toss = is_toss(c, then, other.is_some());
                let c = self.condition(c);
                let c = if toss { format!("__builtin_unpredictable({c})") } else { c };
                let result = self.result(want, how);
                let (yes, no) = (result.clone(), result.clone());
                self.either(
                    &c,
                    |cx| {
                        cx.inside(then, want, how, &yes);
                        cx.let_go(e.at, 0);
                    },
                    |cx| {
                        if let Some(o) = other {
                            cx.arm(o, want, how, &no);
                        }
                        cx.let_go(e.at, 1);
                    },
                );
                self.arrived(result, want, how)
            }
            // A place that is absent: the caller sees that its block never ran.
            ExKind::NoRef if want.is("unit") => "0".into(),
            ExKind::With { binds, value, body, other } if let ExKind::Lock(all) = &value.kind => self.locked(binds, all, body, other.as_ref(), e.at, want, how),
            ExKind::With { binds, value, body, other } if value.opens().is_some() => self.open_with(binds[0], value, body, other.as_ref().map(|o| (o, e.at)), false, want, how),
            ExKind::With { binds, value, body, other } => self.with(binds, value, body, other.as_ref(), e.at, want, how),
            ExKind::Match { mode, value, arms } => {
                let ty = self.real(&value.ty);
                let taken = if *mode == Mode::Move { How::Own } else { How::Lend(*mode == Mode::Mut) };
                let v = self.value(value, &ty, taken);
                self.take(&v);
                let place = match taken {
                    How::Own => self.temp(&ty, taken, &v),
                    How::Lend(mutable) if self.by_pointer(&ty, mutable) => format!("(*{v})"),
                    How::Lend(_) => v,
                };
                let result = self.result(want, how);
                self.arms(arms, 0, *mode, &place, &ty, e.at, want, how, &result);
                self.arrived(result, want, how)
            }
            ExKind::CatchBlock(call, name, body) => {
                let Done { got, failed, ends } = self.call(call);
                let Some((failed, error, from)) = failed else { return self.coerce(got, want, how) };
                let result = self.result(want, how);
                let (yes, no) = (result.clone(), result.clone());
                self.either(
                    &failed,
                    |cx| cx.scoped(Kind::Block, |cx| {
                        cx.caught(*name, &error, &from);
                        cx.inside(body, want, how, &yes);
                    }),
                    |cx| cx.scoped(if how == How::Own { Kind::Statement } else { Kind::Block }, |cx| {
                        cx.state.dead |= !ends;
                        let v = cx.received(got, want, how);
                        cx.fill(&no, &v);
                    }),
                );
                self.arrived(result, want, how)
            }
            ExKind::Str(s) if want.is("str") => format!("TEXT({})", quoted(s)),
            ExKind::Str(s) if want.is("string") && matches!(how, How::Lend(_)) => {
                // Lives on after the function, which may hand it back.
                let name = known("text", s);
                self.data(&name, format!("static string {name} = {{{}}};\n", text(s)));
                format!("(&{name})")
            }
            ExKind::Closure { captures, params, body, .. } => self.closure(captures, params, body, want),
            ExKind::FnName(name) => {
                let lends = std::mem::take(&mut self.lends);
                match self.named(name, want) {
                    Some(code) => self.function_value(want, &code, "0", lends),
                    None => self.refuse(e.at, format!("the C function `{name}` as a value")),
                }
            }
            _ => {
                let got = self.raw(e, how);
                self.coerce(got, want, how)
            }
        }
    }

    /// Gives the error of a failed call its name.
    fn caught(&mut self, name: usize, error: &str, from: &Ty) {
        let to = self.local_type(name);
        let error = self.widened(error, from, &to);
        self.bind(name, &error, self.scopes.len() - 1);
    }

    /// Like `value`, for what is stored or passed on. A number leaves the wide arithmetic of a clause here.
    pub(super) fn stored(&mut self, e: &'a Ex, want: &Ty, how: How) -> String {
        let v = self.value(e, want, how);
        self.narrow(v, want, how, e.at)
    }

    fn narrow(&mut self, v: String, ty: &Ty, how: How, span: Span) -> String {
        if !self.clause || int_range(ty).is_none() || how == How::Lend(true) || self.state.dead {
            return v;
        }
        let (name, c) = (self.name("n"), self.c(ty));
        let declared = self.declare(&c, &name);
        self.line(format!("{declared} = fit_{}({v}, {});", number(ty), self.at(span)));
        name
    }

    fn condition(&mut self, e: &'a Ex) -> String {
        self.value(e, &Ty::named("bool"), How::Lend(false))
    }

    /// Something to compare or compute with, seen through any box.
    fn operand(&mut self, e: &'a Ex) -> (String, Ty) {
        let ty = peel(&self.real(&e.ty)).clone();
        (self.value(e, &ty, How::Lend(false)), ty)
    }

    /// A new variable that holds `v`.
    pub(super) fn temp(&mut self, ty: &Ty, how: How, v: &str) -> String {
        let (name, c) = (self.name("v"), self.variable_type(ty, how));
        let declared = self.declare(&c, &name);
        self.line(format!("{declared} = {v};"));
        name
    }

    /// Notes that the variable `c` holds something to free until somebody takes it.
    pub(super) fn own(&mut self, c: &str, ty: &Ty) {
        if !self.state.dead && self.needs_drop(ty) {
            self.state.live.push(true);
            let live = Some(self.state.live.len() - 1);
            self.scopes.last_mut().unwrap().slots.push(Slot { c: c.into(), ty: ty.clone(), live });
        }
    }

    /// Whoever asked for the value `c` now frees it.
    pub(super) fn take(&mut self, c: &str) {
        let known = self.locals.len();
        let hit = self.scopes.iter().rev().flat_map(|s| s.slots.iter().rev()).find(|s| s.c == c).and_then(|s| s.live);
        if let Some(l) = hit.filter(|l| *l >= known) {
            self.state.live[l] = false;
        }
    }

    /// Gives a value a place until its statement ends, and returns a pointer to it.
    fn keep(&mut self, v: &str, ty: &Ty) -> String {
        self.take(v);
        let (name, c) = (self.name("kept"), self.c(ty));
        let drops = self.needs_drop(ty);
        // It may belong to a statement around the block that is being written.
        let i = self.scopes.iter().rposition(|s| matches!(s.kind, Kind::Statement)).unwrap();
        let owner = self.bodies.iter().rposition(|b| b.base <= i).unwrap();
        let seen = self.reach(self.bodies.len() - 1, owner, &name, &c);
        self.line(format!("{seen} = {v};"));
        let declared = self.declare(&c, &name);
        let scope = &mut self.scopes[i];
        scope.ahead.push_str(&format!("{declared} = {{0}};\n"));
        if drops {
            scope.slots.push(Slot { c: name.clone(), ty: ty.clone(), live: None });
        }
        format!("(&{seen})")
    }

    fn owned(&mut self, ty: Ty, v: &str) -> Got {
        let c = self.temp(&ty, How::Own, v);
        self.own(&c, &ty);
        Got { c, ty, form: Form::Owned }
    }

    /// What a variable filled in as `how` holds.
    fn seen(&self, c: String, ty: Ty, how: How) -> Got {
        let form = match how {
            How::Own => Form::Owned,
            How::Lend(mutable) => if self.by_pointer(peel_maybe(&ty).unwrap_or(&ty), mutable) { Form::Pointer } else { Form::Value },
        };
        Got { c, ty, form }
    }

    fn pointer(&mut self, got: Got) -> String {
        match got.form {
            Form::Pointer => got.c,
            Form::Owned | Form::Value => self.keep(&got.c, &got.ty),
        }
    }

    /// Like `coerce`, for the result of a call, which nobody owns yet.
    fn received(&mut self, got: Got, want: &Ty, how: How) -> String {
        if let Form::Owned = got.form {
            self.own(&got.c, &got.ty);
        }
        self.coerce(got, want, how)
    }

    /// Takes the implicit steps from one type to another: into a box, to a view, or to one of several errors.
    fn coerce(&mut self, got: Got, want: &Ty, how: How) -> String {
        if self.state.dead || want.is("unit") || *want == Ty::Never || got.ty == Ty::Never {
            return "0".into();
        }
        if let Some(inner) = peel_maybe(want) {
            let How::Lend(mutable) = how else { unreachable!("a lent result is not kept") };
            return match got.form {
                Form::Pointer if !self.by_pointer(inner, mutable) => {
                    let name = self.temp(want, how, "{0}");
                    let option = Ty::of("option", inner.clone());
                    let c = self.c(&option);
                    self.line(format!("if ({0}) {name} = ({c}){1};", got.c, self.variant_of(&option, 1, &[format!("*{}", got.c)])));
                    name
                }
                _ => got.c,
            };
        }
        if got.ty == *want {
            return match (how, &got.form) {
                (How::Own, Form::Pointer) => {
                    let copy = self.copy_of(want, &got.c);
                    self.owned(want.clone(), &copy).c
                }
                (How::Lend(mutable), _) if self.by_pointer(want, mutable) => self.pointer(got),
                (How::Lend(_), Form::Pointer) => self.temp(want, how, &pointee(&got.c)),
                (How::Own, Form::Owned | Form::Value) | (How::Lend(_), Form::Owned | Form::Value) => got.c,
            };
        }
        match (&got.ty, want) {
            // A bridge finds what it leads to behind `env`, which a pointer has not.
            (Ty::Fn(_), Ty::Fn(to)) if to.pointer => unreachable!("the checker refuses `{}` as `{want}`", got.ty),
            (Ty::Fn(from), Ty::Fn(to)) => {
                let (from, c) = (from.clone(), self.c(&got.ty));
                let thunk = self.bridge(&Signature::of_type(&from), &format!("{c} f = *({c} *)env; "), Bridged::Value(got.ty.clone()), to);
                let (env, star) = (self.room("bridged", &c), if let Form::Pointer = got.form { "*" } else { "" });
                self.line(format!("{env} = {star}{};", got.c));
                self.function_value(want, &thunk, &format!("&{env}"), true)
            }
            (Ty::Named(n, inner), _) if n == "box" => {
                let inner = inner[0].clone();
                let got = match (how, got.form) {
                    (How::Own, Form::Owned) => {
                        self.take(&got.c);
                        let v = self.owned(inner, &format!("*{}", got.c));
                        self.line(format!("wave_free({0}, 1, sizeof *{0});", got.c));
                        v
                    }
                    (_, form) => {
                        let p = self.pointer(Got { form, ..got });
                        let c = self.temp(&reference(&inner), How::Own, &format!("*{p}"));
                        Got { c, ty: inner, form: Form::Pointer }
                    }
                };
                self.coerce(got, want, how)
            }
            (_, Ty::Named(n, _)) if n == "one_of" => {
                let from = got.ty.clone();
                let v = self.coerce(got, &from, How::Own);
                self.take(&v);
                let v = self.widened(&v, &from, want);
                let got = self.owned(want.clone(), &v);
                self.coerce(got, want, how)
            }
            (from, Ty::Named(n, _)) if n == "str" || n == "slice" || n == "cstr" => {
                let view = match from {
                    Ty::Named(_, args) if from.is("array") => |p: &str, args: &[Ty]| format!("{{{p}->at, {}}}", args[1]),
                    _ => |p: &str, _: &[Ty]| format!("{{{p}->data, {p}->len}}"),
                };
                let args = if let Ty::Named(_, args) = from { args.clone() } else { vec![] };
                let p = self.pointer(got);
                let view = view(&p, &args);
                self.temp(want, how, &view)
            }
            (from, _) => unreachable!("no step from `{from}` to `{want}`"),
        }
    }

    /// An error as one of several that a caller may see.
    pub(super) fn widened(&mut self, v: &str, from: &Ty, to: &Ty) -> String {
        let Ty::Named(n, all) = to else { return v.into() };
        if from == to || n != "one_of" || self.state.dead {
            return v.into();
        }
        let c = self.c(to);
        let place = |t: &Ty| all.iter().position(|a| a == t).expect("the checker listed every error");
        match from {
            Ty::Named(n, some) if n == "one_of" => {
                let w = self.temp(to, How::Own, "{0}");
                let steps: Vec<String> = some.iter().enumerate().map(|(i, t)| format!("if ({v}.tag == {i}) {w} = ({c}){{.tag = {k}, .as.e{k} = {v}.as.e{i}}};", k = place(t))).collect();
                self.line(steps.join("\n"));
                w
            }
            _ => format!("(({c}){{.tag = {k}, .as.e{k} = {v}}})", k = place(from)),
        }
    }

    /// A function of type `to` that passes its arguments on to `call`, as such a value starts.
    pub(super) fn bridge(&mut self, from: &Signature, first: &str, call: Bridged, to: &FnTy) -> String {
        let s = Signature::of_type(to);
        let of = match &call {
            Bridged::Name(name, own) => format!("{name}({}{}", self.passed("depth"), own.as_ref().map_or(String::new(), |v| format!(", {v}"))),
            Bridged::Value(Ty::Fn(f)) if f.pointer => format!("f(0, {}", self.passed("depth")),
            Bridged::Value(_) => format!("f.call(f.env, {}", self.passed("depth")),
        };
        let key = format!("bridge {first}{of} {to:?}");
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let name = known("bridge", &key);
        let value = if s.waits { format!("&code${name}") } else { name.clone() };
        self.instances.insert(key, value.clone());
        if to.pointer {
            let c = self.c(&Ty::Fn(Arc::new(to.clone())));
            self.pointed.push((c, name.clone()));
        }
        let types: Vec<String> = s.params.clone().iter().flat_map(|(mode, ty)| self.param_types(*mode, ty)).collect();
        let list: String = types.iter().enumerate().map(|(i, t)| format!(", {t} p{i}")).collect();
        let args: String = (0..types.len()).map(|i| format!(", p{i}")).collect();
        let (given, wanted) = (self.out_type(from), self.out_type(&s));
        let (given, wanted) = (self.c(&given), self.c(&wanted));
        if s.waits {
            self.waiting_bridge(&name, from, first, call, &of, &s, &wanted);
            return value;
        }
        let ((), code) = self.nested(|cx| {
            let before = std::mem::take(&mut cx.state);
            cx.line(format!("{given} r = {of}{args});"));
            if given == wanted {
                cx.line("return r;".into());
            } else if from.err == Ty::Never {
                cx.line(format!("return ({wanted}){{.ok = r}};"));
            } else {
                cx.line(format!("if (!r.failed) return ({wanted}){{.ok = r.ok}};"));
                let error = cx.widened("r.err", &from.err, &s.err);
                cx.line(format!("return ({wanted}){{.err = {error}, .failed = true}};"));
            }
            cx.state = before;
        });
        self.function(&name, &format!("static {wanted} {name}(void *env, {}{list})", self.context()), &format!("(void)env;\n{first}{code}"));
        value
    }

    /// The same as a state machine, whether or not what it calls is one.
    #[allow(clippy::too_many_arguments)]
    fn waiting_bridge(&mut self, name: &str, from: &Signature, first: &str, call: Bridged, of: &str, s: &Signature, wanted: &str) {
        self.bodies.push(Body::new(s.clone(), "depth", self.scopes.len()));
        let before = std::mem::take(&mut self.state);
        let ((), code) = self.nested(|cx| {
            cx.line(first.into());
            let own = if let Bridged::Name(_, own) = &call { own.clone() } else { None };
            let places = (0..s.params.len()).map(|i| format!("frame->p{i}"));
            let r = if from.waits {
                let args: Vec<String> = own.into_iter().chain(places).collect();
                let to = match call {
                    Bridged::Name(name, _) => Reached::Here(name),
                    Bridged::Value(ty) => cx.through("f", &ty, "t->box->told".into()),
                };
                cx.awaited(to, from, &args, Given::Plain(String::new()))
            } else {
                let args: String = places.zip(&s.params).map(|(p, (mode, ty))| if *mode == Mode::Mut && ty.is("slice") { format!(", {p}.data, {p}.len") } else { format!(", {p}") }).collect();
                cx.outcome(from, &format!("{of}{args})"))
            };
            // Cut off, it has no result.
            let ((), result) = cx.nested(|cx| {
                if from.err != Ty::Never {
                    let error = cx.widened(&format!("{r}.err"), &from.err, &s.err);
                    cx.line(format!("if ({r}.failed) frame->ret = ({wanted}){{.err = {error}, .failed = true}};\nelse frame->ret = ({wanted}){{.ok = {r}.ok}};"));
                } else {
                    cx.line(if s.err == Ty::Never { format!("frame->ret = {r};") } else { format!("frame->ret = ({wanted}){{.ok = {r}}};") });
                }
            });
            cx.line(format!("if (!t->gone) {{\n{result}}}"));
        });
        self.state = before;
        let frame = self.bodies.pop().unwrap().frame.unwrap();
        let head = self.call_head(&s.params, wanted, true);
        let top = "int64_t depth = frame->depth;\nvoid *env = frame->env;\n(void)env;\n".into();
        self.step(Step { name, inline: "", before: String::new(), head, fixed: &[], top, code, ends: ENDS }, frame);
    }

    // ---- places

    /// Evaluates the value operands inside a place, in order.
    pub(super) fn keys(&mut self, e: &'a Ex, mutable: bool, out: &mut Vec<Key>) {
        match &e.kind {
            ExKind::Local(_) => {}
            ExKind::Field(b, _) => self.keys(b, mutable, out),
            ExKind::Index(b, k) => {
                self.keys(b, mutable, out);
                let key = match &k.kind {
                    ExKind::Range(a, b) => {
                        let (from, ty) = self.operand(a);
                        match &b.kind {
                            ExKind::End => Key::From(from),
                            // Said as it is, Clang knows the length of `v[at..at + 8]`.
                            ExKind::Binary(BinOp::Add, start, n) if same(start, a) => {
                                let n = self.operand(n).0;
                                let to = self.arithmetic(BinOp::Add, &from, &n, &ty, b.at);
                                Key::Span(from, to, n)
                            }
                            _ => {
                                let to = self.operand(b).0;
                                let n = format!("((big){to} - {from})");
                                Key::Span(from, to, n)
                            }
                        }
                    }
                    _ => Key::One(self.operand(k).0),
                };
                out.push(key);
            }
            _ => {
                let ty = self.real(&e.ty);
                let v = self.value(e, &ty, How::Lend(mutable));
                out.push(Key::Base(if self.by_pointer(&ty, mutable) { format!("(*{v})") } else { v }));
            }
        }
    }

    /// Checks the way to a place, and returns it as a C lvalue with its type.
    pub(super) fn resolve(&mut self, e: &'a Ex, keys: &mut std::vec::IntoIter<Key>) -> (String, Ty) {
        let real = self.real(&e.ty);
        match &e.kind {
            ExKind::Local(i) => (self.local(*i), self.local_type(*i)),
            ExKind::Field(b, k) => {
                let (base, ty) = self.opened(b, keys);
                let name = self.w.fields(&ty).unwrap().swap_remove(*k).0;
                (format!("{base}.f_{name}"), real)
            }
            ExKind::Index(b, k) => {
                let (base, ty) = self.opened(b, keys);
                let key = keys.next().unwrap();
                if let (Key::One(k), Some(len)) = (&key, self.length(b, &ty)) && k.parse().is_ok_and(|k: i128| (0..len).contains(&k)) {
                    return (format!("{base}.{}[{k}]", if ty.is("array") { "at" } else { "data" }), real);
                }
                let check = if self.clause { "index_wide" } else if natural(k, &self.naturals) { "index_natural" } else { "index_in" };
                (self.element(&base, &ty, key, check, &real, e.at), real)
            }
            _ => match keys.next() {
                Some(Key::Base(place)) => (place, real),
                _ => unreachable!("a place starts with a value"),
            },
        }
    }

    /// How many elements `e` has, if that is written in the program.
    fn length(&self, e: &Ex, ty: &Ty) -> Option<i128> {
        match (ty, &e.kind) {
            (Ty::Named(n, args), _) if n == "array" => if let Ty::Int(n) = args[1] { Some(n) } else { None },
            (_, ExKind::Local(i)) => self.lengths.get(i).copied(),
            _ => None,
        }
    }

    pub(super) fn opened(&mut self, e: &'a Ex, keys: &mut std::vec::IntoIter<Key>) -> (String, Ty) {
        let (mut place, mut ty) = self.resolve(e, keys);
        while let Ty::Named(n, args) = &ty {
            if n != "box" {
                break;
            }
            (place, ty) = (format!("(*{place})"), args[0].clone());
        }
        (place, ty)
    }

    fn element(&mut self, base: &str, ty: &Ty, key: Key, check: &str, result: &Ty, span: Span) -> String {
        let at = self.at(span);
        let Ty::Named(kind, args) = ty else { unreachable!("something with elements") };
        let (data, len) = if kind == "array" { (format!("{base}.at"), args[1].to_string()) } else { (format!("{base}.data"), format!("{base}.len")) };
        let key = match key {
            Key::From(a) => Key::Span(a.clone(), len.clone(), format!("((big){len} - {a})")),
            key => key,
        };
        match (kind.as_str(), key) {
            ("pool", Key::One(h)) => {
                let live = self.is_live(base, ty, &h);
                self.line(format!("if (UNLIKELY(!{live})) trap_stale({at});"));
                format!("{data}[{h}.index].value")
            }
            ("store", Key::One(k)) => {
                self.line(format!("id_in({k}, {len}, {at});"));
                format!("{data}[{k}]")
            }
            ("ringbuf", Key::One(k)) => {
                self.line(format!("{check}({k}, {len}, {at});"));
                format!("{data}[RING({base}, {k})]")
            }
            (_, Key::One(k)) => {
                self.line(format!("{check}({k}, {len}, {at});"));
                format!("{data}[{}{k}]", if self.clause { "(int64_t)" } else { "" })
            }
            ("string" | "str", Key::Span(a, b, n)) => {
                let whole = if kind == "str" { base.to_string() } else { format!("str_of({base})") };
                self.temp(result, How::Lend(false), &format!("text_in({whole}, {a}, {b}, {n}, {at})"))
            }
            (_, Key::Span(a, b, n)) => {
                self.line(format!("range_in({a}, {b}, {n}, {len}, {at});"));
                // In a clause they may be wider.
                let c = if self.clause { "(int64_t)" } else { "" };
                self.temp(result, How::Lend(false), &format!("{{{data} + {c}{a}, {c}{n}}}"))
            }
            (_, Key::Base(_) | Key::From(_)) => unreachable!("an index"),
        }
    }

    fn is_live(&mut self, base: &str, ty: &Ty, handle: &str) -> String {
        format!("{}_is_live(&{base}, {handle})", self.c(ty))
    }

    /// A place as something lent.
    fn lent(&self, place: String, ty: Ty) -> Got {
        if self.is_view(&ty) { Got { c: place, ty, form: Form::Value } } else { Got { c: format!("(&{place})"), ty, form: Form::Pointer } }
    }

    /// A pointer to a place whose way there has no index.
    pub(super) fn lent_whole(&mut self, e: &'a Ex, ty: &Ty) -> String {
        let (place, from) = self.resolve(e, &mut vec![].into_iter());
        let got = self.lent(place, from);
        self.coerce(got, ty, How::Lend(true))
    }

    // ---- everything else

    fn raw(&mut self, e: &'a Ex, how: How) -> Got {
        let ty = self.real(&e.ty);
        let small = |c: String, ty: Ty| Got { c, ty, form: Form::Value };
        match &e.kind {
            ExKind::Bad => unreachable!("only checked programs are compiled"),
            ExKind::File(_) => unreachable!("it is the value of a constant, which is data"),
            ExKind::Spawn { nursery, task, times, .. } => {
                let ((), code) = self.nested(|cx| cx.spawn(*nursery, task, e.at));
                if *times == 1 || self.across { self.line(code) } else { self.braces(&format!("for (int times = 0; times < {times}; times++) "), code) }
                small("0".into(), ty)
            }
            ExKind::Int(n) => small(literal(*n), ty),
            ExKind::Float(x) => small(fraction(*x, ty.is("f32")), ty),
            ExKind::Bool(b) => small(b.to_string(), ty),
            ExKind::Str(s) => Got { c: format!("((string){{{}}})", text(s)), ty, form: Form::Owned },
            ExKind::Join(parts) => {
                let out = self.owned(ty, "string_empty");
                // A guess: what is written out, and a few bytes for each value. It is made where the first piece that cannot
                // be empty is added, since that one allocates in any case.
                let about: usize = parts.iter().map(|p| if let ExKind::Str(s) = &p.kind { s.len() } else { 8 }).sum();
                let mut room = Some(format!("string_room(&{}, {about});", out.c));
                for p in parts {
                    let v = self.piece(p);
                    let writes = if let ExKind::Str(s) = &p.kind { !s.is_empty() } else { int_range(&self.real(&p.ty)).is_some() };
                    let room = room.take_if(|_| writes);
                    self.line(room.unwrap_or_default());
                    self.write_piece(&out.c, p, v);
                }
                out
            }
            ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..) => {
                let mut keys = vec![];
                self.keys(e, how == How::Lend(true), &mut keys);
                let (place, ty) = self.resolve(e, &mut keys.into_iter());
                // While `let b = v[at..at + 8]` is there, nothing changes `v`. So `b[0]` can stand where it is used.
                match &e.kind {
                    ExKind::Index(b, k) if matches!((&b.kind, &k.kind), (ExKind::Local(i), ExKind::Int(_)) if self.lengths.contains_key(i)) && int_range(&ty).is_some() && how == How::Lend(false) => small(place, ty),
                    _ => self.lent(place, ty),
                }
            }
            ExKind::Const(name) => self.constant(name, e.at),
            ExKind::Range(..) | ExKind::End => small(self.refuse(e.at, "a range that is kept".into()), Ty::Never),
            ExKind::Lock(_) => unreachable!("only `with` has it"),
            ExKind::Call { .. } | ExKind::Nursery { .. } => {
                let got = self.call(e).got;
                if let Form::Owned = got.form {
                    self.own(&got.c, &got.ty);
                }
                got
            }
            ExKind::Try(call) => {
                let Done { got, failed, ends } = self.call(call);
                if let (Some((failed, error, from)), false) = (failed, self.state.dead) {
                    let before = self.state.clone();
                    let ((), code) = self.nested(|cx| cx.fail_with(&error, &from));
                    self.state = before;
                    self.line(format!("if (UNLIKELY({failed})) {{\n{code}}}"));
                }
                self.state.dead |= !ends;
                if let Form::Owned = got.form {
                    self.own(&got.c, &got.ty);
                }
                got
            }
            ExKind::CatchResult(call) => {
                let Ty::Named(_, parts) = &ty else { unreachable!("a result") };
                let Done { got, failed, ends } = self.call(call);
                let result = self.temp(&ty, How::Own, "{0}");
                let ok = result.clone();
                let good = |cx: &mut Self| cx.scoped(Kind::Statement, |cx| {
                    cx.state.dead |= !ends;
                    let v = cx.received(got, &parts[0], How::Own);
                    cx.fill(&format!("{ok}.as.v0._0"), &v);
                });
                match failed {
                    None => good(self),
                    Some((failed, error, from)) => {
                        let bad = |cx: &mut Self| cx.scoped(Kind::Statement, |cx| {
                            let error = cx.widened(&error, &from, &parts[1]);
                            cx.line(format!("{ok}.tag = 1, {ok}.as.v1._0 = {error};"));
                        });
                        self.either(&failed, bad, good);
                    }
                }
                self.own(&result, &ty);
                Got { c: result, ty, form: Form::Owned }
            }
            ExKind::Struct(parts) => {
                let fields = self.w.fields(&ty).unwrap();
                let parts = self.parts(parts, fields.iter().map(|f| self.real(&f.1)).collect());
                let parts: Vec<String> = fields.iter().zip(parts).map(|(f, v)| format!(".f_{} = {v}", f.0)).collect();
                self.owned(ty, &format!("{{{}}}", if parts.is_empty() { "0".into() } else { parts.join(", ") }))
            }
            ExKind::Variant(i, parts) => {
                let types = self.w.variants(&ty).swap_remove(*i).3.iter().map(|t| self.real(t)).collect();
                let parts = self.parts(parts, types);
                let made = self.variant_of(&ty, *i, &parts);
                self.owned(ty, &made)
            }
            ExKind::Array(parts) => {
                let Ty::Named(_, args) = &ty else { unreachable!("an array") };
                let parts = self.parts(parts, vec![args[0].clone(); parts.len()]);
                if ty.is("vec") {
                    let n = parts.len();
                    let data = if n == 0 { "(void *)wave_nowhere".into() } else { format!("wave_alloc({n}, sizeof({}))", self.c(&args[0])) };
                    let list = self.owned(ty.clone(), &format!("{{{data}, {n}, {n}}}"));
                    parts.iter().enumerate().for_each(|(i, p)| self.line(format!("{}.data[{i}] = {p};", list.c)));
                    return list;
                }
                self.owned(ty, &if parts.is_empty() { "{0}".into() } else { format!("{{{{{}}}}}", parts.join(", ")) })
            }
            ExKind::SomeRef(p) => {
                let How::Lend(mutable) = how else { unreachable!("a reference is only lent") };
                let inner = peel_maybe(&ty).unwrap().clone();
                let v = self.value(p, &inner, how);
                let got = self.seen(v, ty, How::Lend(mutable));
                match got.form {
                    Form::Pointer => got,
                    Form::Owned | Form::Value => {
                        let there = self.variant_of(&Ty::of("option", inner), 1, std::slice::from_ref(&got.c));
                        Got { c: self.temp(&got.ty, how, &there), ..got }
                    }
                }
            }
            ExKind::NoRef => {
                let got = self.seen("0".into(), ty, how);
                if let Form::Pointer = got.form { got } else { Got { c: self.temp(&got.ty, how, "{0}"), ..got } }
            }
            ExKind::MutRef(p) => {
                let v = self.value(p, &ty, How::Lend(true));
                self.seen(v, ty, How::Lend(true))
            }
            ExKind::Neg(a) => {
                let (v, ty) = self.operand(a);
                let c = if is_float(&ty) { format!("-{v}") } else { format!("neg_{}({v}, {})", self.width(&ty), self.at(e.at)) };
                small(self.temp(&ty, How::Lend(false), &c), ty)
            }
            ExKind::Not(a) => small(format!("(!{})", self.condition(a)), ty),
            ExKind::BitNot(a) => {
                let (v, ty) = self.operand(a);
                small(if ty.is("bool") { format!("(!{v})") } else { format!("(({})~{v})", self.c(&ty)) }, ty)
            }
            ExKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                let a = self.condition(a);
                let result = self.name("b");
                let declared = self.declare("bool", &result);
                self.line(format!("{declared} = {a};"));
                let cond = if *op == BinOp::And { result.clone() } else { format!("!{result}") };
                self.either(&cond, |cx| cx.arm(b, &ty, How::Own, &result), |_| {});
                small(result, ty)
            }
            ExKind::Binary(op, a, b) if compares(*op) => small(self.sides(*op, a, b).0, ty),
            ExKind::Binary(op, a, b) => {
                let (a, ty) = self.operand(a);
                let b = self.operand(b).0;
                small(self.arithmetic(*op, &a, &b, &ty, e.at), ty)
            }
            ExKind::Convert(a) => {
                let (v, from) = self.operand(a);
                let (c, whole) = (self.c(&ty), int_range(&ty));
                // A larger type has every number of a smaller one. That is short enough to stand where it is used.
                if let (Some((lo, hi)), Some((least, most))) = (int_range(&from), whole) && !self.clause && lo >= least && hi <= most {
                    return small(format!("(({c}){v})"), ty);
                }
                let v = match (int_range(&from), whole) {
                    (Some(_), Some(_)) => format!("fit_{}({v}, {})", number(&ty), self.at(e.at)),
                    // Through the larger type first, as the interpreter does.
                    (Some(_), None) => format!("({c})(double){v}"),
                    (None, Some(_)) => format!("from_float_{}({v}, {})", number(&ty), self.at(e.at)),
                    (None, None) => format!("({c}){v}"),
                };
                small(self.temp(&ty, How::Lend(false), &v), ty)
            }
            ExKind::Quant { all, bind, range, body } => {
                let ExKind::Range(a, b) = &range.kind else { return small(self.refuse(range.at, "a range that is kept".into()), Ty::Never) };
                let of = self.real(&a.ty);
                let (a, b) = (self.value(a, &of, How::Own), self.value(b, &of, How::Own));
                let (i, holds) = (self.name("i"), self.name("holds"));
                self.line(format!("bool {holds} = {all};"));
                let before = self.state.clone();
                let ((), code) = self.nested(|cx| cx.scoped(Kind::Block, |cx| {
                    cx.bind(*bind, &i, cx.scopes.len() - 1);
                    let v = cx.block(body, &ty, How::Own);
                    cx.line(format!("{holds} = {v};"));
                }));
                self.state = before;
                // The first one that decides ends it.
                self.braces(&format!("for (big {i} = {a}, end = {b}; {holds} == {all} && {i} < end; {i}++) "), code);
                small(holds, ty)
            }
            ExKind::Truncate(a) => {
                let v = self.operand(a).0;
                small(format!("(({}){v})", self.c(&ty)), ty)
            }
            ExKind::Box(a) => {
                let Ty::Named(_, inner) = &ty else { unreachable!("a box") };
                let v = self.stored(a, &inner[0], How::Own);
                let (b, c) = (self.name("box"), self.c(&ty));
                self.take(&v);
                let declared = self.declare(&c, &b);
                self.line(format!("{declared} = wave_alloc(1, sizeof *{b});\n*{b} = {v};"));
                self.own(&b, &ty);
                Got { c: b, ty, form: Form::Owned }
            }
            ExKind::Dyn(a) => {
                let inner = self.real(&a.ty);
                let v = self.stored(a, &inner, How::Own);
                if inner == ty {
                    return Got { c: v, ty, form: Form::Owned };
                }
                self.take(&v);
                let (b, c, table) = (self.name("box"), self.c(&inner), self.table(&ty, &inner, e.at));
                self.line(format!("{c} *{b} = wave_alloc(1, sizeof *{b});\n*{b} = {v};"));
                self.owned(ty, &format!("{{{b}, &{table}}}"))
            }
            ExKind::Copy(a) => {
                let ty = self.real(&a.ty);
                let v = self.value(a, &ty, How::Lend(false));
                self.copied(&v, &ty)
            }
            ExKind::Move(a) => {
                let ExKind::Local(i) = a.kind else { unreachable!("only a local is moved") };
                let (v, ty) = (self.local(i), self.local_type(i));
                let got = self.owned(ty, &v);
                self.state.live[i] = false;
                got
            }
            ExKind::Old(a) => {
                let (name, ty, c) = self.olds[&(&**a as *const Ex)].clone();
                let place = self.reach(self.bodies.len() - 1, 0, &name, &c);
                match int_range(&ty) {
                    None => self.lent(place, ty),
                    // Kept as wide as the clause counts, which a closure in it does not.
                    Some(_) => small(if self.clause { place } else { format!("fit_{}({place}, {})", number(&ty), self.at(e.at)) }, ty),
                }
            }
            ExKind::Return(v) => {
                let Signature { ret, how, .. } = self.bodies.last().unwrap().sig.clone();
                let v = v.as_ref().map_or("0".into(), |v| self.stored(v, &ret, how));
                self.give(&v);
                self.go_home(Exit::Normal, "goto leave;");
                small("0".into(), Ty::Never)
            }
            ExKind::Fail(v) => {
                let from = self.real(&v.ty);
                let v = self.stored(v, &from, How::Own);
                self.fail_with(&v, &from);
                small("0".into(), Ty::Never)
            }
            ExKind::Break | ExKind::Continue => {
                let (depth, jumps) = *self.bodies.iter().rev().find_map(|b| b.loops.last()).expect("the checker keeps these in loops");
                self.exit(Exit::Normal, depth, jumps[usize::from(matches!(e.kind, ExKind::Continue))]);
                small("0".into(), Ty::Never)
            }
            ExKind::Block(_) | ExKind::If(..) | ExKind::With { .. } | ExKind::Match { .. } | ExKind::CatchBlock(..) | ExKind::Closure { .. } | ExKind::FnName(_) => {
                let v = self.value(e, &ty, how);
                self.seen(v, ty, how)
            }
        }
    }

    /// The parts of a new value, each taken over by it.
    fn parts(&mut self, parts: &'a [Ex], types: Vec<Ty>) -> Vec<String> {
        let out: Vec<String> = parts.iter().zip(types).map(|(p, ty)| self.stored(p, &ty, How::Own)).collect();
        out.iter().for_each(|v| self.take(v));
        out
    }

    /// An owned copy of something lent. A view is copied into what it views.
    pub(super) fn copied(&mut self, v: &str, ty: &Ty) -> Got {
        match ty {
            Ty::Named(n, _) if n == "str" => self.owned(Ty::named("string"), &format!("string_copy({v})")),
            Ty::Named(n, args) if n == "slice" => {
                let list = Ty::of("vec", args[0].clone());
                let (c, copy) = (self.c(&list), self.glue(Glue::Copy, &list));
                self.owned(list, &format!("{copy}(&({c}){{{v}.data, {v}.len, 0}})"))
            }
            _ if self.by_pointer(ty, false) => {
                let copy = self.copy_of(ty, v);
                self.owned(ty.clone(), &copy)
            }
            _ => Got { c: v.into(), ty: ty.clone(), form: Form::Value },
        }
    }

    /// The name of a number type in the runtime. Inside a clause whole numbers are all `big`.
    pub(super) fn width<'t>(&self, ty: &'t Ty) -> &'t str {
        if self.clause && int_range(ty).is_some() { "big" } else { number(ty) }
    }

    pub(super) fn arithmetic(&mut self, op: BinOp, a: &str, b: &str, ty: &Ty, span: Span) -> String {
        let (n, wide, at) = (number(ty), self.width(ty), || self.at(span));
        let plain = |sign: &str| format!("{a} {sign} {b}");
        let call = |name: &str| if is_float(ty) {
            format!("{a} {} {b}", match name { "add" => "+", "sub" => "-", "mul" => "*", _ => "/" })
        } else {
            format!("{name}_{wide}({a}, {b}, {})", at())
        };
        let v = match op {
            BinOp::Add => call("add"),
            BinOp::Sub => call("sub"),
            BinOp::Mul => call("mul"),
            BinOp::Div => call("div"),
            BinOp::Rem if self.clause => format!("rem_big({a}, {b}, {}, {})", literal(int_range(ty).unwrap().0), at()),
            BinOp::Rem => call("rem"),
            BinOp::Shr if self.clause => format!("shr_big({a}, {b}, {}, {})", width(int_range(ty).unwrap()), at()),
            // By how much is written there, so nothing is to be looked at, and it is short enough to stand where it is used.
            BinOp::Shl | BinOp::Shr if b.parse().is_ok_and(|by: u32| by < width(int_range(ty).unwrap())) => {
                let c = self.c(ty);
                // A number that is written there would be an `int`.
                let a = if a.starts_with(|c: char| c.is_ascii_digit()) || a.starts_with("(-") { format!("({c}){a}") } else { a.into() };
                return match op {
                    _ if ty.is("u64") => format!("({a} {} {b})", if op == BinOp::Shl { "<<" } else { ">>" }),
                    BinOp::Shl => format!("(({c})((uint64_t){a} << {b}))"),
                    _ => format!("(({c})({a} >> {b}))"),
                };
            }
            BinOp::Shl | BinOp::Shr => format!("{}_{n}({a}, {b}, {})", if op == BinOp::Shl { "shl" } else { "shr" }, at()),
            BinOp::AddWrap => format!("add_wrap_{n}({a}, {b})"),
            BinOp::SubWrap => format!("sub_wrap_{n}({a}, {b})"),
            BinOp::MulWrap => format!("mul_wrap_{n}({a}, {b})"),
            BinOp::BitAnd => plain("&"),
            BinOp::BitOr => plain("|"),
            BinOp::BitXor => plain("^"),
            BinOp::And | BinOp::Or | BinOp::Range | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => unreachable!("not arithmetic"),
        };
        self.temp(ty, How::Lend(false), &v)
    }

    /// A comparison: whether it holds, both sides, and the type they were compared as.
    pub(super) fn sides(&mut self, op: BinOp, a: &'a Ex, b: &'a Ex) -> (String, String, String, Ty) {
        let (x, y) = (peel(&self.real(&a.ty)).clone(), peel(&self.real(&b.ty)).clone());
        // Text and lists compare as views when either side is one.
        let ty = if x == Ty::Never || y.is("str") || y.is("slice") { y } else { x };
        let (a, b) = (self.value(a, &ty, How::Lend(false)), self.value(b, &ty, How::Lend(false)));
        let sign = match op {
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            _ => ">=",
        };
        let holds = if self.state.dead {
            "false".into()
        } else if self.is_scalar(&ty) {
            format!("({a} {sign} {b})")
        } else {
            let (p, q) = (self.address(&a, &ty), self.address(&b, &ty));
            match op {
                BinOp::Eq => format!("{}({p}, {q})", self.glue(Glue::Eq, &ty)),
                BinOp::Ne => format!("(!{}({p}, {q}))", self.glue(Glue::Eq, &ty)),
                _ => format!("({}({p}, {q}) {sign} 0)", self.glue(Glue::Order, &ty)),
            }
        };
        // Computed once, since the sides may be shown afterwards.
        let holds = self.temp(&Ty::named("bool"), How::Own, &holds);
        (holds, a, b, ty)
    }

    /// A pointer to something lent as `v`.
    pub(super) fn address(&mut self, v: &str, ty: &Ty) -> String {
        if self.by_pointer(ty, false) { v.into() } else { format!("(&{})", self.temp(ty, How::Own, v)) }
    }

    /// Adds what a lent `v` looks like to the text `out`.
    pub(super) fn show(&mut self, out: &str, v: &str, ty: &Ty, shown: Shown) {
        if self.clause && int_range(ty).is_some() {
            return self.line(format!("show_big(&{out}, {v});"));
        }
        if !self.state.dead {
            let depth = self.bodies.last().unwrap().depth;
            let ((show, passed), p) = (self.writer(ty, shown, depth), self.address(v, ty));
            self.line(format!("{show}(&{out}, {p}{passed});"));
        }
    }

    // ---- with and match

    /// `with` over `lock`: takes the mutexes, runs the block and gives them back, however the block is left.
    #[allow(clippy::too_many_arguments)]
    fn locked(&mut self, binds: &'a [usize], all: &'a [Ex], body: &'a Block, other: Option<&'a Block>, at: Span, want: &Ty, how: How) -> String {
        let held: Vec<(String, Ty)> = all.iter().map(|m| {
            let ty = self.real(&m.ty);
            let v = self.value(m, &ty, How::Lend(false));
            let (address, c, name) = (self.address(&v, &ty), self.c(&ty), self.name("held"));
            let declared = self.declare(&format!("{c} *"), &name);
            self.line(format!("{declared} = {address};"));
            let Ty::Named(_, mut of) = ty else { unreachable!("a mutex") };
            (name, of.remove(0))
        }).collect();
        let (cond, give) = match &held[..] {
            [(one, _)] => {
                self.line(format!("wave_mutex_lock(&{one}->f_lock);"));
                (None, format!("wave_mutex_unlock(&{one}->f_lock);"))
            }
            _ => {
                let words: Vec<String> = held.iter().map(|(m, _)| format!("&{m}->f_lock")).collect();
                let (list, got, n) = (self.name("locks"), self.name("got"), held.len());
                let declared = self.declare("wave_mutex *", &format!("{list}[{n}]"));
                self.line(format!("{declared} = {{{}}};", words.join(", ")));
                let declared = self.declare("bool", &got);
                self.line(format!("{declared} = wave_mutex_take({list}, {n});"));
                (Some(got), format!("wave_mutex_give({list}, {n});"))
            }
        };
        let result = self.result(want, how);
        let (yes, no) = (result.clone(), result.clone());
        let inside = |cx: &mut Self| cx.scoped(Kind::Block, |cx| {
            cx.scopes.last_mut().unwrap().held = Some(give);
            for (b, (m, of)) in binds.iter().zip(held) {
                let (ty, bound) = (cx.local_type(*b), cx.bound(*b));
                let got = cx.lent(format!("{m}->f_value"), of);
                let v = cx.coerce(got, &ty, bound);
                cx.bind(*b, &v, cx.scopes.len() - 1);
            }
            cx.inside(body, want, how, &yes);
        });
        match cond {
            Some(cond) => self.either(
                &cond,
                |cx| {
                    inside(cx);
                    cx.let_go(at, 0);
                },
                |cx| {
                    cx.inside(other.expect("two may be one, so there is an `else`"), want, how, &no);
                    cx.let_go(at, 1);
                },
            ),
            None => {
                let ((), code) = self.nested(inside);
                self.braces("", code);
            }
        }
        self.arrived(result, want, how)
    }

    #[allow(clippy::too_many_arguments)]
    fn with(&mut self, binds: &'a [usize], value: &'a Ex, body: &'a Block, other: Option<&'a Block>, at: Span, want: &Ty, how: How) -> String {
        let mutable = binds.iter().any(|b| self.bound(*b) == How::Lend(true));
        let ty = self.real(&value.ty);
        let (cond, opened): (Option<String>, Vec<Got>) = match (&value.kind, &ty) {
            (ExKind::Index(base, key), _) if other.is_some() => {
                let mut keys = vec![];
                self.keys(base, mutable, &mut keys);
                let h = self.operand(key).0;
                let (base, pool) = self.opened(base, &mut keys.into_iter());
                let live = self.is_live(&base, &pool, &h);
                (Some(live), vec![self.lent(format!("{base}.data[{h}.index].value"), ty)])
            }
            (_, Ty::Named(n, args)) if n == "maybe" => {
                let Got { c, form, .. } = self.raw(value, How::Lend(mutable));
                let inner = args[0].clone();
                match form {
                    Form::Pointer => (Some(c.clone()), vec![Got { c, ty: inner, form }]),
                    Form::Owned | Form::Value => (Some(self.tag(&Ty::of("option", inner.clone()), &c)), vec![Got { c: format!("{c}.as.v1._0"), ty: inner, form: Form::Value }]),
                }
            }
            (_, Ty::Named(n, args)) if n == "slice.two" => {
                let c = self.raw(value, How::Lend(mutable)).c;
                // The halves of a `split` are views, and never the same one.
                let views = self.is_view(&args[0]);
                if other.is_none() && !views {
                    self.line(format!("if (UNLIKELY(!{c}.a)) wave_trap({}, \"`pair` was given the same element twice\");", self.at(value.at)));
                }
                let one = |part: &str| Got { c: format!("{c}.{part}"), ty: args[0].clone(), form: if views { Form::Value } else { Form::Pointer } };
                (other.map(|_| format!("{c}.a")), vec![one("a"), one("b")])
            }
            _ => {
                let how = How::Lend(mutable);
                let v = self.value(value, &ty, how);
                (None, vec![self.seen(v, ty, how)])
            }
        };
        let result = self.result(want, how);
        let (yes, no) = (result.clone(), result.clone());
        let inside = |cx: &mut Self| cx.scoped(Kind::Block, |cx| {
            for (b, got) in binds.iter().zip(opened) {
                let (ty, how) = (cx.local_type(*b), cx.bound(*b));
                let v = cx.coerce(got, &ty, how);
                cx.bind(*b, &v, cx.scopes.len() - 1);
            }
            cx.inside(body, want, how, &yes);
        });
        match cond {
            Some(cond) => self.either(
                &cond,
                |cx| {
                    inside(cx);
                    cx.let_go(at, 0);
                },
                |cx| {
                    cx.inside(other.expect("absent without `else`"), want, how, &no);
                    cx.let_go(at, 1);
                },
            ),
            None => {
                let ((), code) = self.nested(inside);
                self.braces("", code);
            }
        }
        self.arrived(result, want, how)
    }

    /// Tries the arms in turn. The checker made sure that one matches, so only a tested build asks the last.
    #[allow(clippy::too_many_arguments)]
    fn arms(&mut self, arms: &'a [Arm], first: usize, mode: Mode, place: &str, ty: &Ty, at: Span, want: &Ty, how: How, result: &str) {
        let Some(arm) = arms.get(first) else { return };
        let tests: Option<Vec<String>> = arm.patterns.iter().map(|p| self.test(p, place, ty)).collect();
        let hit = |cx: &mut Self| {
            cx.scoped(Kind::Block, |cx| {
                cx.open(&arm.patterns, mode, place, ty);
                cx.arm(&arm.body, want, how, result);
            });
            cx.let_go(at, first);
        };
        match tests {
            Some(tests) if first + 1 < arms.len() => {
                let cond = tests.join(" || ");
                self.either(&cond, hit, |cx| cx.arms(arms, first + 1, mode, place, ty, at, want, how, result));
            }
            last => {
                if let Some(tests) = last {
                    self.line(format!("last_arm({});", tests.join(" || ")));
                }
                let ((), code) = self.nested(hit);
                self.braces("", code);
            }
        }
    }

    /// The places and types of a variant's parts, and the test that this is the variant.
    fn variant(&mut self, owner: &str, i: usize, place: &str, ty: &Ty) -> (String, Vec<(String, Ty)>) {
        let (test, place, ty) = match ty {
            Ty::Named(n, all) if n == "one_of" => {
                let k = all.iter().position(|t| t.is(owner)).unwrap();
                let inside = format!("{place}.as.e{k}");
                (format!("{place}.tag == {k} && {} == {i}", self.tag(&all[k], &inside)), inside, all[k].clone())
            }
            _ => (format!("{} == {i}", self.tag(ty, place)), place.to_string(), ty.clone()),
        };
        let types = self.w.variants(&ty).swap_remove(i).3;
        (test, types.iter().enumerate().map(|(k, t)| (format!("{place}.as.v{i}._{k}"), self.real(t))).collect())
    }

    /// Whether the value at `place` matches, or `None` when every value does.
    fn test(&mut self, p: &Pat, place: &str, ty: &Ty) -> Option<String> {
        if let Ty::Named(n, inner) = ty {
            if n == "box" {
                return self.test(p, &format!("(*{place})"), &inner[0]);
            }
        }
        match p {
            Pat::Any | Pat::Bind(_) | Pat::Copied(_) => None,
            Pat::Int(n) => Some(format!("{place} == {}", literal(*n))),
            Pat::Bool(b) => Some(format!("{place} == {b}")),
            Pat::Str(s) => Some(format!("str_eq({}, TEXT({}))", if ty.is("str") { place.to_string() } else { format!("str_of({place})") }, quoted(s))),
            Pat::Variant(owner, i, parts) => {
                let (test, places) = self.variant(owner, *i, place, ty);
                let inner = parts.iter().zip(places).filter_map(|(p, (place, ty))| self.test(p, &place, &ty));
                Some(format!("({})", [test].into_iter().chain(inner).collect::<Vec<_>>().join(" && ")))
            }
        }
    }

    /// Gives the names in a pattern that matched their values. Alternatives bind the same names.
    fn open(&mut self, patterns: &'a [Pat], mode: Mode, place: &str, ty: &Ty) {
        let scope = self.scopes.len() - 1;
        let split = |cx: &mut Self, p: &Pat| {
            let (mut found, mut boxes) = (vec![], vec![]);
            cx.split(p, mode, place, ty, &mut found, &mut boxes);
            // A box is freed after what it held was taken, and an inner one before the outer.
            (found, boxes.iter().rev().map(|b| format!("wave_free({b}, 1, sizeof *{b});\n")).collect::<String>())
        };
        if let [p] = patterns {
            let (found, frees) = split(self, p);
            found.iter().for_each(|(i, v)| self.bind(*i, v, scope));
            return self.line(frees);
        }
        let mut names: Vec<(usize, String)> = vec![];
        let mut chain = String::new();
        for (k, p) in patterns.iter().enumerate() {
            let ((), code) = self.nested(|cx| {
                let (found, frees) = split(cx, p);
                for (i, v) in found {
                    let var = format!("{}_{i}", cx.locals[i].name);
                    cx.line(format!("{var} = {v};"));
                    if k == 0 {
                        names.push((i, var));
                    }
                }
                cx.line(frees);
            });
            let test = self.test(p, place, ty).filter(|_| k + 1 < patterns.len()).map_or(String::new(), |t| format!("if ({t}) "));
            chain.push_str(&format!("{}{test}{{\n{code}}}", if k > 0 { " else " } else { "" }));
            if test.is_empty() {
                break;
            }
        }
        for (i, var) in names {
            let (ty, how) = (self.local_type(i), self.bound(i));
            let c = self.variable_type(&ty, how);
            let declared = self.declare(&c, &var);
            self.line(format!("{declared};"));
            self.born(i, var, scope);
        }
        self.line(chain);
    }

    fn split(&mut self, p: &Pat, mode: Mode, place: &str, ty: &Ty, found: &mut Vec<(usize, String)>, boxes: &mut Vec<String>) {
        if let (Ty::Named(n, inner), false) = (ty, matches!(p, Pat::Any)) {
            if n == "box" {
                if mode == Mode::Move {
                    boxes.push(place.into());
                }
                return self.split(p, mode, &format!("(*{place})"), &inner[0], found, boxes);
            }
        }
        match p {
            // A copy is never passed by pointer, so this gives it the value.
            Pat::Bind(i) | Pat::Copied(i) => {
                let pointer = matches!(self.bound(*i), How::Lend(mutable) if self.by_pointer(ty, mutable));
                found.push((*i, if pointer { format!("(&{place})") } else { place.into() }));
            }
            Pat::Variant(owner, i, parts) => {
                let places = self.variant(owner, *i, place, ty).1;
                parts.iter().zip(places).for_each(|(p, (place, ty))| self.split(p, mode, &place, &ty, found, boxes));
            }
            Pat::Any | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => {
                if mode == Mode::Move {
                    let drop = self.drop_of(ty, place);
                    self.line(drop);
                }
            }
        }
    }

    // ---- functions

    /// Writes the closure as a function of its own, and returns it with a pointer to what it uses from here. What is moved
    /// in waits there for the one call, which takes it over. So a `move fn` needs no room of its own and nothing drops it.
    fn closure(&mut self, captures: &'a [(Mode, usize)], params: &'a [usize], body: &'a Block, want: &Ty) -> String {
        let Ty::Fn(f) = want else { unreachable!("a closure is a function") };
        if self.state.dead {
            return "0".into();
        }
        let (name, sig) = (self.part_name("closure"), Signature::of_type(f));
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        let looks = self.in_isolates(&name);
        let around = std::mem::replace(&mut self.writer.looks, looks);
        let (list, code, Body { captures: used, frame, .. }) = self.within(&sig, captures, params, body, false, |_| {});
        self.writer.looks = around;
        if let Some(frame) = frame {
            return self.waiting_closure(&name, &sig, &ret, code, used, frame, want);
        }
        let (first, env) = self.surroundings(&name, used);
        self.function(&name, &format!("static {ret} {name}(void *env_, {}{list})", self.context()), &format!("{first}{ret} ret;\n{code}return ret;\n"));
        format!("(({}){{{name}, {env}}})", self.c(want))
    }

    /// The same for one that waits.
    #[allow(clippy::too_many_arguments)]
    fn waiting_closure(&mut self, name: &str, sig: &Signature, ret: &str, code: String, used: Vec<(String, String)>, frame: Frame, want: &Ty) -> String {
        let (first, env) = self.surroundings(name, used);
        let head = self.call_head(&sig.params, ret, true);
        let top = format!("int64_t depth = frame->depth;\nvoid *env_ = frame->env;\n{first}");
        self.step(Step { name, inline: "", before: String::new(), head, fixed: &["ret"], top, code, ends: ENDS }, frame);
        self.function_value(want, &format!("&code${name}"), &env, true)
    }

    /// The code of the function `name` as a value of the type `want`, unless it is written in C.
    fn named(&mut self, name: &str, want: &Ty) -> Option<String> {
        let (Some(f), Ty::Fn(to)) = (self.fns.get(&apart(name)), want) else { return None };
        // Who will call it is not known.
        self.calling = f.at;
        let (name, from) = self.instance(f, &[], &[], self.clause, false);
        Some(self.bridge(&from, "", Bridged::Name(name, None), to))
    }

    /// A value of the function type `want`. For one that waits, whoever makes it lends the room for the frame of one call.
    fn function_value(&mut self, want: &Ty, code: &str, env: &str, lends: bool) -> String {
        let c = self.c(want);
        if matches!(want, Ty::Fn(f) if f.pointer) {
            return code.into();
        }
        let room = match code.strip_prefix("&code$") {
            None => String::new(),
            Some(_) if !lends => ", 0".into(),
            Some(name) => {
                let room = self.room("lent", &format!("{name}_room"));
                self.part_of_home(name);
                self.line(format!("wave_box_lend(&{room}.box, t);"));
                format!(", &{room}.box")
            }
        };
        format!("(({c}){{{code}, {env}{room}}})")
    }

    /// Writes the body of a closure, which `copies` what it reads if it may: its parameters, its code with what `last` adds after its end, and what it uses.
    pub(super) fn within(&mut self, sig: &Signature, captures: &'a [(Mode, usize)], params: &'a [usize], body: &'a Block, copies: bool, last: impl FnOnce(&mut Self)) -> (String, String, Body) {
        // It runs later, in its own time: outside any clause, though contracts rest in it, and leaving what is known here.
        let (before, clause, bare) = (self.state.clone(), std::mem::take(&mut self.clause), self.bare);
        self.bare |= clause;
        let mut list = String::new();
        let moved: Vec<(usize, String)> = captures.iter().filter(|c| c.0 == Mode::Move).map(|c| (c.1, self.local(c.1))).collect();
        let (given, inner) = params.split_at(sig.params.len());
        let mut code = self.body(sig.clone(), "depth", |cx| {
            cx.bodies.last_mut().unwrap().copies = copies;
            list = cx.receive(&sig.params, given);
            for ((_, from), to) in moved.iter().zip(inner) {
                let (ty, field) = (cx.local_type(*to), format!("{}_{to}", cx.locals[*to].name));
                let declared = format!("{} {field};", cx.c(&ty));
                cx.bodies.last_mut().unwrap().captures.push((declared, from.clone()));
                cx.bind(*to, &format!("env->{field}"), cx.scopes.len() - 1);
            }
            let v = cx.block(body, &sig.ret, sig.how);
            cx.give(&v);
        });
        self.state.dead = false;
        code.push_str(&self.nested(last).1);
        let done = self.bodies.pop().unwrap();
        (self.state, self.clause, self.bare) = (before, clause, bare);
        moved.iter().for_each(|m| self.state.live[m.0] = false);
        (list, code, done)
    }

    /// Fills in the `env` of the function `name`. Returns the first line of that function, and a pointer to the `env`.
    fn surroundings(&mut self, name: &str, captures: Vec<(String, String)>) -> (String, String) {
        let Some((c, first, value)) = self.env(name, captures) else { return ("(void)env_;\n".into(), "0".into()) };
        let here = self.room("here", &c);
        self.part_of_home(&c);
        self.line(format!("{here} = {value};"));
        (first, format!("&{here}"))
    }

    /// The type of the `env` of the function `name`, the first line of that function, and what the `env` holds.
    pub(super) fn env(&mut self, name: &str, captures: Vec<(String, String)>) -> Option<(String, String, String)> {
        if captures.is_empty() {
            return None;
        }
        let c = format!("struct {name}_env");
        let (defined, value) = Self::kept(&c, captures);
        // It may lie in the frame of whoever makes the closure.
        self.items.push(Item { part: Part::Frames, name: c.clone(), text: defined, after: Some(vec![]) });
        let first = format!("{c} *env = env_;\n");
        Some((c, first, value?))
    }

    /// The definition of the struct `c` that holds the captures, and its value. Both are nothing without any.
    pub(super) fn kept(c: &str, captures: Vec<(String, String)>) -> (String, Option<String>) {
        if captures.is_empty() {
            return (String::new(), None);
        }
        let (fields, values): (Vec<String>, Vec<String>) = captures.into_iter().unzip();
        (format!("{c} {{ {} }};\n", fields.join(" ")), Some(format!("({c}){{{}}}", values.join(", "))))
    }

    /// A new variable for what a function value points to. It may outlive the block and the statement that make it, so
    /// this lasts as long as the whole function.
    pub(super) fn room(&mut self, hint: &str, c: &str) -> String {
        let (home, name) = (self.home(), self.name(hint));
        let declared = self.declare(c, &name);
        self.bodies[home].ahead.push_str(&format!("{declared};\n"));
        self.reach(self.bodies.len() - 1, home, &name, c)
    }

    /// A room of the function being written holds the frame or the captures of `name`.
    pub(super) fn part_of_home(&mut self, name: &str) {
        let home = self.home();
        if let Some(frame) = &mut self.bodies[home].frame {
            frame.hold(name);
        }
    }

    // ---- nurseries

    /// Writes the block of a nursery where it stands. Every way out of it leads to the wait for the tasks, and goes on from
    /// there unless the nursery failed or was cut off.
    fn nursery(&mut self, e: &'a Ex) -> Done {
        let ExKind::Nursery { name, size, within, body, fails } = &e.kind else { unreachable!("only a nursery") };
        let (ty, err) = (self.real(&e.ty), union(fails.iter().map(|f| self.real(f)).collect()));
        let how = if self.is_view(&ty) { How::Lend(false) } else { How::Own };
        let limit = within.as_ref().map(|d| self.value(d, &self.real(&d.ty), How::Own));
        let nothing = |cx: &Self| Done { got: cx.seen("0".into(), Ty::Never, how), failed: None, ends: false };
        if self.state.dead {
            return nothing(self);
        }
        let result = self.result(&ty, how);
        self.writer.count += 1;
        let (id, at, before) = (self.writer.count, self.at(e.at), self.state.clone());
        let ways = Ways { left: format!("left${id}"), exits: vec![] };
        let gate = Gate { name: *name, id, owner: self.bodies.len() - 1, err: err.clone(), fixed: size.is_some(), rooms: vec![], ways, failed: None };
        self.scopes.push(Scope { kind: Kind::Nursery(gate), slots: vec![], defers: vec![], held: None, ahead: String::new() });
        let ((), code) = self.nested(|cx| cx.inside(body, &ty, how, &result));
        let Kind::Nursery(Gate { rooms, ways, failed, .. }) = self.scopes.pop().unwrap().kind else { unreachable!("it was just opened") };
        let mut end = std::mem::replace(&mut self.state, before);
        end.live.truncate(self.state.live.len());
        let room = if rooms.is_empty() { "0".into() } else { format!("sizeof(union {{ {} }})", rooms.iter().enumerate().map(|(i, c)| format!("{c} v{i};")).collect::<String>()) };
        let (declared, left) = (self.declare("nursery", &format!("nursery${id}")), self.declare("int", &format!("left${id}")));
        self.line(format!("{declared}; wave_nursery_open(t, &nursery${id}, {room}, {at}); {left} = 0;"));
        // A place is laid out for 16, the alignment of `task`, and no type of Wave asks for more.
        for c in &rooms {
            self.line(format!("_Static_assert(_Alignof({c}) <= 16, \"a task keeps what a place is not laid out for\");"));
        }
        if let Some(count) = *size {
            let places = self.places(&rooms, &room, count);
            let declared = self.declare(&places, &format!("places${id}"));
            self.line(format!("{declared}; wave_add_slots(&nursery${id}, (char *)&places${id}, {count});"));
        }
        if let Some(d) = limit {
            self.line(format!("wave_within(&nursery${id}, {d});"));
        }
        let can_fail = err != Ty::Never;
        if can_fail {
            let c = self.c(&err);
            let (mine, error) = (self.declare(&c, &format!("mine${id}")), self.declare(&c, &format!("error${id}")));
            self.line(format!("{mine}; {error};"));
        }
        self.braces("", code);
        self.line(format!("joined${id}: ;"));
        // Where neither the block nor a way out of it ends, nothing follows.
        let Some(after) = failed.or_else(|| (!end.dead).then(|| end.clone())) else {
            self.state.dead = true;
            return nothing(self);
        };
        if can_fail {
            let drop = self.drop_of(&err, &format!("mine${id}"));
            self.line(format!("if (left${id} == {FAILED}) {{ if (wave_fail(&nursery${id})) error${id} = mine${id}; else {{ {drop} }} }}"));
        }
        let wait = self.waiter("wave_wait", "wait", &[]);
        let join = self.pause("wave_wait", &wait, &format!("wave_join(t, &{wait}, &nursery${id}, {at})"));
        self.line(join);
        if within.is_some() {
            let late = Ty::named("timed_out");
            let v = format!("(({}){{0}})", self.c(&late));
            let ((), code) = self.nested(|cx| {
                let v = cx.widened(&v, &late, &err);
                cx.line(format!("error${id} = {v};"));
            });
            self.line(format!("if (nursery${id}.end == TIMED_OUT) {{\n{code}}}"));
        }
        let hold = self.hold_of(&err, &format!("error${id}"), "t->id");
        self.line(if hold.is_empty() { hold } else { format!("if (nursery${id}.end == FAILED) {hold}") });
        // What the block gave goes nowhere then.
        let mut lost = String::new();
        if how == How::Own && !end.dead && !result.is_empty() {
            let drop = self.drop_of(&ty, &result);
            lost.push_str(&if drop.is_empty() { drop } else { format!("if (!left${id}) {drop}\n") });
        }
        let (home, sig) = (self.bodies[self.home()].base, self.bodies.last().unwrap().sig.clone());
        for (k, _) in ways.exits.iter().enumerate().filter(|(_, w)| w.how == Exit::Normal && w.depth == home && sig.how == How::Own) {
            let ret = self.returned().0;
            let drop = self.drop_of(&sig.ret, &if sig.err == Ty::Never { ret } else { format!("({ret}).ok") });
            lost.push_str(&if drop.is_empty() { drop } else { format!("if (left${id} == {}) {drop}\n", k + 2) });
        }
        self.line(if lost.is_empty() { lost } else { format!("if (t->gone || nursery${id}.end != OPEN) {{\n{lost}}}") });
        // Cut off from outside, it cleans up here what was there when the block was left.
        let mut stands: Vec<(State, Vec<String>)> = vec![];
        for (k, s) in [(0, &end)].into_iter().filter(|e| !e.1.dead).chain(ways.exits.iter().enumerate().map(|(k, w)| (k + 2, &w.state))) {
            let live = &s.live[..self.state.live.len()];
            let this = format!("left${id} == {k}");
            match stands.iter_mut().find(|(known, _)| known.live == live) {
                Some((_, all)) => all.push(this),
                None => stands.push((State { dead: false, live: live.to_vec() }, vec![this])),
            }
        }
        let one = stands.len() == 1;
        for (state, left) in stands {
            self.state = state;
            self.cut(&if one { "t->gone".into() } else { format!("t->gone && ({})", left.join(" || ")) });
        }
        for (k, w) in ways.exits.into_iter().enumerate().filter(|(_, w)| w.how != Exit::Gone) {
            self.state = State { dead: false, ..w.state };
            let ((), code) = self.nested(|cx| cx.exit(w.how, w.depth, &w.jump));
            self.state.dead = false;
            self.line(format!("if (left${id} == {} && nursery${id}.end == OPEN) {{\n{code}}}", k + 2));
        }
        let ends = !end.dead;
        self.state = if can_fail { State { dead: false, live: after.live[..end.live.len()].to_vec() } } else { end };
        let result = if result.is_empty() { "0".into() } else { result };
        Done { got: self.seen(result, ty, how), failed: can_fail.then(|| (format!("nursery${id}.end != OPEN"), format!("error${id}"), err)), ends }
    }

    /// The type of the slots of a nursery of a fixed size, which lie in the frame of the function that opens it. It comes
    /// after the frames of the tasks, whose sizes it takes.
    fn places(&mut self, rooms: &[String], room: &str, count: usize) -> String {
        let name = self.part_name("places");
        let after = rooms.iter().map(|c| c.strip_suffix("_frame").unwrap_or(c).to_string()).collect();
        let text = format!("typedef struct {{ _Alignas(16) char slot[sizeof(task) + (({room} + 15) & ~(size_t)15)]; }} {name}[{count}];\n");
        self.items.push(Item { part: Part::Frames, name: name.clone(), text, after: Some(after) });
        self.part_of_home(&name);
        name
    }

    /// Starts a closure as a task. What it takes along lies with the task, and so does the way to the error of the nursery.
    fn spawn(&mut self, nursery: usize, task: &'a Ex, waits_at: Span) {
        let ExKind::Closure { captures, params, body, .. } = &task.kind else { unreachable!("`spawn` takes a closure") };
        let Ty::Fn(f) = self.real(&task.ty) else { unreachable!("a closure is a function") };
        if self.state.dead {
            return;
        }
        let known = |s: &Scope| if let Kind::Nursery(g) = &s.kind && g.name == nursery { Some((g.id, g.owner, g.err.clone(), g.fixed)) } else { None };
        let (id, owner, err, fixed) = self.scopes.iter().rev().find_map(known).expect("the nursery is open");
        let (name, at) = (self.part_name("task"), self.at(task.at));
        let sig = Signature { waits: self.machine, ..Signature::of_type(&f) };
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        // The loop around this task is not that of a task which it starts.
        let (mut outer, home) = (self.shared.take(), self.home());
        let across = outer.as_mut().filter(|s| s.loop_of.is_none()).map(|s| {
            let of = (format!("across${id}"), home);
            s.loop_of = Some(of.clone());
            of
        });
        if let Some((l, _)) = &across {
            // It lasts until the nursery is over, and so longer than its block.
            let declared = self.declare("wave_across", l);
            self.bodies[home].ahead.push_str(&format!("{declared};\n"));
            self.shared = outer.take();
        }
        let (_, code, Body { captures: used, frame, .. }) = self.within(&sig, captures, params, body, false, |cx| {
            if sig.err == Ty::Never {
                return;
            }
            let ((), told) = cx.nested(|cx| {
                let c = cx.c(&err);
                let error = cx.reach(cx.bodies.len() - 1, owner, &format!("error${id}"), &c);
                let (v, drop) = (cx.widened("ret.err", &sig.err, &err), cx.drop_of(&sig.err, "ret.err"));
                let first = match &across {
                    Some((l, owner)) => format!("wave_item_failed(t, &{})", cx.reach(cx.bodies.len() - 1, *owner, l, "wave_across")),
                    None => "wave_fail(t->in)".into(),
                };
                cx.line(format!("if ({first}) {error} = {v}; else {{ {drop} }}"));
            });
            cx.line(format!("if (ret.failed) {{\n{told}}}"));
        });
        if across.is_none() {
            self.shared = outer;
        }
        // What it takes along comes first in its frame, or is all there is to it.
        let env = format!("struct {name}_env");
        let (c, begun, place) = match frame {
            Some(frame) => {
                let (before, value) = Self::kept(&env, used);
                let own = if before.is_empty() { String::new() } else { format!("{env} env; ") };
                let top = format!("int64_t depth = WAVE_ON_THIS(1);\n{}", if before.is_empty() { String::new() } else { format!("{env} *env = &frame->env;\n") });
                let code = format!("{};\n{code}", self.declare(&ret, "ret"));
                self.step(Step { name: &name, inline: "", before, head: format!("{own}int at;"), fixed: &[], top, code, ends: ENDS }, frame);
                if let Some((l, _)) = &across {
                    let n = self.reach(self.bodies.len() - 1, owner, &format!("nursery${id}"), "nursery");
                    let l = self.reach(self.bodies.len() - 1, home, l, "wave_across");
                    self.share_out(&name, &l, &n, &value.expect("it takes the counter along"), &at);
                    let gate = self.scopes.iter_mut().rev().find_map(|s| if let Kind::Nursery(g) = &mut s.kind && g.id == id { Some(g) } else { None });
                    return gate.expect("found above").rooms.extend([format!("{name}_frame"), "wave_waiter".into()]);
                }
                (format!("{name}_frame"), format!("{}{name}_here->at = 0;", value.map_or(String::new(), |v| format!("{name}_here->env = {v}; "))), "env.")
            }
            None => {
                let (first, begun, c) = match self.env(&name, used) {
                    Some((c, first, value)) => (first, format!("*{name}_here = {value};"), c),
                    None => ("(void)env_;\n".into(), String::new(), "char".into()),
                };
                self.function(&name, &format!("static step {name}(task *t, void *env_)"), &format!("{first}int64_t depth = WAVE_ON_THIS(1); (void)depth;\n{ret} ret;\n{code}return {ENDS};\n"));
                (c, begun, "")
            }
        };
        let n = self.reach(self.bodies.len() - 1, owner, &format!("nursery${id}"), "nursery");
        if fixed {
            // `await spawn` waits for a place, under any cancel, since every spawned task starts.
            let (wait, stands) = (self.waiter("wave_wait", "wait", &[]), self.at(waits_at));
            let place = self.pause("wave_wait", &wait, &format!("wave_take_place(t, &{wait}, &{n}, {stands})"));
            self.line(place);
            self.line(format!("{c} *{name}_here = wave_spawn_in(t, &{n}, {wait}.into, {name}, {at});"));
        } else {
            self.line(format!("{c} *{name}_here = wave_spawn(t, &{n}, {name}, {at});"));
        }
        self.line(begun);
        for i in params {
            let place = format!("{name}_here->{place}{}_{i}", self.locals[*i].name);
            let hold = self.hold_of(&self.local_type(*i), &place, &format!("wave_task_of({name}_here)"));
            self.line(hold);
        }
        let gate = self.scopes.iter_mut().rev().find_map(|s| if let Kind::Nursery(g) = &mut s.kind && g.id == id { Some(g) } else { None });
        gate.expect("found above").rooms.push(c);
        // The task has started, and now the cancel of this one counts.
        if fixed {
            self.line("t->gone = t->scope->cancelled;".into());
            self.cut("t->gone");
        }
    }

    // ---- `access fn` and `iter fn`

    /// The C type of the block that such a function calls.
    pub(super) fn block_type(&mut self, y: &Lent, waits: bool) -> String {
        let lent = self.carried(&y.ty, How::Lend(y.mutable));
        if waits {
            let lent = self.c(&lent);
            let key = format!("block {lent}");
            if !self.instances.contains_key(&key) {
                let name = known("lends", &key);
                self.define_frame(&name, vec![], "", &Self::block_head(&lent));
                self.instances.insert(key.clone(), format!("{name}_frame *"));
            }
            return self.instances[&key].clone();
        }
        self.c(&Ty::Fn(Arc::new(FnTy { pointer: false, mode: Mode::Read, params: vec![(Mode::Move, lent)], ret: Ty::named("bool"), fails: vec![], needs: None })))
    }

    /// `yield`: calls the block. An `access fn` goes on however the block was left, and an `iter fn` ends when told to.
    pub(super) fn lend(&mut self, e: &'a Ex) {
        let y = self.bodies.last().unwrap().sig.yields.clone().expect("the checker keeps `yield` in these");
        let place = if let ExKind::SomeRef(place) = &e.kind { place } else { e };
        let v = self.value(place, &y.ty, How::Lend(y.mutable));
        let waits = self.bodies[self.home()].frame.is_some();
        let c = self.block_type(&y, waits);
        let block = self.reach(self.bodies.len() - 1, self.home(), "block", &c);
        if waits {
            self.lend_to(&block, &v);
        }
        let call = if waits { format!("{block}->stop") } else { format!("{block}.call({block}.env, {}, {v})", self.deeper()) };
        if y.kind == FnKind::Access {
            return self.line(if waits { String::new() } else { format!("{call};") });
        }
        let before = self.state.clone();
        let ((), code) = self.nested(|cx| {
            cx.give("0");
            cx.go_home(Exit::Normal, "stopped = true; goto leave;");
        });
        self.state = before;
        self.line(format!("if ({call}) {{\n{code}}}"));
    }

    /// Calls the function that `value` names with `body` as its block, and then goes where the block left for.
    /// `other` is the `else`, and where the whole `with` stands.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn open_with(&mut self, bind: usize, value: &'a Ex, body: &'a Block, other: Option<(&'a Block, Span)>, again: bool, want: &Ty, how: How) -> String {
        let (call, handler) = match &value.kind {
            ExKind::Try(call) => (&**call, None),
            ExKind::CatchBlock(call, name, handler) => (&**call, Some((*name, handler))),
            _ => (value, None),
        };
        let (result, left) = (self.result(want, how), self.name("left"));
        let declared = self.declare("int", &left);
        self.line(format!("{declared} = 0;"));
        let mut met = None;
        // To lend something on is to wait for whoever gets it.
        let lends = self.bodies[self.home()].frame.is_some() && body.statements().iter().any(|s| matches!(s.kind, StKind::Yield(_)));
        let block = self.machine && (body.waits() || lends);
        let failed = self.call_with(call, block, |cx, sig| {
            let before = cx.state.clone();
            if before.dead {
                return Given::Plain(String::new());
            }
            let y = sig.yields.as_ref().expect("only these are opened");
            let name = cx.part_name("block");
            let outer = cx.bodies.last().unwrap().sig.clone();
            let around = Some(Around { left: left.clone(), exits: vec![] });
            cx.bodies.push(Body { around, ..Body::new(Signature { waits: sig.waits || block, ..outer }, "depth", cx.scopes.len()) });
            let ((), code) = cx.nested(|cx| {
                cx.scoped(Kind::Block, |cx| {
                    let (ty, bound) = (cx.local_type(bind), cx.bound(bind));
                    let got = cx.seen("lent".into(), y.ty.clone(), How::Lend(y.mutable));
                    let v = cx.coerce(got, &ty, bound);
                    cx.bind(bind, &v, cx.scopes.len() - 1);
                    if again {
                        return cx.round(body, CALLED);
                    }
                    let inside = if result.is_empty() { String::new() } else {
                        let c = cx.variable_type(want, how);
                        cx.reach(cx.bodies.len() - 1, cx.bodies.len() - 2, &result, &c)
                    };
                    cx.inside(body, want, how, &inside);
                });
                if other.is_some() {
                    let left = cx.reach(cx.bodies.len() - 1, cx.bodies.len() - 2, &left, "int");
                    cx.line(format!("{left} = 1;"));
                }
            });
            let Body { captures, around, frame, .. } = cx.bodies.pop().unwrap();
            let end = std::mem::replace(&mut cx.state, before.clone());
            let lent = cx.carried(&y.ty, How::Lend(y.mutable));
            let lent = cx.c(&lent);
            if let Some(frame) = frame {
                met = Some((before, end, around.unwrap().exits));
                let c = format!("struct {name}_env");
                let (defined, env) = Self::kept(&c, captures);
                let (field, first) = if env.is_some() { (format!(" {c} env;"), format!("{c} *env = &frame->env;\n")) } else { (String::new(), String::new()) };
                let top = format!("int64_t depth = frame->depth;\n{lent} lent = frame->lent;\n{first}");
                // However it is left, that is for the function around it to say.
                cx.step(Step { name: &name, inline: "", before: defined, head: Self::block_head(&lent) + &field, fixed: &["stop"], top, code: format!("{code}leave: ;\n"), ends: "DONE" }, frame);
                return Given::Block { name, env };
            }
            let (first, env) = cx.surroundings(&name, captures);
            cx.function(&name, &format!("INLINE static bool {name}(void *env_, {}, {lent} lent)", cx.context()), &format!("{first}(void)depth;\nbool stop = false;\n{code}leave: ;\nreturn stop;\n"));
            met = Some((before, end, around.unwrap().exits));
            Given::Plain(format!("({}){{{name}, {env}}}", cx.block_type(y, false)))
        }).failed;
        let Some((before, end, exits)) = met else { return "0".into() };
        // Each way out starts from what was known where it began.
        let one = |cx: &mut Self, state: State, cond: String, run: &mut dyn FnMut(&mut Self)| {
            cx.state = State { dead: false, ..state };
            let ((), code) = cx.nested(|cx| run(cx));
            cx.state = before.clone();
            cx.line(format!("if ({cond}) {{\n{code}}}"));
        };
        if let Some((failed, error, from)) = failed {
            one(self, before.clone(), format!("UNLIKELY({failed})"), &mut |cx| match handler {
                None => cx.fail_with(&error, &from),
                Some((name, handler)) => cx.scoped(Kind::Block, |cx| {
                    cx.caught(name, &error, &from);
                    cx.inside(handler, &unit(), How::Own, "");
                }),
            });
        }
        for (k, Way { how, depth, jump, state }) in exits.into_iter().enumerate() {
            one(self, state, format!("{left} == {}", k + 2), &mut |cx| cx.exit(how, depth, &jump));
        }
        if !again {
            let mut after = end;
            if let Some((other, at)) = other {
                let ((), code) = self.nested(|cx| {
                    cx.inside(other, want, how, &result);
                    cx.let_go(at, 1);
                });
                self.out.push_str(&format!("if (!{left}) {{\n{code}}}\n"));
                let missed = std::mem::replace(&mut self.state, after);
                // Only now has the function ended that lent it.
                let ((), code) = self.nested(|cx| cx.let_go(at, 0));
                if !code.is_empty() {
                    self.out.push_str(&format!("if ({left} == 1) {{\n{code}}}\n"));
                }
                after = std::mem::replace(&mut self.state, before.clone());
                if after.dead {
                    after = missed;
                }
            }
            after.live.truncate(before.live.len());
            self.state = after;
        }
        self.arrived(result, want, how)
    }

    fn call(&mut self, e: &'a Ex) -> Done {
        if let ExKind::Nursery { .. } = e.kind {
            return self.nursery(e);
        }
        if let Some((goes, parts)) = self.text_goes(e) {
            self.write_text(goes, parts);
            return Done { got: Got { c: "0".into(), ty: unit(), form: Form::Value }, failed: None, ends: true };
        }
        self.call_with(e, false, |_, _| Given::Plain(String::new()))
    }

    /// The type of an argument, as far as it is known here. Whether a parameter that is a function may pause is not in it.
    fn given(&self, e: &Ex) -> Ty {
        let named = if let ExKind::Move(e) | ExKind::MutRef(e) = &e.kind { e } else { e };
        match named.kind {
            ExKind::Local(i) if matches!(named.ty, Ty::Fn(_)) => self.local_type(i),
            _ => match self.real(&e.ty) {
                // One in a box passes as what it is.
                ty if matches!(peel(&ty), Ty::Fn(_)) => peel(&ty).clone(),
                ty => ty,
            },
        }
    }

    /// Calls a function, with the block that `more` adds once the arguments are there. `block` says whether that waits.
    fn call_with(&mut self, e: &'a Ex, block: bool, more: impl FnOnce(&mut Self, &Signature) -> Given) -> Done {
        let ExKind::Call { callee, types, args, wait, .. } = &e.kind else { unreachable!("only a call is marked") };
        let types: Vec<Ty> = types.iter().map(|t| self.real(t)).collect();
        let given: Vec<Ty> = args.iter().map(|a| self.given(&a.1)).collect();
        enum Target<'t> {
            Name(String),
            Value(&'t Ex, Ty),
            Library(&'static str, &'t Sig, library::Turns),
            /// A method that a `dyn` brings with it.
            Slot(&'t str),
        }
        let (target, sig) = match callee {
            Callee::Value(f) => {
                // A `move fn` is moved into its call.
                let named = if let ExKind::Move(f) = &f.kind { f } else { f };
                let ExKind::Local(i) = named.kind else { unreachable!("only a named function is called") };
                let ty = self.local_type(i);
                let Ty::Fn(t) = &ty else { unreachable!("a function") };
                let sig = Signature::of_type(t);
                (Target::Value(f, ty), sig)
            }
            Callee::Fn(module, name, sig) => match self.fns.get(&(module.as_str(), name.as_str())) {
                Some(f) => {
                    self.calling = e.at;
                    let (name, sig) = self.instance(f, &types, &given, self.clause, block);
                    (Target::Name(name), sig)
                }
                None => {
                    let s = self.signature(sig, &types, &given).1;
                    let io = self.io && *wait != Wait::No;
                    (Target::Library(library::row(module, name, types.first(), io).expect("refused without one"), sig, library::turns(module, name, types.first(), io)), s)
                }
            },
            Callee::Method(_, name, sig) if types.last().unwrap().is("dyn") => {
                let (sig, all) = (self.signature(sig, &types, &given).1, self.signature(sig, &types, &[]).1);
                if sig.err != all.err {
                    self.refuse(e.at, format!("a call of `{name}` in a `dyn` that fails as its argument does"));
                }
                if sig.waits != all.waits {
                    self.refuse(e.at, format!("a call of `{name}` in a `dyn` that waits as its argument does"));
                }
                (Target::Slot(name), sig)
            }
            Callee::Method(interface, name, sig) => {
                let own = types.last().unwrap();
                let f = self.fns[&(impl_module(interface, number(own)).as_str(), name.as_str())];
                let Some((name, sig)) = self.implementation(sig, f, &types, &given, self.clause, e.at) else {
                    return Done { got: Got { c: "0".into(), ty: Ty::Never, form: Form::Value }, failed: None, ends: true };
                };
                (Target::Name(name), sig)
            }
        };
        // Value operands first, then places: the same order the checker assumes.
        let mut early: Vec<Result<String, Vec<Key>>> = vec![];
        for (i, ((mode, a), (_, ty))) in args.iter().zip(&sig.params).enumerate() {
            if let (ExKind::FnName(name), Callee::Fn(module, _, declared)) = (&a.kind, callee) && self.fns.get(&apart(name)).is_some_and(|f| f.sig.kind.called_back()) {
                let context = matches!(&declared.params[i].2, Ty::Fn(f) if f.params.first().is_some_and(|p| behind(p.0, &p.1) == Some(Behind::Context)));
                // A hook knows its state, and C is given the handler.
                early.push(Ok(if module == "hook" { "0".into() } else { self.callback(name, ty, context) }));
                continue;
            }
            // The checker lets nothing lead back to here by its name, unless the call is written `await box`.
            self.lends = *wait != Wait::Boxed && matches!(a.kind, ExKind::FnName(_));
            let simple = self.w.class(&a.ty) == Class::Copy && !self.w.holds_array(&a.ty);
            early.push(if *mode != Mode::Move && Interp::is_place(a) && (*mode == Mode::Mut || !simple) {
                let mut keys = vec![];
                self.keys(a, *mode == Mode::Mut, &mut keys);
                Err(keys)
            } else {
                Ok(self.value(a, ty, if *mode == Mode::Move { How::Own } else { How::Lend(*mode == Mode::Mut) }))
            });
        }
        let mut values = vec![];
        for ((v, (mode, a)), (_, ty)) in early.into_iter().zip(args).zip(&sig.params) {
            values.push(match v {
                Ok(v) => v,
                Err(keys) => {
                    let (place, from) = self.resolve(a, &mut keys.into_iter());
                    let got = self.lent(place, from);
                    self.coerce(got, ty, How::Lend(*mode == Mode::Mut))
                }
            });
        }
        // `min`, `max` and `abs` work on the wide numbers of a clause. Everything else gets what its signature says.
        let wide = matches!(callee, Callee::Fn(m, n, _) if m == "core" && ["min", "max", "abs"].contains(&n.as_str()));
        if !wide {
            for ((v, (_, a)), (mode, ty)) in values.iter_mut().zip(args).zip(&sig.params) {
                *v = self.narrow(std::mem::take(v), ty, if *mode == Mode::Mut { How::Lend(true) } else { How::Own }, a.at);
            }
        }
        for ((v, (_, a)), (_, ty)) in values.iter().zip(args).zip(&sig.params).filter(|(_, p)| p.1.absent_view().unwrap_or(&p.1).is("cstr")) {
            let (there, v) = if ty.is("cstr") { (String::new(), v.clone()) } else { (format!("{v}.tag && "), format!("{v}.as.v1._0")) };
            self.line(format!("if (UNLIKELY({there}memchr({v}.data, 0, (size_t){v}.len))) wave_trap({}, \"C would take the zero in this text for its end\");", self.at(a.at)));
        }
        values.iter().for_each(|v| self.take(v));
        // Nobody else can reach what is lent to be changed, and any value may be moved. So it goes there and comes back, and
        // the variable has no address that anybody knows. Not where the call waits, or gives a part of it.
        let mut back = String::new();
        if let Callee::Fn(module, name, _) = callee && !sig.waits && e.lends(self.w).is_none() && self.fns.get(&(module.as_str(), name.as_str())).is_some_and(|f| fills(f)) {
            for (v, (mode, ty)) in values.iter_mut().zip(&sig.params) {
                if *mode != Mode::Mut || self.is_view(ty) || self.w.holds_array(ty) {
                    continue;
                }
                let (own, c) = (self.name("own"), self.c(ty));
                let declared = self.declare(&c, &own);
                self.line(format!("{declared} = *{v};"));
                back.push_str(&format!("*{v} = {own};\n"));
                *v = format!("(&{own})");
            }
        }
        let fails = sig.err != Ty::Never;
        let waits = self.p.tasks && *wait != Wait::No;
        let (out, form) = match target {
            Target::Library(row, declared, turns) => {
                let block = more(self, &sig);
                let to = match (block, sig.params.get(1)) {
                    (_, Some((_, ty @ Ty::Fn(f)))) if f.needs.is_some() => Given::Value(values[1].clone(), ty.clone(), self.told(&args[1].1)),
                    (Given::Plain(block), _) if block.is_empty() => Given::Plain(values.get(1).cloned().unwrap_or_default()),
                    (block, _) => block,
                };
                let clause = self.clause;
                self.clause = clause && wide;
                let stays = crate::check::isolates(e).filter(|work| work.ty.waits());
                // What moved into the closure still stands where it came from.
                let takes: Vec<(Ty, String)> = match stays.map(|work| &work.kind) {
                    Some(ExKind::Closure { captures, .. }) => captures.iter().filter(|c| c.0 == Mode::Move).map(|c| (self.local_type(c.1), self.local(c.1))).collect(),
                    _ => vec![],
                };
                let turns = match (waits, stays.is_some()) {
                    (false, _) => library::Turns::None,
                    (true, true) => library::Turns::Pauses,
                    (true, false) => turns,
                };
                let out = self.in_turn(turns, e.at, |cx| {
                    if stays.is_some() { cx.stays(&sig, &values, &takes, e.at) } else if let Some(f) = crate::check::asked(e) { cx.asks(&sig, &values, cx.told(f)) } else { cx.library(row, declared, &types, &sig, &values, &to, e.at) }
                });
                self.clause = clause;
                out
            }
            Target::Name(_) | Target::Value(..) | Target::Slot(_) => {
                let hidden = usize::from(matches!(target, Target::Slot(_)));
                let block = more(self, &sig);
                // The `dyn` that a method comes from, and which of its two copies is meant.
                let it = values.first().map_or(String::new(), |v| format!("({}{v})", if sig.params[0].0 == Mode::Move { "" } else { "*" }));
                let bare = usize::from(self.clause || self.bare);
                let out = if sig.waits {
                    let to = match target {
                        Target::Name(name) if *wait == Wait::Boxed => Reached::Boxed(name),
                        Target::Name(name) => Reached::Here(name),
                        Target::Value(f, ty) => {
                            let (told, f) = (self.told(f), self.value(f, &ty, How::Lend(false)));
                            self.through(&f, &ty, told)
                        }
                        Target::Slot(name) => Reached::Value { c: self.slot_type(&types, name), code: format!("{it}.of->m_{name}[{bare}]"), env: format!("{it}.self"), room: "0".into(), told: "true".into() },
                        Target::Library(..) => unreachable!("done above"),
                    };
                    self.awaited(to, &sig, &values[hidden..], block)
                } else {
                    let mut list: String = values.iter().zip(&sig.params).skip(hidden).map(|(v, (mode, ty))| if *mode == Mode::Mut && ty.is("slice") { format!(", {v}.data, {v}.len") } else { format!(", {v}") }).collect();
                    if let Given::Plain(block) = block && !block.is_empty() {
                        list.push_str(&format!(", {block}"));
                    }
                    let depth = self.deeper();
                    let call = match target {
                        Target::Value(f, ty) => {
                            let f = self.value(f, &ty, How::Lend(false));
                            if matches!(&ty, Ty::Fn(t) if t.pointer) { format!("{f}(0, {depth}{list})") } else { format!("{f}.call({f}.env, {depth}{list})") }
                        }
                        Target::Name(name) => format!("{name}({depth}{list})"),
                        Target::Slot(name) => format!("{it}.of->m_{name}[{bare}]({it}.self, {depth}{list})"),
                        Target::Library(..) => unreachable!("done above"),
                    };
                    let out = self.outcome(&sig, &call);
                    self.line(back);
                    out
                };
                if waits {
                    self.cut("t->gone");
                }
                (out, self.seen(String::new(), sig.ret.clone(), sig.how).form)
            }
        };
        if fails {
            let got = Got { c: format!("{out}.ok"), ty: sig.ret, form };
            return Done { got, failed: Some((format!("{out}.failed"), format!("{out}.err"), sig.err)), ends: true };
        }
        Done { got: Got { c: out, ty: sig.ret, form }, failed: None, ends: true }
    }

    /// Runs a call for its effect, and keeps what it gives.
    pub(super) fn outcome(&mut self, sig: &Signature, call: &str) -> String {
        if gives_nothing(sig) {
            self.line(format!("{call};"));
            return "0".into();
        }
        let out = self.out_type(sig);
        let (name, c) = (self.name("out"), self.c(&out));
        let declared = self.declare(&c, &name);
        self.line(format!("{declared} = {call};"));
        name
    }

    /// Calls C by the name it has there. The declaration is ours, so it is given a name that no header uses.
    pub(super) fn foreign(&mut self, wrapper: &str, f: &Func, sig: &Signature) -> String {
        let (mut types, mut args, mut lent) = (vec![], vec![], None);
        for (i, (mode, ty)) in sig.params.iter().enumerate() {
            let v = self.bodies[0].vars[&i].clone();
            if behind(*mode, &f.sig.params[i].2) == Some(Behind::Context) {
                let (number, kind) = (self.name("lent"), self.kind(ty));
                self.line(format!("void *{number} = wave_lent_open({v}, {kind});"));
                types.push("void *".into());
                args.push(number.clone());
                lent = Some(number);
                continue;
            }
            // A pointer that has to be used up is lent as a reference to it, and C gets the pointer itself.
            let place = if *mode != Mode::Move && self.by_pointer(ty, *mode == Mode::Mut) { format!("(*{v})") } else { v.clone() };
            let pointer = |c: String| if *mode == Mode::Mut { format!("{c} *") } else { format!("const {c} *") };
            let (c, arg) = match ty.absent_view().unwrap_or(ty) {
                Ty::Named(n, of) if n == "slice" => (pointer(self.c(&of[0])), format!("{v}.data")),
                Ty::Named(n, _) if n == "cstr" => (pointer("char".into()), format!("(const char *){v}.data")),
                Ty::Named(n, _) if n == "cptr" => (self.c(ty), place),
                Ty::Named(n, of) if n == "option" && !of[0].is("cptr") => (pointer(self.c(&of[0])), format!("({place}.tag ? &{place}.as.v1._0 : 0)")),
                Ty::Named(n, of) if n == "option" && *mode == Mode::Mut => {
                    if self.w.class(ty) == Class::Linear {
                        self.line(format!("if (UNLIKELY({place}.as.v1._0)) wave_trap({}, \"`%s` would put another pointer over a `%s` that nobody ended\", {}, {});", self.at(f.at), quoted(&f.name), quoted(&of[0].to_string())));
                    }
                    (format!("{} *", self.c(&of[0])), format!("&{place}.as.v1._0"))
                }
                Ty::Named(n, of) if n == "option" => (self.c(&of[0]), format!("{place}.as.v1._0")),
                _ if self.by_pointer(ty, *mode == Mode::Mut) => (pointer(self.c(ty)), v),
                _ => (self.c(ty), v),
            };
            types.push(c);
            args.push(arg);
        }
        let given = if let Ty::Named(n, of) = &sig.ret && n == "option" { &of[0] } else { &sig.ret };
        let (name, c) = (self.part_name(&f.name), if given.is("unit") { "void".into() } else { self.c(given) });
        let list = if types.is_empty() { "void".into() } else { types.join(", ") };
        self.calls_c = true;
        // `facts` measures a function without asking any header.
        let symbol = self.p.symbols.get(&f.name).cloned().unwrap_or_else(|| format!("C_NAME({})", quoted(&f.name)));
        self.item(Part::Names, &name, format!("extern {c} {name}({list}) {symbol};\n"));
        let marks = self.sites.remove(wrapper).map(|row| {
            let site = self.part_name("site");
            self.item(Part::Data, &site, format!("static WAVE_SITES wave_site {site} = {{{row}, (const void *){name}}};\n"));
            let called = crate::headers::in_c(&f.name);
            let known = [Some(called), called.strip_suffix('f')].iter().flatten().any(|n| KNOWN.contains(n));
            if known && types.iter().any(|c| c.ends_with('*')) {
                self.known.insert(called.into());
            }
            [0, 1].map(|behind| format!("WAVE_MARK{}({site}, {behind});", if known { "_KNOWN" } else { "" }))
        }).unwrap_or_default();
        let out = if self.io && f.sig.needs.iter().any(|n| n == "suspend") {
            self.on_helper(f, given, &name, &types, &args, &marks)
        } else {
            let [before, after] = marks;
            self.line(before);
            let out = self.outcome(&Signature::plain(given.clone()), &format!("{name}({})", args.join(", ")));
            self.line(after);
            out
        };
        if let Some(number) = lent {
            self.line(format!("wave_lent_close({number}, {});", self.at(f.at)));
        }
        if *given != sig.ret {
            return format!("(({}){{.as.v1._0 = {out}}})", self.c(&sig.ret));
        }
        if given.is("cptr") {
            self.line(format!("if (UNLIKELY(!{out})) wave_trap({}, \"`%s` gave back null, and its result is no `option`\", {});", self.at(f.at), quoted(&f.name)));
        }
        out
    }

    /// Lets a helper thread call the C function `name`, while the task waits.
    fn on_helper(&mut self, f: &Func, ret: &Ty, name: &str, types: &[String], args: &[String], [before, after]: &[String; 2]) -> String {
        let (call, unit) = (self.part_name("call"), ret.is("unit"));
        let mut fields: String = types.iter().enumerate().map(|(i, c)| format!(" {c} a{i};")).collect();
        if !unit {
            fields.push_str(&format!(" {} out;", self.c(ret)));
        }
        let given: Vec<String> = (0..args.len()).map(|i| format!("c->a{i}")).collect();
        let result = if unit { "" } else { "c->out = " };
        self.items.push(Item { part: Part::Frames, name: call.clone(), text: format!("typedef struct {{ wave_call call;{fields} }} {call};\n"), after: Some(vec![]) });
        self.function(&call, &format!("static void run_{call}(void *p)"), &format!("{call} *c = p; {before} {result}{name}({}); {after}\n", given.join(", ")));
        let (w, at) = (self.waiter(&call, &call, &[&call]), self.at(f.at));
        let set: String = args.iter().enumerate().map(|(i, a)| format!(", .a{i} = {a}")).collect();
        let wait = self.pause(&call, &w, &format!("({w} = ({call}){{.call = {{0}}{set}}}, wave_on_helper(t, &{w}.call, IN_C, run_{call}, &{w}, {at}))"));
        self.line(wait);
        self.cut("t->gone");
        if unit { "0".into() } else { format!("{w}.out") }
    }

    // ---- constants

    /// A constant is worked out now, by the interpreter, and becomes data. `check` has seen that it can be.
    fn constant(&mut self, name: &str, span: Span) -> Got {
        if !self.consts.contains_key(name) {
            let ty = self.plain(&self.w.consts[name]);
            let value = Interp::new(self.w, self.p, Files::in_memory()).known(name).ok().expect("a constant that was computed before");
            // Whoever uses it first, a function in it keeps its contracts.
            let (clause, bare) = (std::mem::take(&mut self.clause), std::mem::take(&mut self.bare));
            let data = self.data_of(&value, &ty);
            (self.clause, self.bare) = (clause, bare);
            let known = match data {
                Some(data) if self.by_pointer(&ty, false) => {
                    let (var, c) = (known(&hint(name), &format!("constant {name}")), self.c(&ty));
                    self.item(Part::Data, &var, format!("static {c} {var} = {data};\n"));
                    Ok((var, ty))
                }
                Some(data) if self.is_scalar(&ty) => Ok((data, ty)),
                Some(data) => Ok((format!("(({}){data})", self.c(&ty)), ty)),
                None => Err(format!("the constant `{name}`, which is a `{ty}`")),
            };
            self.consts.insert(name.into(), known);
        }
        match self.consts[name].clone() {
            Err(what) => Got { c: self.refuse(span, what), ty: Ty::Never, form: Form::Value },
            Ok((c, ty)) if self.by_pointer(&ty, false) => self.lent(c, ty),
            Ok((c, ty)) => Got { c, ty, form: Form::Value },
        }
    }

    /// A value as a C initialiser, or `None` when it cannot be written down.
    pub(super) fn data_of(&mut self, v: &Value, ty: &Ty) -> Option<String> {
        if let (Ty::Named(n, args), true) = (ty, matches!(ty, Ty::Named(n, _) if n == "box" || n == "vec")) {
            let (parts, inner) = match v {
                Value::List(vs) if n == "vec" => (vs.iter().map(|v| self.data_of(v, &args[0])).collect::<Option<Vec<_>>>()?, &args[0]),
                _ => (vec![self.data_of(v, &args[0])?], &args[0]),
            };
            let (all, c) = (parts.join(", "), self.c(inner));
            let name = known("data", &format!("{c} {all}"));
            self.data(&name, format!("static {c} {name}[] = {{{}}};\n", if parts.is_empty() { "0" } else { &all }));
            return Some(if n == "box" { name } else { format!("{{{name}, {}, 0}}", parts.len()) });
        }
        match v {
            Value::Unit => Some("0".into()),
            Value::Int(n, _) => Some(literal(*n)),
            Value::Float(x, single) => Some(fraction(*x, *single)),
            Value::Bool(b) => Some(b.to_string()),
            Value::Str(s) => Some(format!("{{{}}}", text(s))),
            Value::Embedded(file) => {
                let name = known("file", &crate::sha256::sha256(file.bytes()));
                if self.glued.insert(name.clone()) {
                    self.item(Part::Places, &name, format!("extern const uint8_t {name}[];\n"));
                    self.files.push((name.clone(), file.clone()));
                }
                Some(format!("{{(uint8_t *){name}, {}}}", file.bytes().len()))
            }
            Value::List(vs) if ty.is("simd.u8x16") => Some(format!("{{{}}}", vs.iter().map(|v| self.data_of(v, &Ty::named("u8"))).collect::<Option<Vec<_>>>()?.join(", "))),
            Value::List(vs) => {
                let Ty::Named(_, args) = ty else { return None };
                let parts = vs.iter().map(|v| self.data_of(v, &args[0])).collect::<Option<Vec<_>>>()?;
                Some(if parts.is_empty() { "{0}".into() } else { format!("{{{{{}}}}}", parts.join(", ")) })
            }
            Value::Struct(_, vs) => {
                let fields = self.w.fields(ty)?;
                let parts = fields.iter().zip(vs).map(|((n, t), v)| Some(format!(".f_{n} = {}", self.data_of(v, &self.plain(t))?))).collect::<Option<Vec<_>>>()?;
                Some(format!("{{{}}}", if parts.is_empty() { "0".into() } else { parts.join(", ") }))
            }
            Value::Variant(_, i, vs) => {
                let types = self.w.variants(ty).swap_remove(*i as usize).3;
                let parts = types.iter().zip(vs).map(|(t, v)| self.data_of(v, &self.plain(t))).collect::<Option<Vec<_>>>()?;
                Some(self.variant_of(ty, *i as usize, &parts))
            }
            Value::Numbers(n) => Some(format!("{{{{{}}}}}", n.0.map(|x| format!("UINT64_C({x})")).join(", "))),
            Value::Fn(name) => self.named(name, ty).filter(|_| matches!(ty, Ty::Fn(f) if f.pointer)),
            Value::OneOf(..) | Value::Buf(..) | Value::Id(_) | Value::Handle(..) | Value::File(_) | Value::Signal(_) | Value::Atomic(_) | Value::End(_) | Value::Map(_) | Value::Pool(_) | Value::Range(..) | Value::Ref(_) | Value::Two(..)
            | Value::Nothing | Value::Closure(..) => None,
        }
    }
}
