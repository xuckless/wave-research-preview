//! Values to call a function with, made from its types and a seed.

use super::*;
use crate::hir::Func;
use crate::types::ShapeTy;
use crate::unseen;

/// Splitmix64: small, and the same on every machine.
pub struct Rng(pub u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Deeper values than this are not made, so that a recursive type ends.
const DEEPEST: usize = 6;
const LONGEST: usize = 5;
/// How often to try for a value that meets its type's invariants.
const TRIES: usize = 50;
const LETTERS: &[char] = &['a', 'b', 'c', ' ', '1', '-', '+', '\n', '\u{e9}'];
const FRACTIONS: &[f64] = &[0.0, 1.0, -1.0, 0.5, -2.25, 3.0, 100.0, 1e9, 1e-9];

impl Interp<'_> {
    /// The type each parameter of a generic function stands for in a trial, if there is a fitting one.
    pub fn stand_ins(&self, f: &Func) -> Option<HashMap<String, Ty>> {
        let fits = |t: &Ty, g: &crate::ast::Generic| g.bounds.iter().all(|b| self.w.meets(t, &b.text(), &[]));
        let named = self.w.impls.iter().map(|i| i.1.as_str()).filter(|t| self.w.types.get(*t).is_some_and(|t| t.generics.is_empty()));
        let types: Vec<Ty> = ["i64"].into_iter().chain(named).map(Ty::named).collect();
        f.sig.generics.iter().map(|g| Some((g.name.text.clone(), types.iter().find(|t| fits(t, g))?.clone()))).collect()
    }

    /// `None` when no value of the type can be made up, such as an id without its store.
    pub fn input(&mut self, ty: &Ty, rng: &mut Rng, depth: usize) -> Option<Value> {
        let Ty::Named(name, args) = ty else { return None };
        if depth > DEEPEST || self.w.class(ty) == Class::Linear {
            return None;
        }
        if let Some((lo, hi)) = int_range(ty) {
            let n = match rng.below(10) {
                0..=5 => rng.below(12) as i128 - 3,
                6 => rng.below(300) as i128 - 100,
                7 => [lo, lo + 1, hi - 1, hi][rng.below(4)],
                _ => rng.next() as i64 as i128,
            };
            return Some(Value::Int(if n < lo || n > hi { wrap(n, kind_of(ty)) } else { n }, kind_of(ty)));
        }
        match name.as_str() {
            "unit" => Some(Value::Unit),
            "bool" => Some(Value::Bool(rng.below(2) == 1)),
            "f32" | "f64" => Some(float(FRACTIONS[rng.below(FRACTIONS.len())], name == "f32")),
            "string" | "str" => Some(Value::Str((0..rng.below(LONGEST + 2)).map(|_| LETTERS[rng.below(LETTERS.len())]).collect())),
            "rand.repeatable" => Some(Value::Numbers(super::rand::Numbers::new(rng.next()))),
            "box" => self.input(&args[0], rng, depth + 1),
            "vec" | "slice" => {
                let n = rng.below(LONGEST + 1);
                Some(Value::List((0..n).map_while(|_| self.input(&args[0], rng, depth + 1)).collect()))
            }
            "blob" => self.input(&Ty::of("vec", Ty::named("u8")), rng, depth),
            "buf" | "ringbuf" => {
                let Value::List(vs) = self.input(&Ty::of("vec", args[0].clone()), rng, depth)? else { unreachable!() };
                let room = vs.len() + rng.below(LONGEST);
                Some(Value::Buf(vs, room))
            }
            "array" => {
                let Ty::Int(n) = args[1] else { return None };
                Some(Value::List((0..n).map(|_| self.input(&args[0], rng, depth + 1)).collect::<Option<_>>()?))
            }
            "store" => Some(Value::List((0..rng.below(LONGEST)).map_while(|_| self.input(&args[1], rng, depth + 1)).collect())),
            "pool" => Some(Value::Pool((0..rng.below(LONGEST)).map_while(|_| Some((1, Some(self.input(&args[0], rng, depth + 1)?)))).collect())),
            "map" => {
                let mut m = Map::default();
                for _ in 0..rng.below(LONGEST) {
                    // What cannot be made leaves the map shorter, as it does a list.
                    let (Some(k), Some(v)) = (self.input(&args[0], rng, depth + 1), self.input(&args[1], rng, depth + 1)) else { break };
                    let key = format!("{k:?}");
                    if !m.index.contains_key(&key) {
                        m.index.insert(key, m.entries.len());
                        m.entries.push(Some((k, v)));
                    }
                }
                Some(Value::Map(Box::new(m)))
            }
            _ => {
                // Only an invariant is worth another try. What cannot be made at all, as a struct with an id in it, would be
                // tried again at every level around it, `TRIES` to the power of the depth.
                for _ in 0..TRIES {
                    let v = self.shaped(ty, rng, depth)?;
                    if let Some(v) = self.unbroken(v, ty) {
                        return Some(v);
                    }
                }
                None
            }
        }
    }

    /// A struct or an enum.
    fn shaped(&mut self, ty: &Ty, rng: &mut Rng, depth: usize) -> Option<Value> {
        let Ty::Named(name, _) = ty else { return None };
        if let Some(fields) = self.w.fields(ty) {
            let fields = fields.iter().map(|(_, t)| self.input(t, rng, depth + 1)).collect::<Option<_>>()?;
            return Some(Value::Struct(name.as_str().into(), fields));
        }
        let variants = self.w.variants(ty);
        // A variant that nests too deep gives way to the next one.
        let from = rng.below(variants.len().max(1));
        (0..variants.len()).find_map(|k| {
            let (owner, i, _, tys) = &variants[(from + k) % variants.len()];
            let parts = tys.iter().map(|t| self.input(t, rng, depth + 1)).collect::<Option<_>>()?;
            Some(Value::Variant(owner.as_str().into(), *i as u32, parts))
        })
    }

    /// The value as it would be written at `at`, or something close when it has no literal.
    pub fn written(&self, v: &Value, at: Span) -> String {
        let all = |vs: &[Value]| vs.iter().map(|v| self.written(v, at)).collect::<Vec<_>>().join(", ");
        match v {
            Value::Str(s) => {
                let escaped = s.chars().map(|c| match c {
                    '\n' => "\\n".into(),
                    '\r' => "\\r".into(),
                    '\t' => "\\t".into(),
                    '"' | '\\' | '{' => format!("\\{c}"),
                    c => unseen::harmless(&c.to_string()),
                });
                format!("\"{}\"", escaped.collect::<String>())
            }
            Value::List(vs) => format!("[{}]", all(vs)),
            Value::Buf(vs, room) => format!("room for {room} [{}]", all(vs)),
            Value::Struct(n, vs) => {
                let Some(ShapeTy::Struct(fields)) = self.w.types.get(&**n).map(|t| &t.shape) else { unreachable!() };
                let fields: Vec<String> = fields.iter().zip(vs).map(|(f, v)| format!("{}: {}", f.0, self.written(v, at))).collect();
                format!("{}({})", self.w.spelled(n, at), fields.join(", "))
            }
            Value::Variant(n, i, vs) => {
                let name = self.variant_name(n, *i as usize);
                if vs.is_empty() { name } else { format!("{name}({})", all(vs)) }
            }
            Value::Map(m) => {
                let pairs = m.entries.iter().flatten().map(|(k, v)| format!("{}: {}", self.written(k, at), self.written(v, at)));
                format!("map {{ {} }}", pairs.collect::<Vec<_>>().join(", "))
            }
            Value::Pool(vs) => format!("pool [{}]", all(&vs.iter().filter_map(|s| s.1.clone()).collect::<Vec<_>>())),
            v => self.show(v),
        }
    }
}

/// How one call with made-up arguments ended.
pub enum Outcome {
    Fine,
    /// A `requires` of the function itself turned the arguments away.
    Refused,
    /// Out of steps or stack, which says nothing about the function.
    Exhausted,
    Trapped(Box<Trap>),
}

const SHRINK_ROUNDS: usize = 2_000;

impl<'a> Interp<'a> {
    pub fn trial(&mut self, f: &'a Func, args: &[Value], steps: u64) -> Outcome {
        self.slots = Stack::new(args.iter().cloned().map(Some).collect());
        (self.base, self.contracts, self.steps_left) = (0, Contracts::Checked, steps.into());
        self.calls = vec!["a trial"];
        self.types.clear();
        self.open.clear();
        self.olds.clear();
        self.resumes.clear();
        if f.sig.kind.opens() {
            let loops = f.sig.kind == crate::ast::FnKind::Iter;
            self.resumes.push(Resume { base: 0, contracts: Contracts::Checked, binds: &[], body: None, loops, left: None });
        }
        let lent = |i| Value::Ref(Place { slot: i, steps: vec![] });
        let values = args.iter().zip(&f.sig.params).enumerate().map(|(i, (v, (_, mode, _)))| match (mode, v) {
            (Mode::Move, v) => v.clone(),
            (Mode::Read, Value::Int(..) | Value::Float(..) | Value::Bool(_) | Value::Unit) => v.clone(),
            (Mode::Read | Mode::Mut, _) => lent(i),
        });
        let types = self.stand_ins(f).map_or(vec![], |map| f.sig.generics.iter().map(|g| map[&g.name.text].clone()).collect());
        match self.enter(f, types, values.collect()) {
            Err(Leave::Trap(t)) if t.cause != Cause::Program => Outcome::Exhausted,
            Err(Leave::Trap(t)) if f.all_requires().any(|c| t.broke(c)) => Outcome::Refused,
            Err(Leave::Trap(t)) => Outcome::Trapped(t),
            Ok(_) | Err(_) => Outcome::Fine,
        }
    }

    /// Makes the arguments of a trapping call smaller while it still traps in the same place.
    pub fn shrink(&mut self, f: &'a Func, tys: &[Ty], args: &mut [Value], steps: u64) -> Option<Box<Trap>> {
        let Outcome::Trapped(mut trap) = self.trial(f, args, steps) else { return None };
        let mut rounds = 0;
        let mut i = 0;
        while i < args.len() && rounds < SHRINK_ROUNDS {
            let before = args[i].clone();
            let better = smaller(&before).into_iter().find(|v| {
                rounds += 1;
                args[i] = v.clone();
                let same = self.sound(v, &tys[i]) && matches!(self.trial(f, args, steps), Outcome::Trapped(t) if t.at == trap.at);
                same
            });
            match better {
                Some(v) => {
                    args[i] = v;
                    // A smaller argument may let an earlier one shrink further.
                    i = 0;
                }
                None => {
                    args[i] = before;
                    i += 1;
                }
            }
        }
        if let Outcome::Trapped(t) = self.trial(f, args, steps) {
            trap = t;
        }
        Some(trap)
    }

    /// A made-up value, unless an invariant of its type is false. It holds no references.
    fn unbroken(&mut self, v: Value, ty: &Ty) -> Option<Value> {
        let p = self.keep(v);
        let holds = matches!(self.breaks(p.clone(), ty), Ok(None));
        let v = self.slots[p.slot].take();
        self.slots.truncate(p.slot);
        v.filter(|_| holds)
    }

    /// Whether a value is still one of its type: its invariants hold, and its arrays are whole.
    fn sound(&mut self, v: &Value, ty: &Ty) -> bool {
        let ty = crate::check::peel(ty);
        let Ty::Named(_, args) = ty else { return true };
        if args.is_empty() && matches!(v, Value::List(_)) {
            return true;
        }
        match v {
            Value::List(vs) if ty.is("array") && args[1] != Ty::Int(vs.len() as i128) => false,
            Value::Struct(_, vs) => {
                let fields = self.w.fields(ty).unwrap_or_default();
                vs.iter().zip(&fields).all(|(v, f)| self.sound(v, &f.1)) && self.unbroken(v.clone(), ty).is_some()
            }
            Value::Variant(_, i, vs) => {
                let parts = self.w.variants(ty).into_iter().find(|v| v.1 == *i as usize).map_or(vec![], |v| v.3);
                vs.iter().zip(&parts).all(|(v, t)| self.sound(v, t))
            }
            Value::List(vs) | Value::Buf(vs, _) => vs.iter().all(|v| self.sound(v, if ty.is("store") { &args[1] } else { &args[0] })),
            _ => true,
        }
    }
}

/// Simpler values of the same type, simplest first.
fn smaller(v: &Value) -> Vec<Value> {
    let in_place = |vs: &[Value], make: &dyn Fn(Vec<Value>) -> Value| -> Vec<Value> {
        let swap = |i: usize, v: Value| [&vs[..i], &[v], &vs[i + 1..]].concat();
        (0..vs.len()).flat_map(|i| smaller(&vs[i]).into_iter().map(move |v| (i, v))).map(|(i, v)| make(swap(i, v))).collect()
    };
    match v {
        Value::Int(n, k) => {
            let (_, lo, hi) = INTS[*k];
            // Halving the last step finds the edge of a range quickly.
            let nearer = (1..64).map(|k| n - n / (1 << k)).chain([n - n.signum()]);
            let mut out: Vec<i128> = [0, 1, -1].into_iter().chain(nearer).collect();
            out.dedup();
            out.retain(|m| (m.abs() < n.abs() || (*m == -n && *n < 0)) && *m >= lo && *m <= hi);
            out.into_iter().map(|m| Value::Int(m, *k)).collect()
        }
        Value::Float(x, k) if *x != 0.0 && *x != 1.0 => vec![Value::Float(0.0, *k), Value::Float(1.0, *k)],
        Value::Bool(true) => vec![Value::Bool(false)],
        Value::Str(s) => {
            let letters: Vec<char> = s.chars().collect();
            (0..letters.len()).map(|i| Value::Str([&letters[..i], &letters[i + 1..]].concat().into_iter().collect())).collect()
        }
        Value::List(vs) => {
            let without = (0..vs.len()).map(|i| Value::List([&vs[..i], &vs[i + 1..]].concat()));
            without.chain(in_place(vs, &|vs| Value::List(vs))).collect()
        }
        Value::Buf(vs, room) => {
            let shorter = vs.split_last().map(|(_, rest)| Value::Buf(rest.to_vec(), *room));
            shorter.into_iter().chain(in_place(vs, &|vs| Value::Buf(vs, *room))).collect()
        }
        Value::Struct(n, vs) => in_place(vs, &|vs| Value::Struct(n.clone(), vs)),
        Value::Variant(n, i, vs) => in_place(vs, &|vs| Value::Variant(n.clone(), *i, vs)),
        _ => vec![],
    }
}
