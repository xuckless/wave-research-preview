//! Moves, holds and linear exits. One walk in evaluation order over each body.
//!
//! Every way out of a scope runs that scope's deferred statements in simulation, on a copy of the state. Leaks, moved
//! values and held places are then found by the same checks as in ordinary code.

use crate::ast::{FnKind, Generic, Mode, Span, Wait};
use crate::diag::Diag;
use crate::hir::*;
use crate::types::{Class, Sig, Ty, World};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Field(usize),
    /// Any element: two indexes into one container are not told apart.
    Element,
}

#[derive(Clone, Debug, PartialEq)]
struct Place {
    local: usize,
    steps: Vec<Step>,
}

/// What a reference may point into.
#[derive(Clone, Debug, PartialEq)]
enum Root {
    Place(Place, bool),
    /// A value without a name, gone when its statement ends.
    Temporary(Span),
}

struct Hold {
    place: Place,
    mutable: bool,
    at: Span,
}

#[derive(Clone, Copy, PartialEq)]
enum Access {
    Read,
    Change,
    Move,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Normal,
    Error,
    /// The task was cancelled while it paused.
    Cancelled,
}

struct Scope {
    locals: Vec<usize>,
    defers: Vec<(bool, St)>,
    /// How many holds there were before whatever opened it. The later ones end with it.
    mark: usize,
}

struct Loop {
    /// Scopes outside the loop.
    depth: usize,
    entry: State,
    left: bool,
}

/// A function body, or a closure inside one.
struct Body {
    /// Scopes outside it.
    depth: usize,
    /// Locals below this belong to the function around a closure.
    first: usize,
    captures: Vec<(Mode, usize)>,
    used: Vec<usize>,
    loops: Vec<Loop>,
}

/// What a pause may turn into here.
#[derive(Clone, Copy, PartialEq)]
enum Ends {
    /// The end of the task.
    Task,
    /// Nothing: this closure was given to `drain`, which finishes what it began.
    Shielded,
    /// Nothing: this is a deferred statement.
    Cleanup,
}

/// What has happened by one point of the code.
#[derive(Clone)]
struct Now {
    /// Where each local was moved, if it was.
    moved: Vec<Option<Span>>,
    /// Where an `access fn` lent its place, if it did.
    yielded: Option<Span>,
}

/// `None` when this point is never reached.
type State = Option<Now>;

struct Walk<'a> {
    w: &'a World,
    generics: &'a [Generic],
    locals: &'a [Local],
    /// The function's signature; a test has none.
    sig: Option<&'a Sig>,
    def: String,
    changes: Option<&'a [(usize, Vec<usize>)]>,
    state: State,
    /// What each reference may point into.
    roots: Vec<Vec<Root>>,
    /// Whether each local was opened from a function that still has code to run when its block ends.
    pinned: Vec<bool>,
    holds: Vec<Hold>,
    scopes: Vec<Scope>,
    bodies: Vec<Body>,
    ends: Ends,
    /// Linear operands already evaluated and not yet handed over.
    pending: Vec<Span>,
    /// The fields that each type's invariants mention.
    guarded: &'a Guarded,
    /// The parts of `mut` parameters that the body changes.
    changed: Vec<(Place, Span)>,
    diags: Vec<Diag>,
}

type Guarded = HashMap<String, Vec<usize>>;

fn guarded(p: &Program) -> Guarded {
    let mut out = Guarded::new();
    for (name, _, e) in &p.invariants {
        let fields = out.entry(name.clone()).or_default();
        // Local 0 is the whole value, and its fields follow.
        e.walk(&mut |x| if let ExKind::Local(i) = x.kind { fields.push(i - 1) });
    }
    out
}

pub fn check(w: &World, p: &Program) -> Vec<Diag> {
    let mut out = Vec::new();
    let guarded = &guarded(p);
    for f in &p.fns {
        let mut walk = Walk { changes: f.changes.as_deref(), ..Walk::new(w, guarded, &f.name, &f.sig.generics, &f.locals, Some(&f.sig)) };
        walk.body(&f.body);
        if f.public && f.changes.is_none() {
            walk.unsaid(f);
        }
        out.extend(walk.diags);
        let alone = f.clauses().chain(f.examples.iter().map(|e| &e.value));
        out.extend(alone.flat_map(|e| Walk::new(w, guarded, &f.name, &f.sig.generics, &f.locals, None).alone(e)));
    }
    for (name, _, locals, body) in &p.tests {
        let mut walk = Walk::new(w, guarded, &format!("test \"{name}\""), &[], locals, None);
        walk.body(body);
        out.extend(walk.diags);
    }
    for (name, locals, e) in &p.consts {
        out.extend(Walk::new(w, guarded, name, &[], locals, None).alone(e));
    }
    for (name, locals, e) in &p.invariants {
        out.extend(Walk::new(w, guarded, name, &w.types[name].generics, locals, None).alone(e));
    }
    out
}

impl<'a> Walk<'a> {
    fn new(w: &'a World, guarded: &'a Guarded, def: &str, generics: &'a [Generic], locals: &'a [Local], sig: Option<&'a Sig>) -> Walk<'a> {
        Walk {
            w,
            guarded,
            generics,
            locals,
            sig,
            def: def.into(),
            changes: None,
            state: Some(Now { moved: vec![None; locals.len()], yielded: None }),
            roots: vec![Vec::new(); locals.len()],
            pinned: vec![false; locals.len()],
            holds: Vec::new(),
            scopes: vec![Scope { locals: (0..sig.map_or(0, |s| s.params.len())).collect(), defers: vec![], mark: 0 }],
            bodies: vec![Body { depth: 0, first: 0, captures: vec![], used: vec![], loops: vec![] }],
            ends: Ends::Task,
            pending: Vec::new(),
            changed: Vec::new(),
            diags: Vec::new(),
        }
    }

    fn body(&mut self, body: &Block) {
        let roots = self.block(body, self.lends());
        self.returned(&roots, body.end);
        self.has_yielded(false, body.end);
        self.exit(Exit::Normal, 0, &[], body.end);
    }

    fn kind(&self) -> FnKind {
        self.sig.map_or(FnKind::Plain, |s| s.kind)
    }

    /// An `access fn` lends its place exactly once, unless it returns `none`.
    fn has_yielded(&mut self, none: bool, at: Span) {
        if self.kind() != FnKind::Access || self.bodies.len() > 1 {
            return;
        }
        match (self.state.as_ref().map(|s| s.yielded), none) {
            (Some(None), false) => self.say("E0407", at, "an `access fn` may not end here without a `yield`".into(), vec![], None),
            (Some(Some(first)), true) => self.say("E0407", at, "`none` after a `yield`: the place was lent already".into(), vec![(first, "it is lent here".into())], None),
            _ => {}
        }
    }

    /// Nobody is left to take a failure once the caller's block has run.
    fn may_still(&mut self, what: &str, at: Span) {
        let yielded = self.state.as_ref().and_then(|s| s.yielded);
        if let (Some(first), 1) = (yielded, self.bodies.len()) {
            self.say("E0408", at, format!("an `access fn` may not {what} after its `yield`"), vec![(first, "the caller's block runs here".into())], Some("do this before the `yield`"));
        }
    }

    /// A task may be cancelled wherever it pauses, except in cleanup.
    fn paused(&mut self, at: Span) {
        self.may_still("pause", at);
        match self.ends {
            Ends::Task => self.exit(Exit::Cancelled, self.bodies.last().unwrap().depth, &[], at),
            Ends::Cleanup if self.kind() == FnKind::Iter && self.bodies.len() == 1 => {
                self.say("E0408", at, "a deferred statement of an `iter fn` may not pause, because it runs when the loop is left".into(), vec![], Some("do this before the last `yield`, or let the caller own what needs cleaning up"));
            }
            Ends::Shielded | Ends::Cleanup => {}
        }
    }

    /// Lists each part that a public function changes and no clause mentions.
    fn unsaid(&mut self, f: &Func) {
        let fields = |p: &Place| Place { local: p.local, steps: p.steps.iter().take_while(|s| matches!(s, Step::Field(_))).copied().collect() };
        let mut said = Vec::new();
        for c in f.clauses() {
            // `a.x` contains `a` as well, and says nothing about the rest of it.
            let mut inner: Vec<*const Ex> = Vec::new();
            c.walk(&mut |x| {
                if let ExKind::Field(base, _) | ExKind::Index(base, _) = &x.kind {
                    inner.push(&**base);
                }
                if !inner.contains(&(x as *const Ex)) || !matches!(x.kind, ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..)) {
                    said.extend(self.place(x).map(|p| fields(&p)));
                }
            });
        }
        let mut told: Vec<Place> = Vec::new();
        for (p, at) in std::mem::take(&mut self.changed) {
            let p = fields(&p);
            if said.iter().chain(&told).any(|q| overlap(q, &p)) {
                continue;
            }
            let name = self.path_text(&p);
            self.say("unsaid", at, format!("this changes `{name}`, and no clause of this public function mentions it"), vec![], None);
            told.push(p);
        }
    }

    fn path_text(&self, p: &Place) -> String {
        let (mut text, mut ty) = (self.name(p), self.locals[p.local].ty.clone());
        for s in &p.steps {
            let (Step::Field(i), Some(mut fields)) = (s, self.w.fields(crate::check::peel(&ty))) else { break };
            let (name, inner) = fields.swap_remove(*i);
            text = format!("{text}.{name}");
            ty = inner;
        }
        text
    }

    /// An expression outside a body only looks at its parameters, but may hold blocks with variables of its own.
    fn alone(mut self, e: &Ex) -> Vec<Diag> {
        self.value(e, false);
        self.diags
    }

    fn say(&mut self, code: &'static str, at: Span, message: String, because: Vec<(Span, String)>, fix: Option<&str>) {
        // A deferred statement is walked once per exit, and one mistake there is one message.
        if !self.diags.iter().any(|d| d.code == code && d.at == at) {
            let mut d = Diag { def: self.def.clone(), because, ..Diag::new(code, at, message) };
            fix.map(|note| d.hint(note));
            self.diags.push(d);
        }
    }

    fn class(&self, ty: &Ty) -> Class {
        self.w.class_in(ty, self.generics)
    }

    /// Whether dropping it is an error.
    fn must_end(&self, ty: &Ty) -> bool {
        self.class(ty) == Class::Linear || ty.runs_once()
    }

    /// Whether reading a value takes a copy, which holds nothing.
    fn copied(&self, ty: &Ty) -> bool {
        self.class(ty) == Class::Copy && !self.w.holds_array(ty)
    }

    fn lends(&self) -> bool {
        self.sig.is_some_and(|s| s.kind == FnKind::Plain && s.lends.is_some()) && self.bodies.len() == 1
    }

    fn name(&self, p: &Place) -> String {
        self.locals[p.local].name.clone()
    }

    // ---- places

    fn place(&self, e: &Ex) -> Option<Place> {
        let (base, step) = match &e.kind {
            ExKind::Local(i) => return Some(Place { local: *i, steps: vec![] }),
            ExKind::Field(base, i) => (base, Step::Field(*i)),
            ExKind::Index(base, _) => (base, Step::Element),
            _ => return None,
        };
        let mut p = self.place(base)?;
        p.steps.push(step);
        Some(p)
    }

    /// Evaluates the indexes inside a place, without touching the place.
    fn operands(&mut self, e: &Ex) {
        match &e.kind {
            ExKind::Field(base, _) => self.operands(base),
            ExKind::Index(base, key) => {
                self.operands(base);
                self.value(key, false);
            }
            _ => {}
        }
    }

    fn touch(&mut self, p: &Place, access: Access, at: Span) {
        let name = self.name(p);
        let body = self.bodies.last_mut().unwrap();
        if p.local < body.first {
            body.used.push(p.local);
            let listed = body.captures.iter().any(|(m, i)| *i == p.local && *m == Mode::Mut);
            if access == Access::Move || (access == Access::Change && !listed) {
                let fix = format!("list it: `fn[mut {name}](…)`");
                let (what, fix) = if access == Access::Move { ("moves", None) } else { ("changes", Some(fix.as_str())) };
                self.say("E0206", at, format!("this closure {what} `{name}`, which belongs to the function around it"), vec![], fix);
            }
        }
        // Lending a place as `mut` counts as changing it, so nothing gets past through a reference.
        let is_param = self.sig.is_some_and(|s| s.params.get(p.local).is_some_and(|q| q.1 == Mode::Mut));
        if access == Access::Change && is_param {
            self.changed.push((p.clone(), at));
        }
        if let (Some(listed), Access::Change, true) = (self.changes, access, is_param) {
            let covers = |fields: &[usize]| fields.len() <= p.steps.len() && fields.iter().zip(&p.steps).all(|(f, s)| *s == Step::Field(*f));
            if !listed.iter().any(|(i, fields)| *i == p.local && covers(fields)) {
                self.say("E0605", at, format!("this changes a part of `{name}` that `changes` does not list"), vec![], Some("list it, or leave it alone"));
            }
        }
        let Some(state) = &self.state else { return };
        if let Some(moved) = state.moved[p.local] {
            self.say("E0214", at, format!("`{name}` was moved away"), vec![(moved, "it is moved here".into())], Some("use it before the move, or move a `copy` of it"));
            return;
        }
        // What a closure does with a variable from outside is reported once, where the closure stands.
        let body = self.bodies.last().unwrap();
        let outside = if p.local < body.first { self.scopes[body.depth].mark } else { 0 };
        let hit = self.holds[outside..].iter().find(|h| (h.mutable || access != Access::Read) && overlap(&h.place, p)).map(|h| (h.at, h.mutable));
        if let Some((held, mutable)) = hit {
            let what = match access {
                Access::Read => "read",
                Access::Change => "changed",
                Access::Move => "moved",
            };
            let why = if mutable { "lent out here as `mut`" } else { "lent out here, to be read" };
            self.say("E0312", at, format!("`{name}` is held, so it cannot be {what} here"), vec![(held, why.into())], None);
        }
        if access == Access::Move {
            self.state.as_mut().unwrap().moved[p.local] = Some(at);
        }
    }

    fn hold(&mut self, roots: &[Root], at: Span) {
        for r in roots {
            if let Root::Place(place, mutable) = r {
                self.holds.push(Hold { place: place.clone(), mutable: *mutable, at });
            }
        }
    }

    /// Evaluates `e` as something lent, and returns what it points into.
    fn lent(&mut self, e: &Ex, mutable: bool) -> Vec<Root> {
        match self.place(e) {
            Some(p) => {
                self.operands(e);
                self.touch(&p, if mutable { Access::Change } else { Access::Read }, e.at);
                vec![Root::Place(p, mutable)]
            }
            None => self.value(e, true),
        }
    }

    /// Adds the temporary that `e` itself makes. Literals and constants live forever, copies have no owner, and what is
    /// made of other expressions has the temporaries of those.
    fn unnamed(&mut self, e: &Ex, roots: Vec<Root>) -> Vec<Root> {
        let class = self.class(&e.ty);
        let owned = class != Class::View && !self.copied(&e.ty) && e.lends(self.w).is_none();
        let forever = matches!(e.kind, ExKind::Str(_) | ExKind::Const(_) | ExKind::Bad | ExKind::NoRef | ExKind::SomeRef(_) | ExKind::MutRef(_));
        let made_of_others = matches!(e.kind, ExKind::Field(..) | ExKind::Index(..) | ExKind::Block(_) | ExKind::If(..) | ExKind::With { .. } | ExKind::Match { .. } | ExKind::CatchBlock(..));
        if !owned || forever || made_of_others || !roots.is_empty() {
            return roots;
        }
        if class == Class::Linear {
            self.leak(e.at, "this value", "", vec![]);
        }
        vec![Root::Temporary(e.at)]
    }

    fn leak(&mut self, at: Span, what: &str, when: &str, because: Vec<(Span, String)>) {
        // A variable that nobody uses up is one mistake, however many ways out there are.
        if !because.is_empty() && self.diags.iter().any(|d| d.code == "E0402" && d.because == because) {
            return;
        }
        self.say("E0402", at, format!("{what} must be used up on every path{when}, and this one drops it"), because, Some("hand it to the function that ends it, or `defer` that call"));
    }

    // ---- expressions

    /// Walks `e` in evaluation order. When its value is a reference, or `lend` asks for one, returns what it points into.
    fn value(&mut self, e: &Ex, lend: bool) -> Vec<Root> {
        let reference = lend || self.class(&e.ty) == Class::View;
        if let Some(p) = self.place(e) {
            self.operands(e);
            self.touch(&p, Access::Read, e.at);
            return if reference { vec![Root::Place(p, false)] } else { vec![] };
        }
        let roots = self.parts(e, lend, reference);
        if lend { self.unnamed(e, roots) } else { roots }
    }

    fn parts(&mut self, e: &Ex, lend: bool, reference: bool) -> Vec<Root> {
        match &e.kind {
            ExKind::Bad | ExKind::Unit | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef => vec![],
            ExKind::Local(_) => unreachable!("a local is a place"),
            ExKind::Field(base, _) => self.value(base, lend),
            ExKind::Index(base, key) => {
                let roots = self.value(base, reference);
                let roots = if reference { self.unnamed(base, roots) } else { roots };
                self.value(key, false);
                if reference { roots } else { vec![] }
            }
            ExKind::Neg(a) | ExKind::Not(a) | ExKind::BitNot(a) | ExKind::Convert(a) | ExKind::Truncate(a) | ExKind::Box(a) | ExKind::Dyn(a) | ExKind::Copy(a) => {
                self.value(a, false);
                vec![]
            }
            // Worked out on entry, when every parameter is still there.
            ExKind::Old(a) => {
                let now = self.state.replace(Now { moved: vec![None; self.locals.len()], yielded: None });
                self.value(a, false);
                self.state = now;
                vec![]
            }
            ExKind::Join(parts) => {
                parts.iter().for_each(|p| drop(self.value(p, false)));
                vec![]
            }
            ExKind::Struct(parts) | ExKind::Variant(_, parts) | ExKind::Array(parts) => {
                let pending = self.pending.len();
                for p in parts {
                    self.value(p, false);
                    if self.must_end(&p.ty) {
                        self.pending.push(p.at);
                    }
                }
                self.pending.truncate(pending);
                vec![]
            }
            ExKind::Move(a) => {
                if let Some(p) = self.place(a) {
                    self.touch(&p, Access::Move, e.at);
                    // A closure takes along what it captured.
                    if self.class(&e.ty) == Class::View {
                        return vec![Root::Place(p, false)];
                    }
                }
                vec![]
            }
            ExKind::SomeRef(a) => {
                let mutable = self.sig.is_some_and(|s| matches!(s.lends, Some((true, _))));
                self.lent(a, mutable)
            }
            ExKind::MutRef(a) => self.lent(a, true),
            ExKind::Binary(op, a, b) if matches!(op, crate::ast::BinOp::And | crate::ast::BinOp::Or) => {
                self.value(a, false);
                let skipped = self.state.clone();
                self.value(b, false);
                self.join(skipped, b.at);
                vec![]
            }
            ExKind::Binary(_, a, b) | ExKind::Range(a, b) => {
                let mark = self.holds.len();
                let roots = self.value(a, !self.copied(&a.ty));
                self.hold(&roots, a.at);
                self.value(b, false);
                self.holds.truncate(mark);
                vec![]
            }
            ExKind::Call { callee, args, wait, .. } => {
                let roots = self.call(callee, args, e.at);
                if *wait != Wait::No && !self.drains(callee) {
                    self.paused(e.at);
                }
                // A small value is read out at once, so nothing is left to hold.
                if reference || self.class(&e.ty) != Class::Copy { roots } else { vec![] }
            }
            ExKind::Try(call) => {
                let roots = self.value(call, lend);
                self.may_still("fail", e.at);
                // A pause has left here already, in the same state.
                if self.ends != Ends::Task || !matches!(call.kind, ExKind::Call { wait: Wait::Inside | Wait::Boxed, .. }) {
                    self.exit(Exit::Error, self.bodies.last().unwrap().depth, &[], e.at);
                }
                roots
            }
            ExKind::CatchResult(call) => {
                self.value(call, false);
                vec![]
            }
            ExKind::CatchBlock(call, name, body) => {
                let mut roots = self.value(call, lend);
                let done = self.state.clone();
                self.scopes.push(Scope { locals: vec![*name], defers: vec![], mark: self.holds.len() });
                self.live(*name);
                roots.extend(self.block(body, lend));
                self.close(body.end, &roots);
                self.join(done, body.end);
                roots
            }
            ExKind::Block(b) => self.block(b, lend),
            ExKind::Quant { bind, range, body, .. } => {
                self.value(range, false);
                self.repeat(self.holds.len(), &[*bind], &[], body);
                vec![]
            }
            ExKind::If(cond, then, other) => {
                self.value(cond, false);
                let before = self.state.clone();
                let mut roots = self.block(then, lend);
                let after = std::mem::replace(&mut self.state, before);
                if let Some(o) = other {
                    roots.extend(self.value(o, lend));
                }
                self.join(after, e.at);
                roots
            }
            ExKind::With { binds, value, body, other } => {
                let mark = self.holds.len();
                let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
                let held = self.lent(value, mutable);
                let before = self.state.clone();
                self.hold(&held, value.at);
                self.scopes.push(Scope { locals: binds.clone(), defers: vec![], mark });
                self.bind(binds, &held);
                binds.iter().for_each(|b| self.pinned[*b] = value.opens().is_some());
                let mut roots = self.block(body, lend);
                roots = self.close(body.end, &roots);
                self.holds.truncate(mark);
                // The `else` block runs with no hold.
                if let Some(o) = other {
                    let after = std::mem::replace(&mut self.state, before);
                    roots.extend(self.block(o, lend));
                    self.join(after, e.at);
                }
                roots
            }
            ExKind::Match { mode, value, arms } => {
                let mark = self.holds.len();
                let held = match mode {
                    Mode::Move => self.value(value, false),
                    _ if self.copied(&value.ty) && *mode == Mode::Read => self.value(value, false),
                    _ => self.lent(value, *mode == Mode::Mut),
                };
                self.hold(&held, value.at);
                let before = self.state.clone();
                let mut after: State = None;
                let mut roots = Vec::new();
                for arm in arms {
                    self.state = before.clone();
                    let mut binds = Vec::new();
                    arm.patterns.iter().for_each(|p| self.pattern(p, &value.ty, *mode, arm.body.at, &mut binds));
                    self.scopes.push(Scope { locals: binds.clone(), defers: vec![], mark });
                    self.bind(&binds, &held);
                    let found = self.value(&arm.body, lend);
                    roots.extend(self.close(arm.body.at, &found));
                    self.join(after, arm.body.at);
                    after = self.state.take();
                }
                self.state = after;
                self.holds.truncate(mark);
                roots
            }
            ExKind::Closure { captures, params, locals: (first, _), body } => {
                let before = self.state.clone();
                // Leaving the closure loses nothing that waits outside it.
                let pending = std::mem::take(&mut self.pending);
                self.bodies.push(Body { depth: self.scopes.len(), first: *first, captures: captures.clone(), used: vec![], loops: vec![] });
                self.scopes.push(Scope { locals: params.clone(), defers: vec![], mark: self.holds.len() });
                params.iter().for_each(|p| self.live(*p));
                self.block(body, false);
                self.close(body.end, &[]);
                let done = self.bodies.pop().unwrap();
                self.pending = pending;
                self.state = before;
                let mut used = done.used;
                used.extend(captures.iter().filter(|c| c.0 != Mode::Move).map(|c| c.1));
                used.sort();
                used.dedup();
                // A closure within a closure uses what is outside both.
                let around = self.bodies.last_mut().unwrap();
                around.used.extend(used.iter().filter(|i| **i < around.first));
                for (_, local) in captures.iter().filter(|c| c.0 == Mode::Move) {
                    self.touch(&Place { local: *local, steps: vec![] }, Access::Move, e.at);
                }
                used.into_iter().map(|local| {
                    let mutable = captures.contains(&(Mode::Mut, local));
                    let place = Place { local, steps: vec![] };
                    let before = self.diags.len();
                    self.touch(&place, if mutable { Access::Change } else { Access::Read }, e.at);
                    if let Some(d) = self.diags[before..].iter_mut().find(|d| d.code == "E0312") {
                        d.hint("a closure holds what it uses for the whole call; do both in one closure, or give each a variable of its own");
                    }
                    Root::Place(place, mutable)
                }).collect()
            }
            ExKind::Return(v) => {
                let lends = self.lends();
                let roots = v.as_ref().map_or_else(Vec::new, |v| self.value(v, lends));
                self.returned(&roots, e.at);
                self.has_yielded(v.as_ref().is_some_and(|v| matches!(v.kind, ExKind::NoRef)), e.at);
                self.exit(Exit::Normal, self.bodies.last().unwrap().depth, &roots, e.at);
                self.state = None;
                vec![]
            }
            ExKind::Fail(v) => {
                self.value(v, false);
                self.may_still("fail", e.at);
                self.exit(Exit::Error, self.bodies.last().unwrap().depth, &[], e.at);
                self.state = None;
                vec![]
            }
            ExKind::Break | ExKind::Continue => {
                if let Some(l) = self.bodies.last().unwrap().loops.last() {
                    let (depth, entry) = (l.depth, l.entry.clone());
                    self.exit(Exit::Normal, depth, &[], e.at);
                    self.same_as_entry(&entry, depth, e.at);
                    if matches!(e.kind, ExKind::Break) && self.state.is_some() {
                        self.bodies.last_mut().unwrap().loops.last_mut().unwrap().left = true;
                    }
                }
                self.state = None;
                vec![]
            }
        }
    }

    fn drains(&self, callee: &Callee) -> bool {
        matches!(callee, Callee::Fn(module, name, _) if name == "drain" && self.w.modules.contains(module))
    }

    /// Value operands first, left to right. Then places are resolved and held, left to right. Then the call runs.
    fn call(&mut self, callee: &Callee, args: &[(Mode, Ex)], at: Span) -> Vec<Root> {
        let (mark, pending) = (self.holds.len(), self.pending.len());
        let mut roots: Vec<Vec<Root>> = Vec::new();
        let waits = |cx: &Self, mode: Mode, e: &Ex| match mode {
            Mode::Read => cx.place(e).filter(|_| !cx.copied(&e.ty)),
            Mode::Mut => cx.place(e),
            Mode::Move => None,
        };
        for (mode, e) in args {
            roots.push(if waits(self, *mode, e).is_some() {
                self.operands(e);
                vec![]
            } else if *mode == Mode::Move {
                let changes = matches!(&e.ty, Ty::Fn(f) if f.mode == Mode::Mut && !f.pointer);
                let found = if changes { self.lent(e, true) } else { self.value(e, false) };
                self.hold(&found, e.at);
                if self.must_end(&e.ty) {
                    self.pending.push(e.at);
                }
                vec![]
            } else {
                let outer = self.ends;
                if outer == Ends::Task && self.drains(callee) {
                    self.ends = Ends::Shielded;
                }
                let found = self.value(e, !self.copied(&e.ty));
                self.ends = outer;
                self.hold(&found, e.at);
                found
            });
        }
        if let Callee::Value(f) = callee {
            match (self.place(f), &f.ty) {
                // Running it changes what it captured, so it runs once at a time.
                (Some(p), Ty::Fn(ty)) if ty.mode == Mode::Mut => self.touch(&p, Access::Change, f.at),
                _ => drop(self.value(f, false)),
            }
        }
        for (i, (mode, e)) in args.iter().enumerate() {
            if let Some(p) = waits(self, *mode, e) {
                let mutable = *mode == Mode::Mut;
                self.touch(&p, if mutable { Access::Change } else { Access::Read }, e.at);
                roots[i] = vec![Root::Place(p, mutable)];
                self.hold(&roots[i].clone(), at);
            }
        }
        self.holds.truncate(mark);
        self.pending.truncate(pending);
        match callee {
            Callee::Fn(_, _, sig) | Callee::Method(_, _, sig) => {
                // The body of an `access fn` or `iter fn` is still running, with all its arguments, each in its own mode.
                if sig.kind != FnKind::Plain {
                    return roots.concat();
                }
                // A plain call is over: what is left is its result, which holds in the result's own mode.
                let changes = matches!(sig.lends, Some((true, _)));
                let held = |r: Root| match r {
                    Root::Place(p, mutable) => Root::Place(p, mutable && changes),
                    Root::Temporary(at) => Root::Temporary(at),
                };
                sig.params.iter().zip(roots).filter(|(p, _)| sig.from.contains(&p.0)).flat_map(|(_, r)| r).map(held).collect()
            }
            Callee::Value(_) => vec![],
        }
    }

    /// A pattern that takes a value apart must keep the linear pieces.
    fn pattern(&mut self, p: &Pat, ty: &Ty, mode: Mode, at: Span, binds: &mut Vec<usize>) {
        match p {
            Pat::Bind(i) if !binds.contains(i) => binds.push(*i),
            Pat::Any if mode == Mode::Move && self.class(ty) == Class::Linear => self.leak(at, "the part matched by `_`", "", vec![]),
            Pat::Variant(owner, i, parts) => {
                let tys = self.w.variants(crate::check::peel(ty)).into_iter().find(|v| v.0 == *owner && v.1 == *i).map_or(vec![], |v| v.3);
                parts.iter().zip(&tys).for_each(|(p, t)| self.pattern(p, t, mode, at, binds));
            }
            Pat::Any | Pat::Bind(_) | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => {}
        }
    }

    // ---- statements

    fn stmt(&mut self, s: &St) {
        match &s.kind {
            StKind::Let(i, e) => {
                let reference = matches!(self.locals[*i].origin, Origin::Ref { .. });
                let roots = self.value(e, reference);
                if let Some(Root::Temporary(at)) = roots.iter().find(|r| matches!(r, Root::Temporary(_))) {
                    self.say("E0303", e.at, "this refers into a value that ends with the statement".into(), vec![(*at, "the value without a name".into())], Some("give that value a name with `let` first"));
                }
                self.hold(&roots, e.at);
                self.scopes.last_mut().unwrap().locals.push(*i);
                self.bind(&[*i], &roots);
            }
            StKind::Destructure(names, e) => {
                self.value(e, false);
                self.scopes.last_mut().unwrap().locals.extend(names);
                self.bind(names, &[]);
            }
            StKind::Assign(op, place, value) => {
                self.operands(place);
                let mark = self.holds.len();
                let lent = if self.place(place).is_none() { self.value(place, true) } else { vec![] };
                self.hold(&lent, place.at);
                self.value(value, false);
                self.holds.truncate(mark);
                let Some(p) = self.place(place) else { return };
                let class = self.class(&place.ty);
                let gone = self.state.as_ref().is_some_and(|st| st.moved[p.local].is_some());
                if class == Class::Linear && !gone && op.is_none() {
                    self.say("E0403", s.at, format!("assigning here would drop the `{}` that is still there", place.ty), vec![], Some("use up the old value first, or swap it out with `replace`"));
                }
                // A moved variable comes back to life when all of it is assigned.
                if gone && p.steps.is_empty() && op.is_none() {
                    self.live(p.local);
                }
                self.touch(&p, Access::Change, place.at);
            }
            StKind::Do(e) => {
                self.value(e, false);
            }
            StKind::Discard(e) => {
                self.value(e, false);
                if self.class(&e.ty) == Class::Linear && e.lends(self.w).is_none() {
                    self.leak(e.at, "this result", "", vec![]);
                }
            }
            StKind::Yield(e) => self.yielded(e, s.at),
            StKind::Defer { on_error, stmt } => self.scopes.last_mut().unwrap().defers.push((*on_error, (**stmt).clone())),
            StKind::Assert(e) => drop(self.value(e, false)),
            StKind::For { binds, seq, body } => {
                let mark = self.holds.len();
                let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
                let roots = if seq.ty.is("range") { self.value(seq, false) } else { self.lent(seq, mutable) };
                self.hold(&roots, seq.at);
                // The `defer`s of an iterator may still change what it was given as `mut`.
                let changes = seq.opens().is_some_and(|s| s.params.iter().any(|p| p.1 == Mode::Mut));
                binds.iter().for_each(|b| self.pinned[*b] = changes);
                let made = seq.opens().filter(|s| s.from.is_empty()).map(|_| Root::Temporary(seq.at));
                self.repeat(mark, binds, &roots.into_iter().chain(made).collect::<Vec<_>>(), body);
                self.holds.truncate(mark);
            }
            StKind::While(cond, body) => {
                self.value(cond, false);
                let left = self.repeat(self.holds.len(), &[], &[], body);
                if matches!(cond.kind, ExKind::Bool(true)) && !left {
                    self.state = None;
                }
            }
        }
    }

    /// The caller's block runs here, with what `e` lends.
    fn yielded(&mut self, e: &Ex, at: Span) {
        if self.sig.is_some_and(|s| s.from.is_empty()) {
            self.value(e, false);
        } else {
            let roots = self.lent(e, false);
            self.rooted(&roots, e.at, true);
        }
        if self.kind() == FnKind::Iter {
            // The loop may end here.
            return self.exit(Exit::Normal, 0, &[], at);
        }
        let Some(now) = &mut self.state else { return };
        if let Some(first) = now.yielded.replace(at) {
            self.say("E0407", at, "an `access fn` lends its place once, and this is the second time".into(), vec![(first, "the first".into())], Some("an `iter fn` may `yield` many times"));
        }
    }

    /// Walks a loop body once. That is enough, because it must leave every outer variable as it found it.
    /// `mark` counts the holds from before the loop.
    fn repeat(&mut self, mark: usize, binds: &[usize], roots: &[Root], body: &Block) -> bool {
        let entry = self.state.clone();
        let depth = self.scopes.len();
        self.bodies.last_mut().unwrap().loops.push(Loop { depth, entry: entry.clone(), left: false });
        self.scopes.push(Scope { locals: binds.to_vec(), defers: vec![], mark });
        self.bind(binds, roots);
        self.block(body, false);
        self.close(body.end, &[]);
        self.same_as_entry(&entry, depth, body.end);
        self.state = entry;
        self.bodies.last_mut().unwrap().loops.pop().unwrap().left
    }

    fn block(&mut self, b: &Block, lend: bool) -> Vec<Root> {
        let mark = self.holds.len();
        self.scopes.push(Scope { locals: vec![], defers: vec![], mark });
        b.stmts.iter().for_each(|s| self.stmt(s));
        let roots = b.value.as_ref().map_or_else(Vec::new, |v| self.value(v, lend));
        let roots = self.close(b.end, &roots);
        self.holds.truncate(mark);
        roots
    }

    // ---- scopes and exits

    fn live(&mut self, i: usize) {
        if let Some(s) = &mut self.state {
            s.moved[i] = None;
        }
    }

    fn bind(&mut self, names: &[usize], roots: &[Root]) {
        for i in names {
            self.live(*i);
            self.roots[*i] = roots.to_vec();
        }
    }

    /// Ends the innermost scope. A reference that leaves it stands for its own roots from here on.
    fn close(&mut self, at: Span, leaving: &[Root]) -> Vec<Root> {
        self.unwind(Exit::Normal, self.scopes.len() - 1, leaving, at);
        let ended = self.scopes.pop().unwrap().locals;
        let mut out = Vec::new();
        for root in leaving {
            match root {
                Root::Place(p, mutable) if ended.contains(&p.local) => {
                    // What the name stands for has no fields of its own to check any more.
                    self.unguarded(p, *mutable, at);
                    self.unpinned(p, at);
                    if self.locals[p.local].origin.owns() && self.class(&self.locals[p.local].ty) != Class::View {
                        self.outlives(p, at);
                    }
                    out.extend(self.roots[p.local].clone());
                }
                Root::Place(..) | Root::Temporary(_) => out.push(root.clone()),
            }
        }
        out
    }

    fn outlives(&mut self, p: &Place, at: Span) {
        let (name, born) = (self.name(p), self.locals[p.local].at);
        self.say("E0304", at, format!("this refers into `{name}`, which ends here"), vec![(born, format!("`{name}` is declared here"))], Some("return an owned value, or declare the variable further out"));
    }

    /// What an `access fn` lends ends before the rest of its body runs.
    fn unpinned(&mut self, p: &Place, at: Span) {
        if self.pinned[p.local] {
            let (name, born) = (self.name(p), self.locals[p.local].at);
            self.say("E0307", at, format!("this refers into `{name}`, and may not leave the block that opened it"), vec![(born, "opened here, by a function that still runs when the block ends".into())], Some("take out a `copy`"));
        }
    }

    /// A returned reference may point only into the parameters named in `from`.
    fn returned(&mut self, roots: &[Root], at: Span) {
        self.rooted(roots, at, false);
    }

    /// The same for a `yield`, which stays inside every block that is open here.
    fn rooted(&mut self, roots: &[Root], at: Span, stays: bool) {
        let mut todo = roots.to_vec();
        let mut seen = Vec::new();
        while let Some(root) = todo.pop() {
            if seen.contains(&root) {
                continue;
            }
            seen.push(root.clone());
            let p = match root {
                Root::Temporary(born) => {
                    let own = self.sig.filter(|s| matches!(s.lends, Some((false, true)))).map(|s| format!("`{0}?` only lends; return `option[{0}]` to give a value away", s.ret));
                    self.say("E0303", at, "this refers into a value that ends with the statement".into(), vec![(born, "the value without a name".into())], own.as_deref());
                    continue;
                }
                Root::Place(p, mutable) => {
                    self.unguarded(&p, mutable, at);
                    if !stays {
                        self.unpinned(&p, at);
                    }
                    p
                }
            };
            let Some(sig) = self.sig else { continue };
            if let Some((name, mode, _)) = sig.params.get(p.local) {
                if *mode == Mode::Move {
                    self.outlives(&p, at);
                } else if !sig.from.contains(name) {
                    let fix = format!("add `{name}` to its `from`");
                    self.say("E0306", at, format!("this refers into `{name}`, which `from` does not name"), vec![], Some(&fix));
                }
            } else if self.locals[p.local].origin.owns() && self.class(&self.locals[p.local].ty) != Class::View {
                self.outlives(&p, at);
            } else {
                todo.extend(self.roots[p.local].clone());
            }
        }
    }

    /// A caller that could change this field would leave the invariant unchecked.
    fn unguarded(&mut self, p: &Place, mutable: bool, at: Span) {
        if !(mutable && self.lends() && self.sig.is_some_and(|s| matches!(s.lends, Some((true, _))))) {
            return;
        }
        let mut ty = self.locals[p.local].ty.clone();
        for step in &p.steps {
            let Ty::Named(name, args) = crate::check::peel(&ty).clone() else { return };
            ty = match step {
                Step::Element => args.last().cloned().unwrap_or(Ty::Never),
                Step::Field(i) => {
                    let field = self.w.fields(crate::check::peel(&ty)).unwrap().swap_remove(*i);
                    if self.guarded.get(&name).is_some_and(|g| g.contains(i)) {
                        self.say("E0606", at, format!("an invariant of `{name}` mentions `{}`, so a plain function cannot lend it as `mut`", field.0), vec![], Some("make it an `access fn`: the invariant is checked when the caller's block ends"));
                    }
                    field.1
                }
            };
        }
    }

    /// Simulates leaving every scope from `depth` inwards, then carries on as if it had not happened.
    fn exit(&mut self, how: Exit, depth: usize, leaving: &[Root], at: Span) {
        let state = self.state.clone();
        self.unwind(how, depth, leaving, at);
        self.state = state;
    }

    /// Ends every scope from `depth` inwards, with `leaving` still held.
    fn unwind(&mut self, how: Exit, depth: usize, leaving: &[Root], at: Span) {
        if self.state.is_none() {
            return;
        }
        if let Some(lost) = self.pending.last().copied().filter(|_| how != Exit::Normal || depth + 1 < self.scopes.len()) {
            self.say("E0405", at, "leaving here would lose a value that is already on its way into this call".into(), vec![(lost, "that value".into())], Some("do this step first, in its own `let`"));
        }
        let mut leaving = leaving.to_vec();
        for i in (depth..self.scopes.len()).rev() {
            // The scope inside this one is over, with its holds. What leaves it refers to what its names stood for.
            let over = self.scopes.get(i + 1).map(|s| (s.mark, s.locals.clone()));
            let until = over.as_ref().map_or(self.holds.len(), |o| o.0);
            let ended = over.map_or(vec![], |o| o.1);
            leaving = leaving.into_iter().flat_map(|r| match r {
                Root::Place(p, _) if ended.contains(&p.local) => self.roots[p.local].clone(),
                r => vec![r],
            }).collect();
            let inside = self.holds.split_off(until);
            self.hold(&leaving, at);
            let defers = std::mem::take(&mut self.scopes[i].defers);
            for (on_error, stmt) in defers.iter().rev() {
                if *on_error && (how == Exit::Normal || self.disarmed(stmt)) {
                    continue;
                }
                let outer = std::mem::replace(&mut self.ends, Ends::Cleanup);
                self.stmt(stmt);
                self.ends = outer;
            }
            self.scopes[i].defers = defers;
            for l in self.scopes[i].locals.clone() {
                let local = &self.locals[l];
                let live = self.state.as_ref().is_some_and(|s| s.moved[l].is_none());
                if live && local.origin.owns() && self.must_end(&local.ty) {
                    let (name, born) = (local.name.clone(), local.at);
                    let lost = if how == Exit::Cancelled { ", also when the task is cancelled here" } else { "" };
                    self.leak(at, &format!("`{name}`"), lost, vec![(born, format!("`{name}` is declared here"))]);
                }
            }
            self.holds.truncate(until);
            self.holds.extend(inside);
        }
    }

    /// Moving a value that an `errdefer` would use up switches that `errdefer` off.
    fn disarmed(&self, s: &St) -> bool {
        let outside = |i: &usize| self.scopes.iter().any(|s| s.locals.contains(i));
        self.state.as_ref().is_some_and(|now| s.takes().iter().any(|i| outside(i) && now.moved[*i].is_some()))
    }

    /// Two paths meet. Each variable must be moved on both or on neither, so no hidden flag is needed.
    fn join(&mut self, other: State, at: Span) {
        let (Some(a), Some(b)) = (&self.state, &other) else {
            self.state = self.state.take().or(other);
            return;
        };
        let once = (a.yielded.is_some() != b.yielded.is_some()).then(|| a.yielded.or(b.yielded)).flatten();
        let (a, b) = (&a.moved, &b.moved);
        let differ = self.scopes.iter().flat_map(|s| &s.locals).filter(|i| a[**i].is_some() != b[**i].is_some()).map(|i| (*i, a[*i].or(b[*i]).unwrap())).collect::<Vec<_>>();
        for (i, moved) in differ {
            let name = self.locals[i].name.clone();
            self.say("E0207", at, format!("`{name}` is moved on one path to here and not on the other"), vec![(moved, "it is moved here".into())], Some("move it on both paths, or on neither: `_ = move x` lets go of it, and `copy x` leaves it here"));
            self.state.as_mut().unwrap().moved[i] = Some(moved);
        }
        if let Some(yielded) = once {
            self.say("E0407", at, "one path to here has a `yield` and the other has none".into(), vec![(yielded, "the `yield`".into())], Some("`yield` on both paths, or end the other with `return none`"));
            self.state.as_mut().unwrap().yielded = once;
        }
    }

    fn same_as_entry(&mut self, entry: &State, depth: usize, at: Span) {
        let (Some(now), Some(then)) = (&self.state, entry) else { return };
        if let (Some(yielded), None) = (now.yielded, then.yielded) {
            return self.say("E0407", at, "the next round of this loop would `yield` again".into(), vec![(yielded, "the `yield`".into())], Some("find the place in the loop, and `yield` it after"));
        }
        let (now, then) = (&now.moved, &then.moved);
        let changed = self.scopes[..depth].iter().flat_map(|s| &s.locals).find(|i| now[**i].is_some() != then[**i].is_some()).copied();
        if let Some(i) = changed {
            let (name, moved) = (self.locals[i].name.clone(), now[i].or(then[i]).unwrap());
            self.say("E0208", at, format!("`{name}` is moved in one round of this loop, so the next round would not have it"), vec![(moved, "it is moved here".into())], Some("move a `copy`, or leave the loop right after the move"));
        }
    }
}

impl Origin {
    fn owns(&self) -> bool {
        matches!(self, Origin::Owned { .. })
    }
}

/// Distinct fields are apart; everything else that shares a beginning may be the same memory.
fn overlap(a: &Place, b: &Place) -> bool {
    a.local == b.local && a.steps.iter().zip(&b.steps).all(|(x, y)| x == y)
}
