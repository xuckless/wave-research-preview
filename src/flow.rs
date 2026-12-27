//! Moves, holds and linear exits. One walk in evaluation order over each body.
//!
//! Every way out of a scope runs that scope's deferred statements in simulation, on a copy of the state. Leaks, moved
//! values and held places are then found by the same checks as in ordinary code.

use crate::ast::{FnKind, Generic, Mode, Span, Wait};
use crate::diag::Diag;
use crate::hir::*;
use crate::types::{Class, Sig, Ty, World};
use std::collections::{HashMap, HashSet};
use std::ops::Range;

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

#[derive(Clone, PartialEq)]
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
    /// Set for the scope just around the block of a nursery, which ends when its tasks have.
    nursery: Option<Open>,
}

/// A nursery whose tasks may be running.
struct Open {
    name: usize,
    /// Whether it can fail, and so cancel its own block.
    fails: bool,
    /// How things stood outside it each time it may have failed.
    failed: Vec<State>,
    /// How many operands were waiting before it was opened. It does not lose those by failing.
    pending: usize,
}

struct Loop {
    /// Scopes outside the loop.
    depth: usize,
    entry: State,
    left: bool,
}

/// What runs a body, and so what it may do to locals from outside.
#[derive(Clone, Copy, PartialEq)]
enum Runs {
    /// Whoever calls it. It changes what it lists.
    Called,
    /// The items of a `par for`, several at the same time.
    Items,
}

/// A function body, or a closure inside one.
struct Body {
    runs: Runs,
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

/// What a task has captured, until its nursery ends.
#[derive(Clone, PartialEq)]
struct Captured {
    nursery: usize,
    hold: Hold,
}

/// What has happened by one point of the code.
#[derive(Clone)]
struct Now {
    /// Where each local was moved, if it was.
    moved: Vec<Option<Span>>,
    /// Where an `access fn` lent its place, if it did.
    yielded: Option<Span>,
    tasks: Vec<Captured>,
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
    /// Whether each local is a `let` that names a place, so that a part of it is that part of the place.
    names: Vec<bool>,
    /// Whether each local was opened from a function that still has code to run when its block ends.
    pinned: Vec<bool>,
    holds: Vec<Hold>,
    /// What the calls in progress have lent already, and resolve only when all their operands are worked out. It stays
    /// lent until the call, so no later operand changes it under the callee. It may be read, as in `push(mut v, len(v))`.
    /// An operand that leaves instead ends the lending, so no `defer` on the way out is held up.
    lending: Vec<Hold>,
    scopes: Vec<Scope>,
    bodies: Vec<Body>,
    ends: Ends,
    /// Scopes outside the deferred statement or closure that this is in. A nursery out there cancels nothing in here.
    shield: usize,
    /// Linear operands already evaluated and not yet handed over.
    pending: Vec<Span>,
    /// The fields that each type's invariants mention.
    guarded: &'a Guarded,
    /// The parts of `mut` parameters that the body changes.
    changed: Vec<(Place, Span)>,
    let_go: LetGo,
    /// Each view so far that was found to refer to something that can change or end, and whether each local does.
    led: HashSet<*const Ex>,
    leading: Vec<bool>,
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

/// What is wrong, and what each arm lets go of because another one gave it away.
pub fn check(w: &World, p: &Program) -> (Vec<Diag>, LetGo) {
    let (mut out, mut let_go) = (Vec::new(), LetGo::new());
    let mut done = |walk: Walk| {
        out.extend(walk.diags);
        let_go.extend(walk.let_go);
    };
    let guarded = &guarded(p);
    for f in &p.fns {
        let mut walk = Walk { changes: f.changes.as_deref(), ..Walk::new(w, guarded, &f.name, &f.sig.generics, &f.locals, Some(&f.sig)) };
        // C ends what it was given by `move`.
        if f.sig.kind != FnKind::C {
            walk.body(&f.body);
        }
        if f.public && f.changes.is_none() {
            walk.unsaid(f);
        }
        done(walk);
        let alone = f.clauses().chain(f.examples.iter().map(|e| &e.value));
        alone.for_each(|e| done(Walk::new(w, guarded, &f.name, &f.sig.generics, &f.locals, None).alone(e)));
    }
    for (name, _, locals, body) in &p.tests {
        let mut walk = Walk::new(w, guarded, &format!("test \"{name}\""), &[], locals, None);
        walk.body(body);
        done(walk);
    }
    for (name, locals, e) in &p.consts {
        done(Walk::new(w, guarded, name, &[], locals, None).alone(e));
    }
    for (name, locals, e) in &p.invariants {
        done(Walk::new(w, guarded, name, &w.types[name].generics, locals, None).alone(e));
    }
    (out, let_go)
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
            state: Some(Now { moved: vec![None; locals.len()], yielded: None, tasks: vec![] }),
            roots: vec![Vec::new(); locals.len()],
            names: vec![false; locals.len()],
            pinned: vec![false; locals.len()],
            holds: Vec::new(),
            lending: Vec::new(),
            scopes: vec![Scope { locals: (0..sig.map_or(0, |s| s.params.len())).collect(), defers: vec![], mark: 0, nursery: None }],
            bodies: vec![Body { runs: Runs::Called, depth: 0, first: 0, captures: vec![], used: vec![], loops: vec![] }],
            ends: Ends::Task,
            shield: 0,
            pending: Vec::new(),
            changed: Vec::new(),
            let_go: LetGo::new(),
            led: HashSet::new(),
            leading: vec![false; locals.len()],
            diags: Vec::new(),
        }
    }

    fn body(&mut self, body: &Block) {
        let roots = self.block(body, self.lends());
        self.returned(&roots, body.end);
        self.has_yielded(false, body.end);
        self.exit(Exit::Normal, 0, &[], body.end);
    }

    /// The scope that a failure here ends: that of the nursery around it, or the whole body.
    fn fails_to(&self) -> usize {
        let depth = self.bodies.last().unwrap().depth;
        self.scopes[depth..].iter().rposition(|s| s.nursery.is_some()).map_or(depth, |i| depth + i)
    }

    /// Whether anything can end the code here while it pauses.
    fn cancellable(&self) -> bool {
        self.ends == Ends::Task || self.scopes[self.shield..].iter().any(|s| s.nursery.as_ref().is_some_and(|n| n.fails))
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

    /// A task may be cancelled wherever it pauses, except in cleanup. So may the block of a nursery, by the nursery.
    fn paused(&mut self, at: Span) {
        self.paused_in(self.scopes.len(), at);
    }

    /// The same when only the outer `scopes` are left.
    fn paused_in(&mut self, scopes: usize, at: Span) {
        self.may_still("pause", at);
        for i in (self.shield..scopes).rev() {
            if self.scopes[i].nursery.as_ref().is_some_and(|n| n.fails) {
                self.leave(Exit::Cancelled, i..scopes, &[], at);
            }
        }
        match self.ends {
            Ends::Task => self.leave(Exit::Cancelled, self.bodies.last().unwrap().depth..scopes, &[], at),
            Ends::Cleanup if self.kind() == FnKind::Iter && self.bodies.len() == 1 => {
                self.say("E0408", at, "a deferred statement of an `iter fn` may not pause, because it runs when the loop is left".into(), vec![], Some("do this before the last `yield`, or let the caller own what needs cleaning up"));
            }
            Ends::Shielded | Ends::Cleanup => {}
        }
    }

    /// Lists each part that a public function changes and no clause mentions, of a parameter that an `ensures` speaks of.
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
        // The parameters that an `ensures` speaks of: it claims to tell how the call leaves them.
        let mut promised = Vec::new();
        for c in f.all_ensures() {
            c.walk(&mut |x| promised.extend(self.place(x).map(|p| p.local)));
        }
        let mut told: Vec<Place> = Vec::new();
        for (p, at) in std::mem::take(&mut self.changed) {
            let p = fields(&p);
            // To call a function that is passed as `mut` is what it is there for.
            if matches!(self.locals[p.local].ty, Ty::Fn(_)) {
                continue;
            }
            // Where no `ensures` speaks of the parameter, `mut` in the signature has said all there is to say.
            if !promised.contains(&p.local) || said.iter().chain(&told).any(|q| overlap(q, &p)) {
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
    fn alone(mut self, e: &Ex) -> Walk<'a> {
        self.value(e, false);
        self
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

    fn lends(&self) -> bool {
        self.sig.is_some_and(|s| s.kind == FnKind::Plain && s.lends.is_some()) && self.bodies.len() == 1
    }

    fn name(&self, p: &Place) -> String {
        self.locals[p.local].name.clone()
    }

    // ---- places

    /// Whether `e` is one place and no more: the items of a range are numbered anew, so a step behind one would name
    /// another place.
    fn exact(&self, e: &Ex) -> bool {
        match &e.kind {
            ExKind::Local(_) => true,
            ExKind::Field(base, _) => self.exact(base),
            ExKind::Index(base, key) => !key.ty.is("range") && self.exact(base),
            _ => false,
        }
    }

    /// What the reference at `p` points into, seen from outside the block that declares its local. A part of a name for a
    /// place is that part of the place. Of anything else only the whole is known.
    fn stands(&self, p: &Place) -> Vec<Root> {
        let mut all = self.roots[p.local].clone();
        if self.names[p.local] {
            for root in &mut all {
                if let Root::Place(place, _) = root {
                    place.steps.extend(&p.steps);
                }
            }
        }
        all
    }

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
            if body.runs == Runs::Items && access != Access::Read {
                let what = if access == Access::Move { "moves" } else { "changes" };
                self.say("E0710", at, format!("this {what} `{name}` from outside the `par for`, while other items may use it"), vec![], Some("change only the item itself, which `mut` lends; count with an `atomic`; or give each item a place of its own in a list and add those up after the loop"));
            } else if access == Access::Move || (access == Access::Change && !listed) {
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
            if !listed.iter().any(|(i, fields)| *i == p.local && covers(fields, p)) {
                self.say("E0605", at, format!("this changes a part of `{name}` that `changes` does not list"), vec![], Some("list it, or leave it alone"));
            }
        }
        let Some(state) = &self.state else { return };
        if let Some(moved) = state.moved[p.local] {
            let mut because = vec![(moved, "it is moved here".to_string())];
            let dropped = self.let_go.values().flatten().filter(|s| s.takes().contains(&p.local)).map(|s| s.at).min_by_key(|at| at.start);
            because.extend(dropped.map(|at| (at, "a path that does not move it drops it here".into())));
            self.say("E0214", at, format!("`{name}` was moved away"), because, Some("use it before the move, or move a `copy` of it"));
            return;
        }
        // What a closure does with a variable from outside is reported once, where the closure stands.
        let body = self.bodies.last().unwrap();
        let outside = if p.local < body.first { self.scopes[body.depth].mark } else { 0 };
        let first = if p.local < body.first { body.first } else { 0 };
        let tasks = state.tasks.iter().filter(|t| t.nursery >= first).map(|t| (&t.hold, true));
        let lending = self.lending.iter().filter(|_| p.local >= first);
        let hit = self.holds[outside..].iter().chain(lending).map(|h| (h, false)).chain(tasks).find(|(h, _)| (h.mutable || access != Access::Read) && overlap(&h.place, p)).map(|(h, task)| (h.at, h.mutable, task));
        if let Some((held, mutable, task)) = hit {
            let what = match access {
                Access::Read => "read",
                Access::Change => "changed",
                Access::Move => "moved",
            };
            let (why, fix) = match (task, mutable) {
                (false, true) => ("lent out here as `mut`", None),
                (false, false) => ("lent out here, to be read", None),
                (true, true) => ("this task may change it until the nursery ends", Some("do this after the nursery, or let the task send what it finds through a channel")),
                (true, false) => ("this task may read it until the nursery ends", Some("do this before the nursery or after it, or give the task a copy: `fn[move mine]() { … }`")),
            };
            self.say("E0312", at, format!("`{name}` is held, so it cannot be {what} here"), vec![(held, why.into())], fix);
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
        let owned = class != Class::View && !self.w.copied(&e.ty) && e.lends(self.w).is_none();
        let forever = matches!(e.kind, ExKind::Str(_) | ExKind::Const(_) | ExKind::Bad | ExKind::NoRef | ExKind::SomeRef(_) | ExKind::MutRef(_));
        let made_of_others = matches!(e.kind, ExKind::Field(..) | ExKind::Index(..) | ExKind::Block(_) | ExKind::If(..) | ExKind::With { .. } | ExKind::Match { .. } | ExKind::CatchBlock(..) | ExKind::Nursery { .. });
        if !owned || forever || made_of_others || !roots.is_empty() {
            return roots;
        }
        if class == Class::Linear {
            self.leak(e.at, "this value", &e.ty, Exit::Normal, vec![]);
        }
        vec![Root::Temporary(e.at)]
    }

    fn leak(&mut self, at: Span, what: &str, ty: &Ty, how: Exit, because: Vec<(Span, String)>) {
        // A variable that nobody uses up is one mistake, however many ways out there are.
        if !because.is_empty() && self.diags.iter().any(|d| d.code == "E0402" && d.because == because) {
            return;
        }
        let ends = self.w.ends(ty).into_iter().map(|f| format!("`{f}(move …)`")).collect::<Vec<_>>().join(" or ");
        let when = if how == Exit::Cancelled { ", also when the task is cancelled here" } else { "" };
        // What fails or is cancelled here may be moved on further down, and then only an `errdefer` lets go of it.
        let moved = if how == Exit::Normal { "" } else { "; where it is moved on further down, write `errdefer` there instead" };
        let fix = format!("hand it to {}, or `defer` that call where it is made{moved}", if ends.is_empty() { "the function that ends it" } else { &ends });
        self.say("E0402", at, format!("{what} must be used up on every path{when}, and this one drops it"), because, Some(&fix));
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
        let roots = if lend { self.unnamed(e, roots) } else { roots };
        if self.class(&e.ty) == Class::View {
            self.traced(e, &roots);
        }
        roots
    }

    /// A view that holds nothing may be freed while somebody still looks at it. So one of no roots must be of a kind that
    /// can have none: what it takes its roots from, if anything, has none either. A kind that is added says which that is.
    /// Every build stops here, since an internal error is better than a program that reads freed memory.
    fn traced(&mut self, e: &Ex, roots: &[Root]) {
        if roots.iter().any(|r| self.leads(r)) {
            self.led.insert(e);
        } else if self.diags.is_empty() && self.state.is_some() {
            let silent = sources(e).is_none_or(|all| all.into_iter().any(|s| self.led.contains(&(s as *const Ex))));
            let source = &self.w.source;
            assert!(!silent, "internal error: a fault of the compiler and not of this program: nothing holds what the view at {}:{}:{} in `{}` refers into", source.path(e.at), e.at.line, e.at.col, self.def);
        }
    }

    /// Whether a root ends at something that can change or end: not at a name for what lasts.
    fn leads(&self, root: &Root) -> bool {
        let Root::Place(p, _) = root else { return true };
        let param = self.sig.is_some_and(|s| p.local < s.params.len());
        param || self.class(&self.locals[p.local].ty) != Class::View || self.leading[p.local]
    }

    fn parts(&mut self, e: &Ex, lend: bool, reference: bool) -> Vec<Root> {
        match &e.kind {
            ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef => vec![],
            ExKind::Local(_) => unreachable!("a local is a place"),
            ExKind::Field(base, _) => {
                let roots = self.value(base, true);
                if reference { roots } else { vec![] }
            }
            // What the call lent is held while the key is worked out, which may change what it points into.
            ExKind::Index(base, key) => {
                let mark = self.holds.len();
                let roots = self.value(base, true);
                self.hold(&roots, base.at);
                self.value(key, false);
                self.holds.truncate(mark);
                if reference { roots } else { vec![] }
            }
            ExKind::Neg(a) | ExKind::Not(a) | ExKind::BitNot(a) | ExKind::Convert(a) | ExKind::Truncate(a) | ExKind::Box(a) | ExKind::Dyn(a) | ExKind::Copy(a) => {
                self.value(a, false);
                vec![]
            }
            // Worked out on entry, when every parameter is still there.
            ExKind::Old(a) => {
                let now = self.state.replace(Now { moved: vec![None; self.locals.len()], yielded: None, tasks: vec![] });
                self.value(a, false);
                self.state = now;
                vec![]
            }
            ExKind::Join(parts) => {
                parts.iter().for_each(|p| drop(self.value(p, false)));
                vec![]
            }
            // What holds views is a view, however it is built, and refers into all that its parts do. An absent view for C
            // lends what it has.
            ExKind::Struct(parts) | ExKind::Variant(_, parts) | ExKind::Array(parts) if reference && (self.class(&e.ty) == Class::View || e.ty.absent_view().is_some()) => {
                let mark = self.holds.len();
                let mut roots = vec![];
                for p in parts {
                    let found = self.value(p, true);
                    self.hold(&found, p.at);
                    roots.extend(found);
                }
                self.holds.truncate(mark);
                roots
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
                let view = self.class(&e.ty) == Class::View;
                let Some(p) = self.place(a) else {
                    let roots = self.value(a, view);
                    return if view { roots } else { vec![] };
                };
                self.touch(&p, Access::Move, e.at);
                // A closure takes along what it captured.
                if view { vec![Root::Place(p, false)] } else { vec![] }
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
                let roots = self.value(a, !self.w.copied(&a.ty));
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
                let (roots, failed) = self.attempt(call, lend);
                let done = std::mem::replace(&mut self.state, failed);
                self.may_still("fail", e.at);
                // A pause has left here already, in the same state.
                if !self.cancellable() || !matches!(call.kind, ExKind::Call { wait: Wait::Inside | Wait::Boxed, .. }) {
                    self.exit(Exit::Error, self.fails_to(), &[], e.at);
                }
                self.state = done;
                roots
            }
            ExKind::CatchResult(call) => {
                // The one part of this `result` that can be a view is what the call gave.
                let view = self.class(&e.ty) == Class::View;
                let (roots, failed) = self.attempt(call, view);
                self.join(failed, e.at);
                if view { roots } else { vec![] }
            }
            ExKind::CatchBlock(call, name, body) => {
                let (mut roots, failed) = self.attempt(call, lend);
                let done = std::mem::replace(&mut self.state, failed);
                self.scopes.push(Scope { locals: vec![*name], defers: vec![], mark: self.holds.len(), nursery: None });
                self.live(*name);
                roots.extend(self.block(body, lend));
                self.close(body.end, &roots);
                self.join(done, body.end);
                roots
            }
            ExKind::Block(b) => self.block(b, lend),
            ExKind::Nursery { .. } => self.attempt(e, lend).0,
            ExKind::Spawn { nursery, task, wait, .. } => {
                // Every task starts, and from then on its nursery can cancel it, even where the parent is shielded.
                let outer = std::mem::replace(&mut self.ends, Ends::Task);
                self.value(task, false);
                self.ends = outer;
                self.captured(*nursery, task);
                if *wait != Wait::No {
                    self.paused(e.at);
                }
                vec![]
            }
            ExKind::Quant { bind, range, body, .. } => {
                self.value(range, false);
                self.repeat(self.holds.len(), &[*bind], &[], body);
                vec![]
            }
            ExKind::If(cond, then, other) => {
                self.value(cond, false);
                let before = self.state.clone();
                let first = self.block(then, lend);
                let after = std::mem::replace(&mut self.state, before);
                let second = other.as_ref().map_or_else(Vec::new, |o| self.value(o, lend));
                let end = other.as_ref().map_or(e.at, |o| ends(o));
                let skipped = self.state.take();
                self.meet(e.at, vec![(after, first, then.end), (skipped, second, end)])
            }
            // The mutexes are only read: what is in them changes, and nothing else can reach that.
            ExKind::Lock(all) => {
                let mark = self.holds.len();
                let mut roots = vec![];
                for m in all {
                    let held = self.lent(m, false);
                    self.hold(&held, m.at);
                    roots.extend(held);
                }
                self.holds.truncate(mark);
                roots
            }
            ExKind::With { binds, value, body, other } => {
                let mark = self.holds.len();
                let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
                let held = self.lent(value, mutable);
                let before = self.state.clone();
                self.hold(&held, value.at);
                self.scopes.push(Scope { locals: binds.clone(), defers: vec![], mark, nursery: None });
                self.bind(binds, &held);
                binds.iter().for_each(|b| self.pinned[*b] = value.pins());
                let first = self.block(body, lend);
                let first = self.close(body.end, &first);
                self.holds.truncate(mark);
                // The `else` block runs with no hold.
                let Some(o) = other else { return first };
                let after = std::mem::replace(&mut self.state, before);
                let second = self.block(o, lend);
                let missed = self.state.take();
                self.meet(e.at, vec![(after, first, body.end), (missed, second, o.end)])
            }
            ExKind::Match { mode, value, arms } => {
                let mark = self.holds.len();
                let held = match mode {
                    Mode::Move => self.value(value, false),
                    _ if self.w.copied(&value.ty) && *mode == Mode::Read => self.value(value, false),
                    _ => self.lent(value, *mode == Mode::Mut),
                };
                let before = self.state.clone();
                let mut after = Vec::new();
                for arm in arms {
                    self.state = before.clone();
                    let mut binds = Vec::new();
                    arm.patterns.iter().for_each(|p| self.pattern(p, &value.ty, *mode, arm.body.at, &mut binds));
                    self.holds.truncate(mark);
                    // Only an arm with a name that refers to the value holds it, so `_` and copies leave it free.
                    if arm.patterns.iter().any(Pat::refers) {
                        self.hold(&held, value.at);
                    }
                    self.scopes.push(Scope { locals: binds.clone(), defers: vec![], mark, nursery: None });
                    self.bind(&binds, &held);
                    let found = self.value(&arm.body, lend);
                    let roots = self.close(arm.body.at, &found);
                    after.push((self.state.take(), roots, ends(&arm.body)));
                }
                self.holds.truncate(mark);
                self.meet(e.at, after)
            }
            ExKind::Closure { .. } => self.closure(e, Runs::Called),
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
                self.exit(Exit::Error, self.fails_to(), &[], e.at);
                self.state = None;
                vec![]
            }
            ExKind::Break | ExKind::Continue => {
                if let Some(l) = self.bodies.last().unwrap().loops.last() {
                    let (depth, entry) = (l.depth, l.entry.clone());
                    // What its `defer`s give away is gone in the next round, and behind the loop.
                    self.unwind(Exit::Normal, depth..self.scopes.len(), &[], e.at);
                    self.same_as_entry(&entry, depth, e.at);
                    if matches!(e.kind, ExKind::Break) && self.state.is_some() {
                        self.bodies.last_mut().unwrap().loops.last_mut().unwrap().left = true;
                    }
                } else {
                    // `continue` in an item of an `await par for`.
                    self.exit(Exit::Normal, self.bodies.last().unwrap().depth, &[], e.at);
                }
                self.state = None;
                vec![]
            }
        }
    }

    /// Walks a closure once, where it stands, and gives back what it holds from outside.
    fn closure(&mut self, e: &Ex, runs: Runs) -> Vec<Root> {
        let ExKind::Closure { captures, params, locals: (first, _), body } = &e.kind else { unreachable!("only a closure") };
        self.called(captures, params, *first, body, e.at, runs)
    }

    fn called(&mut self, captures: &[(Mode, usize)], params: &[usize], first: usize, body: &Block, at: Span, runs: Runs) -> Vec<Root> {
        let before = self.state.clone();
        let ends = if self.cancellable() { Ends::Task } else { self.ends };
        let outer = (std::mem::replace(&mut self.ends, ends), std::mem::replace(&mut self.shield, self.scopes.len()));
        // Leaving the closure loses nothing that waits outside it.
        let pending = std::mem::take(&mut self.pending);
        self.bodies.push(Body { runs, depth: self.scopes.len(), first, captures: captures.to_vec(), used: vec![], loops: vec![] });
        self.scopes.push(Scope { locals: params.to_vec(), defers: vec![], mark: self.holds.len(), nursery: None });
        params.iter().for_each(|p| self.live(*p));
        self.block(body, false);
        self.close(body.end, &[]);
        let done = self.bodies.pop().unwrap();
        self.pending = pending;
        (self.ends, self.shield) = outer;
        self.state = before;
        let mut used = done.used;
        used.extend(captures.iter().filter(|c| c.0 != Mode::Move).map(|c| c.1));
        used.sort();
        used.dedup();
        // A closure within a closure uses what is outside both.
        let around = self.bodies.last_mut().unwrap();
        around.used.extend(used.iter().filter(|i| **i < around.first));
        for (_, local) in captures.iter().filter(|c| c.0 == Mode::Move) {
            self.touch(&Place { local: *local, steps: vec![] }, Access::Move, at);
        }
        used.into_iter().map(|local| {
            let mutable = captures.contains(&(Mode::Mut, local));
            let place = Place { local, steps: vec![] };
            let before = self.diags.len();
            self.touch(&place, if mutable { Access::Change } else { Access::Read }, at);
            if let Some(d) = self.diags[before..].iter_mut().find(|d| d.code == "E0312") {
                d.hint("a closure holds what it uses for the whole call; do both in one closure, or give each a variable of its own");
            }
            Root::Place(place, mutable)
        }).collect()
    }

    /// Evaluates what stands behind `try` or `catch`, and returns how things stand if it fails.
    fn attempt(&mut self, e: &Ex, lend: bool) -> (Vec<Root>, State) {
        let ExKind::Nursery { name, within, body, fails, .. } = &e.kind else { return (self.value(e, lend), self.state.clone()) };
        within.iter().for_each(|d| drop(self.value(d, false)));
        let depth = self.scopes.len();
        let open = Open { name: *name, fails: !fails.is_empty(), failed: vec![], pending: self.pending.len() };
        self.scopes.push(Scope { locals: vec![], defers: vec![], mark: self.holds.len(), nursery: Some(open) });
        let roots = self.block(body, lend);
        self.unwind(Exit::Normal, depth..depth + 1, &roots, body.end);
        let failed = self.scopes.pop().unwrap().nursery.unwrap().failed;
        let done = self.state.take();
        failed.into_iter().for_each(|f| self.join(f, e.at));
        // It still waits for its other tasks then.
        if self.state.is_some() {
            self.paused(e.at);
        }
        (roots, std::mem::replace(&mut self.state, done))
    }

    /// Holds what a task captured until its nursery ends.
    fn captured(&mut self, nursery: usize, task: &Ex) {
        let opened = self.scopes.iter().position(|s| s.nursery.as_ref().is_some_and(|n| n.name == nursery)).unwrap();
        let again = self.bodies.last().unwrap().loops.iter().any(|l| l.depth > opened);
        for hold in self.captures(task) {
            let (local, name) = (hold.place.local, self.name(&hold.place));
            // Also what stands only in an `errdefer` that nothing here can set off.
            self.touch(&hold.place, if hold.mutable { Access::Change } else { Access::Read }, task.at);
            if local > nursery {
                let born = (self.locals[local].at, format!("`{name}` is declared here, inside the nursery"));
                let fix = if self.locals[local].origin.owns() && self.class(&self.locals[local].ty) != Class::View {
                    format!("take it along: `fn[move {name}]() {{ … }}`, or declare it before the nursery")
                } else {
                    format!("take a copy along: `let mine = copy {name}` and `fn[move mine]() {{ … }}`")
                };
                self.say("E0704", task.at, format!("`{name}` may be gone while this task still runs"), vec![born], Some(&fix));
            } else if hold.mutable && again {
                self.say("E0708", task.at, format!("every round of this loop starts a task that changes `{name}`, and they run at the same time"), vec![], Some("start the task outside the loop, or let each send what it finds through a channel"));
            }
            self.keep(nursery, hold);
        }
    }

    fn keep(&mut self, nursery: usize, hold: Hold) {
        let (task, Some(now)) = (Captured { nursery, hold }, &mut self.state) else { return };
        if !now.tasks.contains(&task) {
            now.tasks.push(task);
        }
    }

    /// What a closure refers to outside itself. A view cannot be captured by `move`, so that points to nothing.
    fn captures(&self, closure: &Ex) -> Vec<Hold> {
        let ExKind::Closure { captures, .. } = &closure.kind else { return vec![] };
        closure.outside().into_iter().map(|local| Hold { place: Place { local, steps: vec![] }, mutable: captures.contains(&(Mode::Mut, local)), at: closure.at }).collect()
    }

    /// The tasks of earlier rounds still run in the later ones, so what they read is held from the start.
    fn spawned_in<'e>(&mut self, all: impl IntoIterator<Item = &'e Ex>) {
        for e in all {
            let ExKind::Spawn { nursery, task, .. } = &e.kind else { continue };
            if self.scopes.iter().any(|s| s.nursery.as_ref().is_some_and(|n| n.name == *nursery)) {
                self.captures(task).into_iter().filter(|h| !h.mutable).for_each(|h| self.keep(*nursery, h));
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
            Mode::Read => cx.place(e).filter(|_| !cx.w.copied(&e.ty)),
            Mode::Mut => cx.place(e),
            Mode::Move => None,
        };
        let lending = self.lending.len();
        // What a call that waits in C holds counts as lent to be changed.
        let changed = |cx: &Self, mode: Mode, e: &Ex| {
            mode == Mode::Mut || mode == Mode::Read && matches!(callee, Callee::Fn(module, name, _) if cx.w.held_by_c(&(module.to_string(), name.to_string()), &e.ty))
        };
        for (mode, e) in args {
            roots.push(if let Some(p) = waits(self, *mode, e) {
                self.operands(e);
                self.lending.push(Hold { place: p, mutable: false, at: e.at });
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
                let outer = (self.ends, self.shield);
                if self.cancellable() && self.drains(callee) {
                    (self.ends, self.shield) = (Ends::Shielded, self.scopes.len());
                }
                let found = self.value(e, !self.w.copied(&e.ty));
                (self.ends, self.shield) = outer;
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
        // From here on each is held as the call lends it.
        self.lending.truncate(lending);
        for (i, (mode, e)) in args.iter().enumerate() {
            if let Some(p) = waits(self, *mode, e) {
                let mutable = changed(self, *mode, e);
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
                if sig.kind.opens() {
                    return roots.concat();
                }
                // A plain call is over: what is left is its result, which holds in the result's own mode.
                let changes = matches!(sig.lends, Some((true, _)));
                let mut held = Vec::new();
                for ((param, roots), (mode, arg)) in sig.params.iter().zip(&roots).zip(args) {
                    // Only of an argument that is a place is it known where in it a path leads. What else is passed lies
                    // somewhere in what it came from, and all of that stays held.
                    let place = waits(self, *mode, arg).is_some();
                    for reach in sig.from.iter().filter(|r| r.param == param.0) {
                        held.extend(roots.iter().map(|r| match r {
                            Root::Place(p, mutable) => {
                                let mut p = p.clone();
                                p.steps.extend(reach.fields.iter().filter(|_| place).map(|f| Step::Field(*f)));
                                Root::Place(p, *mutable && changes)
                            }
                            Root::Temporary(at) => Root::Temporary(*at),
                        }));
                    }
                }
                held
            }
            Callee::Value(_) => vec![],
        }
    }

    /// A pattern that takes a value apart must keep the linear pieces.
    fn pattern(&mut self, p: &Pat, ty: &Ty, mode: Mode, at: Span, binds: &mut Vec<usize>) {
        match p {
            Pat::Bind(i) | Pat::Copied(i) if !binds.contains(i) => binds.push(*i),
            Pat::Any if mode == Mode::Move && self.class(ty) == Class::Linear => self.leak(at, "the part matched by `_`", ty, Exit::Normal, vec![]),
            Pat::Variant(owner, i, parts) => {
                let tys = self.w.variants(crate::check::peel(ty)).into_iter().find(|v| v.0 == *owner && v.1 == *i).map_or(vec![], |v| v.3);
                parts.iter().zip(&tys).for_each(|(p, t)| self.pattern(p, t, mode, at, binds));
            }
            Pat::Any | Pat::Bind(_) | Pat::Copied(_) | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => {}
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
                self.names[*i] = reference && self.exact(e);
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
                    self.leak(e.at, "this result", &e.ty, Exit::Normal, vec![]);
                }
            }
            StKind::Yield(e) => self.yielded(e, s.at),
            StKind::Defer { on_error, stmt } => {
                // Only a move that comes later switches it off.
                if let Some((i, moved)) = self.gone(stmt).filter(|_| *on_error) {
                    let name = &self.locals[i].name;
                    self.say("E0214", s.at, format!("this `errdefer` uses up `{name}`, which was moved away before it"), vec![(moved, "it is moved here".into())], Some("write it before the move, which then switches it off"));
                }
                self.scopes.last_mut().unwrap().defers.push((*on_error, (**stmt).clone()));
            }
            StKind::Assert(e) | StKind::Failed(e) => drop(self.value(e, false)),
            StKind::For { binds, seq, body, .. } => {
                let mark = self.holds.len();
                let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
                let roots = if seq.ty.is("range") { self.value(seq, false) } else { self.lent(seq, mutable) };
                self.hold(&roots, seq.at);
                // The `defer`s of an iterator may still change what it was given as `mut`.
                let changes = seq.opens().is_some_and(|s| s.params.iter().any(|p| p.1 == Mode::Mut));
                binds.iter().for_each(|b| self.pinned[*b] = changes);
                let made = seq.opens().filter(|s| s.from.is_empty()).map(|_| Root::Temporary(seq.at));
                self.spawned_in(body.exprs());
                self.repeat(mark, binds, &roots.into_iter().chain(made).collect::<Vec<_>>(), body);
                self.holds.truncate(mark);
            }
            StKind::Par { .. } | StKind::AwaitPar { .. } => {
                let mark = self.holds.len();
                let (seq, waits, fails, first, params, body) = match &s.kind {
                    StKind::Par { seq, item: Ex { ty: Ty::Fn(f), kind: ExKind::Closure { params, locals: (first, _), body, .. }, .. } } => (seq, false, !f.fails.is_empty(), *first, &params[..], body),
                    StKind::AwaitPar { seq, run, .. } => {
                        let (first, params, _, body) = St::shared(run);
                        (seq, true, matches!(run.kind, ExKind::Try(_)), first, params, body)
                    }
                    _ => unreachable!("the checker made a closure"),
                };
                let mutable = params.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
                let roots = if seq.ty.is("range") { self.value(seq, false) } else { self.lent(seq, mutable) };
                self.hold(&roots, seq.at);
                // An item that waits can be cancelled by its own loop, wherever that stands.
                let ends = if waits { Ends::Task } else { self.ends };
                let outer = std::mem::replace(&mut self.ends, ends);
                self.called(&[], params, first, body, s.at, Runs::Items);
                self.ends = outer;
                if waits {
                    self.paused(s.at);
                }
                // An item that fails ends the function, or the nursery around the loop.
                if fails {
                    self.may_still("fail", s.at);
                    self.exit(Exit::Error, self.fails_to(), &[], s.at);
                }
                self.holds.truncate(mark);
            }
            StKind::While(cond, body) => {
                let mut all = body.exprs();
                cond.walk(&mut |e| all.push(e));
                self.spawned_in(all);
                // Every round asks again, so the condition must leave things as it found them too.
                let (entry, depth) = (self.state.clone(), self.scopes.len());
                self.bodies.last_mut().unwrap().loops.push(Loop { depth, entry: entry.clone(), left: false });
                self.value(cond, false);
                self.bodies.last_mut().unwrap().loops.pop();
                self.same_as_entry(&entry, depth, cond.at);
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
        self.scopes.push(Scope { locals: binds.to_vec(), defers: vec![], mark, nursery: None });
        self.bind(binds, roots);
        self.block(body, false);
        self.close(body.end, &[]);
        self.same_as_entry(&entry, depth, body.end);
        self.state = entry;
        self.bodies.last_mut().unwrap().loops.pop().unwrap().left
    }

    fn block(&mut self, b: &Block, lend: bool) -> Vec<Root> {
        let mark = self.holds.len();
        self.scopes.push(Scope { locals: vec![], defers: vec![], mark, nursery: None });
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
            self.leading[*i] = roots.iter().any(|r| self.leads(r));
        }
    }

    /// Ends the innermost scope. A reference that leaves it stands for its own roots from here on.
    fn close(&mut self, at: Span, leaving: &[Root]) -> Vec<Root> {
        self.unwind(Exit::Normal, self.scopes.len() - 1..self.scopes.len(), leaving, at);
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
                    out.extend(self.stands(p));
                }
                Root::Place(..) | Root::Temporary(_) => out.push(root.clone()),
            }
        }
        out
    }

    fn outlives(&mut self, p: &Place, at: Span) {
        let (name, born) = (self.name(p), self.locals[p.local].at);
        // What leaves the body itself is what is given back.
        if self.lasting() && self.scopes.len() == 1 {
            return self.passes(&format!("`{name}`"), at, vec![(born, format!("`{name}` is declared here"))]);
        }
        // What an `else` takes out of a value without a name has no name either.
        if name == "else" {
            return self.say("E0304", at, "this refers into what `else` takes from a value without a name, which ends here".into(), vec![(born, "the value without a name".into())], Some("give that value a name with `let` first, or take out a `copy`"));
        }
        self.say("E0304", at, format!("this refers into `{name}`, which ends here"), vec![(born, format!("`{name}` is declared here"))], Some("return an owned value, or declare the variable further out"));
    }

    /// What an `access fn` lends ends before the rest of its body runs.
    fn unpinned(&mut self, p: &Place, at: Span) {
        if self.pinned[p.local] {
            let (name, born) = (self.name(p), self.locals[p.local].at);
            self.say("E0307", at, format!("this refers into `{name}`, and may not leave the block that opened it"), vec![(born, "opened here, by a function that still runs when the block ends".into())], Some("take out a `copy`"));
        }
    }

    fn lasting(&self) -> bool {
        self.sig.is_some_and(Sig::lasting)
    }

    /// What `from const` cannot give, since it ends before the program does.
    fn passes(&mut self, found: &str, at: Span, because: Vec<(Span, String)>) {
        let why = format!("this refers into {found}, and `from const` gives only what lasts as long as the program");
        self.say("E0306", at, why, because, Some("give a literal, a constant or a part of one, or what another `from const` function gives"));
    }

    /// A returned reference may point only into the parameters named in `from`.
    fn returned(&mut self, roots: &[Root], at: Span) {
        self.rooted(roots, at, false);
    }

    /// The same for a `yield`, which stays inside every block that is open here.
    fn rooted(&mut self, roots: &[Root], at: Span, stays: bool) {
        let mut todo = roots.to_vec();
        let mut seen = Vec::new();
        // Under `from const` whatever a root leads back to is refused, since what lasts has none.
        let lasting = self.lasting();
        while let Some(root) = todo.pop() {
            if seen.contains(&root) {
                continue;
            }
            seen.push(root.clone());
            let p = match root {
                Root::Temporary(born) if lasting => {
                    self.passes("a value that ends with the statement", at, vec![(born, "the value without a name".into())]);
                    continue;
                }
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
            if lasting && (sig.params.get(p.local).is_some() || self.locals[p.local].origin.owns() && self.class(&self.locals[p.local].ty) != Class::View) {
                let found = format!("`{}`", self.path_text(&p));
                self.passes(&found, at, vec![]);
            } else if let Some((name, mode, _)) = sig.params.get(p.local) {
                if *mode == Mode::Move {
                    self.outlives(&p, at);
                } else if !sig.from.iter().any(|r| r.param == *name && covers(&r.fields, &p)) {
                    let named: Vec<String> = sig.from.iter().filter(|r| r.param == *name).map(|r| format!("`{}`", r.written)).collect();
                    let found = self.path_text(&p);
                    let why = if named.is_empty() { "`from` does not name".to_string() } else { format!("`from {}` does not cover", named.join(", ").replace('`', "")) };
                    let fix = format!("add `{found}` to its `from`");
                    self.say("E0306", at, format!("this refers into `{found}`, which {why}"), vec![], Some(&fix));
                }
            } else if self.locals[p.local].origin.owns() && self.class(&self.locals[p.local].ty) != Class::View {
                self.outlives(&p, at);
            } else {
                todo.extend(self.stands(&p));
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
        self.leave(how, depth..self.scopes.len(), leaving, at);
    }

    /// The same for some scopes, when those inside them are over. A nursery that ends like this has failed.
    fn leave(&mut self, how: Exit, scopes: Range<usize>, leaving: &[Root], at: Span) {
        let state = self.state.clone();
        let outer = scopes.start;
        self.unwind(how, scopes, leaving, at);
        let left = std::mem::replace(&mut self.state, state);
        if let Some(n) = self.scopes.get_mut(outer).and_then(|s| s.nursery.as_mut()) {
            n.failed.push(left);
        }
    }

    /// Ends these scopes from the inside out, with `leaving` still held.
    fn unwind(&mut self, how: Exit, scopes: Range<usize>, leaving: &[Root], at: Span) {
        if self.state.is_none() {
            return;
        }
        let kept = self.scopes.get(scopes.start).and_then(|s| s.nursery.as_ref()).map_or(0, |n| n.pending);
        if let Some(lost) = self.pending[kept..].last().copied().filter(|_| how != Exit::Normal || scopes.len() > 1) {
            self.say("E0405", at, "leaving here would lose a value that is already on its way into this call".into(), vec![(lost, "that value".into())], Some("do this step first, in its own `let`"));
        }
        let lending = std::mem::take(&mut self.lending);
        let mut leaving = leaving.to_vec();
        for i in scopes.rev() {
            // The scope inside this one is over, with its holds. What leaves it refers to what its names stood for.
            let over = self.scopes.get(i + 1).map(|s| (s.mark, s.locals.clone()));
            let until = over.as_ref().map_or(self.holds.len(), |o| o.0);
            let ended = over.map_or(vec![], |o| o.1);
            leaving = leaving.into_iter().flat_map(|r| match r {
                Root::Place(p, _) if ended.contains(&p.local) => self.stands(&p),
                r => vec![r],
            }).collect();
            let inside = self.holds.split_off(until);
            self.hold(&leaving, at);
            let defers = std::mem::take(&mut self.scopes[i].defers);
            for (on_error, stmt) in defers.iter().rev() {
                if *on_error && (how == Exit::Normal || self.gone(stmt).is_some()) {
                    continue;
                }
                let outer = (self.ends, self.shield);
                (self.ends, self.shield) = (Ends::Cleanup, self.scopes.len());
                self.stmt(stmt);
                (self.ends, self.shield) = outer;
            }
            self.scopes[i].defers = defers;
            for l in self.scopes[i].locals.clone() {
                let local = &self.locals[l];
                let live = self.state.as_ref().is_some_and(|s| s.moved[l].is_none());
                if live && local.origin.owns() && self.must_end(&local.ty) {
                    let (name, born, ty) = (local.name.clone(), local.at, local.ty.clone());
                    self.leak(at, &format!("`{name}`"), &ty, how, vec![(born, format!("`{name}` is declared here"))]);
                }
            }
            if self.scopes[i].nursery.is_some() {
                self.waited(how, i, at);
            }
            self.holds.truncate(until);
            self.holds.extend(inside);
        }
        self.lending = lending;
    }

    /// The tasks of the nursery in this scope are over, and with them what they held.
    fn waited(&mut self, how: Exit, scope: usize, at: Span) {
        let open = self.scopes[scope].nursery.as_mut().unwrap();
        self.state.iter_mut().for_each(|now| now.tasks.retain(|t| t.nursery != open.name));
        // It was still going well until now, and that wait may end otherwise.
        if how == Exit::Normal {
            if open.fails {
                open.failed.push(self.state.clone());
            }
            self.paused_in(scope, at);
        }
    }

    /// What this would use up and is moved away already, and where. Moving it switches an `errdefer` off.
    fn gone(&self, s: &St) -> Option<(usize, Span)> {
        let now = self.state.as_ref()?;
        let outside = |i: &usize| self.scopes.iter().any(|s| s.locals.contains(i));
        s.takes().into_iter().filter(outside).find_map(|i| Some((i, now.moved[i]?)))
    }

    /// The arms of `at` meet, each with what its value refers to and where it ends. One that still has what another gave
    /// away drops it there, so that all agree and no hidden flag is needed.
    fn meet(&mut self, at: Span, mut arms: Vec<(State, Vec<Root>, Span)>) -> Vec<Root> {
        // The last one made goes first, as at the end of a block.
        for i in self.scopes.iter().flat_map(|s| &s.locals).copied().rev().collect::<Vec<_>>() {
            let Some(moved) = arms.iter().find_map(|a| a.0.as_ref()?.moved[i]) else { continue };
            let ty = &self.locals[i].ty;
            if self.must_end(ty) {
                continue;
            }
            let (kept, mut held) = (|a: &(State, _, _)| a.0.as_ref().is_some_and(|s| s.moved[i].is_none()), None);
            for (n, arm) in arms.iter_mut().enumerate().filter(|(_, a)| kept(a)) {
                let state = arm.0.as_mut().unwrap();
                let of = |p: &Place| p.local == i;
                // What held it before the arms began refuses the move.
                let lent = state.tasks.iter().find(|t| of(&t.hold.place)).map(|t| t.hold.at);
                held = held.or(lent).or(arm.1.iter().any(|r| matches!(r, Root::Place(p, _) if of(p))).then_some(arm.2));
                let value = |kind| Ex { at: arm.2, ty: ty.clone(), kind };
                let gone = value(ExKind::Move(Box::new(value(ExKind::Local(i)))));
                let drops = self.let_go.entry((at, n)).or_default();
                // A deferred statement is walked once per exit, and drops once.
                if !drops.iter().any(|s| s.takes().contains(&i)) {
                    drops.push(St { at: arm.2, kind: StKind::Discard(gone) });
                }
                state.moved[i] = Some(moved);
            }
            if let Some(held) = held {
                let name = &self.locals[i].name;
                let because = vec![(moved, "it is moved here".into()), (held, "on this path something still refers to it, so it cannot be dropped".into())];
                self.say("E0207", at, format!("`{name}` is moved on one path to here and not on the other"), because, Some("give what refers to it a copy, or move it on neither path"));
            }
        }
        let mut roots = Vec::new();
        self.state = None;
        for (state, found, _) in arms {
            roots.extend(found);
            self.join(state, at);
        }
        roots
    }

    /// Two paths meet. Each variable must be moved on both or on neither.
    fn join(&mut self, other: State, at: Span) {
        let (Some(a), Some(b)) = (&self.state, &other) else {
            self.state = self.state.take().or(other);
            return;
        };
        let tasks: Vec<Captured> = b.tasks.iter().filter(|t| !a.tasks.contains(t)).cloned().collect();
        let once = (a.yielded.is_some() != b.yielded.is_some()).then(|| a.yielded.or(b.yielded)).flatten();
        let (a, b) = (&a.moved, &b.moved);
        let differ = self.scopes.iter().flat_map(|s| &s.locals).filter(|i| a[**i].is_some() != b[**i].is_some()).map(|i| (*i, a[*i].or(b[*i]).unwrap())).collect::<Vec<_>>();
        for (i, moved) in differ {
            let name = self.locals[i].name.clone();
let fix = if self.must_end(&self.locals[i].ty) { "use it up on both paths, or on neither" } else { "move a `copy`, or move it in an arm of an `if` or a `match`, whose other arms then drop it" };
            self.say("E0207", at, format!("`{name}` is moved on one path to here and not on the other"), vec![(moved, "it is moved here".into())], Some(fix));
            self.state.as_mut().unwrap().moved[i] = Some(moved);
        }
        if let Some(yielded) = once {
            self.say("E0407", at, "one path to here has a `yield` and the other has none".into(), vec![(yielded, "the `yield`".into())], Some("`yield` on both paths, or end the other with `return none`"));
            self.state.as_mut().unwrap().yielded = once;
        }
        self.state.as_mut().unwrap().tasks.extend(tasks);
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

/// Whether `p` lies in the place that these fields lead to.
fn covers(fields: &[usize], p: &Place) -> bool {
    fields.len() <= p.steps.len() && fields.iter().zip(&p.steps).all(|(f, s)| *s == Step::Field(*f))
}

/// Where `e` is over: the end of its block, if it is one.
fn ends(e: &Ex) -> Span {
    if let ExKind::Block(b) = &e.kind { b.end } else { e.at }
}

/// What the value of `e` takes its roots from, when it is a view: nothing for what lasts as long as the program, and for
/// what finds its roots by itself, and `None` for what no view comes of.
fn sources(e: &Ex) -> Option<Vec<&Ex>> {
    fn value(b: &Block) -> Option<&Ex> {
        b.value.as_deref()
    }
    Some(match &e.kind {
        ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Const(_) | ExKind::FnName(_) | ExKind::NoRef => vec![],
        // A variable is a place. A call says by `from`, a closure by what it captures, and `old` is read on entry.
        ExKind::Local(_) | ExKind::Call { .. } | ExKind::Closure { .. } | ExKind::Old(_) => vec![],
        ExKind::Field(a, _) | ExKind::Index(a, _) | ExKind::Move(a) | ExKind::SomeRef(a) | ExKind::MutRef(a) | ExKind::Try(a) | ExKind::CatchResult(a) => vec![a],
        ExKind::Struct(parts) | ExKind::Variant(_, parts) | ExKind::Array(parts) | ExKind::Lock(parts) => parts.iter().collect(),
        ExKind::CatchBlock(call, _, body) => [Some(&**call), value(body)].into_iter().flatten().collect(),
        ExKind::Block(b) | ExKind::Nursery { body: b, .. } => value(b).into_iter().collect(),
        ExKind::If(_, then, other) => value(then).into_iter().chain(other.as_deref()).collect(),
        ExKind::With { body, other, .. } => value(body).into_iter().chain(other.as_ref().and_then(value)).collect(),
        ExKind::Match { arms, .. } => arms.iter().map(|a| &a.body).collect(),
        ExKind::Neg(_) | ExKind::Not(_) | ExKind::BitNot(_) | ExKind::Convert(_) | ExKind::Truncate(_) | ExKind::Box(_) | ExKind::Dyn(_) | ExKind::Copy(_) | ExKind::Join(_) | ExKind::Binary(..) | ExKind::Range(..) | ExKind::Spawn { .. } | ExKind::Quant { .. } | ExKind::Return(_) | ExKind::Fail(_) | ExKind::Break | ExKind::Continue => return None,
    })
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
