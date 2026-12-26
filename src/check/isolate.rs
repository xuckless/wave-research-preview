//! `isolate.run(mb(16), ms(500), page, r)`: the call `page(r)` becomes a function that takes nothing along, and whatever its memory
//! would outlive, or a trap would leave half changed, is refused.

use super::par::Fit;
use super::*;

/// What the work may need, or why it may not. Whatever is not here is refused as well.
const IN_ISOLATES: &[(&str, Fit)] = &[
    ("alloc", Ok(())),
    ("io.clock", Ok(())),
    ("io.term", Ok(())),
    ("io", Err("so ask for that before, and lend what came")),
    ("suspend", Err("and work that waits is not in 0.3 yet; let it wait before or after")),
    ("par", Err("whose threads a trap would leave behind; start isolates in the items instead")),
    ("ffi", Err("and a trap would leave what C holds as it is")),
];

/// What neither goes in nor comes out, besides what is shared.
const STAYS_OUT: &[(&str, &str)] = &[
    ("blob", "whose count would be wrong after a trap; lend or give a list"),
    ("dyn", "and nothing says what else is in that"),
    ("cptr", "and only C knows whose memory that is"),
];

const SUCH_AS: &str = "such as `isolate.run(mb(16), ms(500), page, r)` for `page(r)`";

impl Cx<'_> {
    pub(super) fn isolate(&mut self, sig: &Sig, types: Vec<Ty>, args: &[ast::Arg], want: Option<&Ty>, at: Span, marks: Marks) -> Ex {
        let [most, within, f, given @ ..] = args else {
            return self.no_work("E0105", at, "`isolate.run` takes a limit in bytes, one in time, the name of a function, and what that takes", SUCH_AS);
        };
        if let Err(bad) = self.work_named(&f.value) {
            return bad;
        }
        let start = self.diags.len();
        self.frames.push(Frame { ret: Returns::Undecided(None), lends: None, fails: vec![], needs: vec![], gathers: Gathers::Everything, loops: vec![], yields: None });
        self.scopes.push(Vec::new());
        let nurseries = std::mem::take(&mut self.nurseries);
        let first = self.locals.len();
        let mut call = self.call(&f.value, given, want, Span { start: f.value.at.start, ..at }, Marks { handled: true, wait: Wait::No, front: at });
        if let ExKind::Call { fails, .. } = &call.kind && !fails.is_empty() {
            fails.clone().iter().for_each(|ty| self.may_fail(ty, at));
            call = Ex { at: call.at, ty: call.ty.clone(), kind: ExKind::Try(Box::new(call)) };
        }
        self.nurseries = nurseries;
        self.scopes.pop();
        let Frame { ret, fails, mut needs, .. } = self.frames.pop().unwrap();
        if let Returns::Value(ret) = ret {
            self.fit(&ret, &call.ty, call.at);
        }
        if needs.iter().any(|n| pauses(n)) {
            // That it waits is refused below, so no `await` helps.
            let kept = self.diags.split_off(start);
            self.diags.extend(kept.into_iter().filter(|d| d.code != "E0701"));
        }
        let mut parts = Vec::new();
        call.walk(&mut |e| parts.push(e));
        let leads = self.leads(&parts);
        needs.retain(|n| {
            let why = self.unfit(IN_ISOLATES, n);
            if let Some(why) = why {
                self.say("E0715", f.value.at, format!("the work of an isolate needs {}, {why}{}", quoted(n), if vouched(n) { &leads } else { "" }));
            }
            why.is_none()
        });
        for a in given {
            let moved = matches!(a.value.kind, ExprKind::Unary(UnOp::Move, _));
            let (why, hint) = match (a.mutable, moved) {
                (true, _) => ("would leave this half changed", "let the work give back what is new"),
                (false, true) => ("would lose this", "`copy` it, or let the work read it"),
                (false, false) => continue,
            };
            return self.no_work("E0714", a.value.at, &format!("an isolate only reads what is outside, since a trap {why}"), hint);
        }
        if self.w.class(&call.ty) == Class::View || call.lends(self.w).is_some() {
            return self.no_work("E0714", call.at, &format!("the work only lends its `{}`, and what comes out of an isolate is copied there", call.ty), "let it give a `copy`");
        }
        self.crosses(&call.ty, call.at, "what the work gives");
        fails.iter().for_each(|ty| self.crosses(ty, call.at, "what the work fails with"));
        let mut lent: Vec<(usize, Span)> = vec![];
        call.walk(&mut |e| if let ExKind::Local(i) = e.kind && i < first && !lent.iter().any(|l| l.0 == i) { lent.push((i, e.at)) });
        for (i, at) in lent {
            let Local { name, ty, .. } = self.locals[i].clone();
            self.crosses(&ty, at, &format!("`{name}`"));
        }
        let (at_work, ret) = (call.at, call.ty.clone());
        let body = hir::Block { at: at_work, end: Span { start: at_work.end, ..at_work }, stmts: vec![], value: Some(Box::new(call)), ty: ret.clone() };
        let ty = FnTy { pointer: false, mode: Mode::Read, params: vec![], ret, fails, needs: Some(needs) };
        let work = Ex { at: at_work, ty: Ty::Fn(Arc::new(ty)), kind: ExKind::Closure { captures: vec![], params: vec![], locals: (first, self.locals.len()), body } };
        let mut sig = sig.clone();
        if marks.wait != Wait::No {
            // Another thread may do the work meanwhile.
            sig.needs.extend(["suspend", "par"].map(String::from));
        }
        self.through(&sig, Make::Fn("isolate".into()), types, &[most.clone(), within.clone(), f.clone()], Some((2, work)), want, at, marks)
    }

    /// The function is named, so that what it can reach is known here.
    fn work_named(&mut self, f: &Expr) -> Result<(), Ex> {
        let local = if let ExprKind::Name(n) = &f.kind { self.find(n) } else { None };
        let ty = match (&f.kind, local) {
            (_, Some(i)) => self.locals[i].ty.clone(),
            (ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Index(..), None) => return Ok(()),
            (ExprKind::Closure { .. }, None) => return Err(self.no_work("E0715", f.at, "a closure could change what is around it", "write a function, and lend it what it reads")),
            (_, None) => self.expr(f, None).ty,
        };
        match &ty {
            Ty::Never => Err(Ex { at: f.at, ty, kind: ExKind::Bad }),
            Ty::Fn(f) if f.pointer => Ok(()),
            Ty::Fn(_) => Err(self.no_work("E0715", f.at, "this may be a closure, and that could change what is around it", "take a `fnptr`, which has nothing with it")),
            ty => Err(self.no_work("E0110", f.at, &format!("`isolate.run` takes the name of a function here, after both limits, and this is a `{ty}`"), SUCH_AS)),
        }
    }

    fn no_work(&mut self, code: &'static str, at: Span, message: &str, hint: &str) -> Ex {
        self.say(code, at, message.into()).hint(hint);
        Ex { at, ty: Ty::Never, kind: ExKind::Bad }
    }

    fn crosses(&mut self, ty: &Ty, at: Span, what: &str) {
        let inside = self.w.inside(peel(ty));
        let why = match STAYS_OUT.iter().find(|s| inside.iter().any(|n| n == s.0)) {
            Some((name, why)) => format!("holds a `{name}`, {why}"),
            None if self.w.holds_shared(ty) => "can change while others have it".into(),
            None if open(ty) => "has a type that is not known here, so it may hold what others can change".into(),
            None => return,
        };
        self.say("E0714", at, format!("{what}, a `{ty}`, does not cross the border of an isolate: it {why}"));
    }
}

/// Whether part of it is up to a caller.
fn open(ty: &Ty) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Named(_, args) => args.iter().any(open),
        Ty::Fn(f) => !f.pointer,
        Ty::Int(_) | Ty::Never => false,
    }
}
