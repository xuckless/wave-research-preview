//! `isolate.run(mb(16), ms(500), page, r)`: the call `page(r)` becomes a function that takes nothing along, and whatever its memory
//! would outlive, or a trap would leave half changed, is refused.

use super::par::Fit;
use super::*;

/// What the work may need, or why it may not. Whatever is not here is refused as well.
const IN_ISOLATES: &[(&str, Fit)] = &[
    ("alloc", Ok(())),
    ("io.clock", Ok(())),
    ("io.term", Ok(())),
    ("lock", Err("and a mutex never goes into one; ask the caller for what it guards with `isolate.outside`")),
    ("io", Err("so ask for that before, and lend what came")),
    ("suspend", Ok(())),
    ("par", Err("whose threads a trap would leave behind; start isolates in the items instead")),
    ("ffi", Err("and a trap would leave what C holds as it is")),
];

/// What work that waits may need besides. Whatever it opens is closed with it, and nothing in it starts a thread, see `starts_tasks`.
const IN_WAITING: &[(&str, Fit)] = &[("io", Ok(())), ("par", Ok(()))];

/// What work that waits may take along by `move`, since a trap can close it.
const TAKEN_ALONG: &[&str] = &["net.conn", "fs.file", "fs.appended", "proc.child"];

const ONLY_ASKED: &str = "write `isolate.outside(f)` right among what the work of an `await isolate.run` takes";

const SUCH_AS: &str = "such as `isolate.run(mb(16), ms(500), page, r)` for `page(r)`";

impl Cx<'_> {
    pub(super) fn isolate(&mut self, sig: &Sig, types: Vec<Ty>, args: &[ast::Arg], want: Option<&Ty>, at: Span, marks: Marks) -> Ex {
        let [most, within, f, given @ ..] = args else {
            return self.no_work("E0105", at, "`isolate.run` takes a limit in bytes, one in time, the name of a function, and what that takes", SUCH_AS);
        };
        if let Err(bad) = self.work_named(&f.value) {
            return bad;
        }
        let mut taken = vec![];
        let start = self.diags.len();
        self.frames.push(Frame { ret: Returns::Undecided(None), lends: None, fails: vec![], needs: vec![], gathers: Gathers::Everything, loops: vec![], yields: None, locked: false });
        self.scopes.push(Vec::new());
        let nurseries = std::mem::take(&mut self.nurseries);
        let first = self.locals.len();
        for a in given {
            if let ExprKind::Unary(UnOp::Move, e) = &a.value.kind && let ExprKind::Name(n) = &e.kind && let Some(i) = self.find(n) && TAKEN_ALONG.iter().any(|t| self.locals[i].ty.is(t)) {
                taken.push((i, self.take_along(i), a.value.at));
            }
        }
        let around = std::mem::replace(&mut self.asked, given.iter().map(|a| a.value.at).collect());
        let mut call = self.call(&f.value, given, want, Span { start: f.value.at.start, ..at }, Marks { handled: true, wait: Wait::No, front: at });
        self.asked = around;
        let waits = self.frame().needs.iter().any(|n| pauses(n));
        if let ExKind::Call { wait, .. } = &mut call.kind && waits {
            *wait = Wait::Inside;
        }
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
        // The `await` stands in front of `isolate.run`.
        let kept = self.diags.split_off(start);
        self.diags.extend(kept.into_iter().filter(|d| d.code != "E0701" || d.at != call.at));
        let mut parts = Vec::new();
        call.walk(&mut |e| parts.push(e));
        let leads = self.leads(&parts);
        let allowed = [if waits { IN_WAITING } else { &[] }, IN_ISOLATES].concat();
        needs.retain(|n| {
            let why = self.unfit(&allowed, n);
            if let Some(why) = why {
                self.say("E0715", f.value.at, format!("the work of an isolate needs {}, {why}{}", quoted(n), if vouched(n) { &leads } else { "" }));
            }
            why.is_none()
        });
        for a in given {
            let moved = matches!(a.value.kind, ExprKind::Unary(UnOp::Move, _));
            let (why, hint) = match (a.mutable, moved) {
                (true, _) => ("would leave this half changed", "let the work give back what is new"),
                (false, true) if taken.iter().any(|t| t.2 == a.value.at) => {
                    if waits {
                        continue;
                    }
                    ("would lose this", "only work that waits can take it along")
                }
                (false, true) => ("would lose this", "`copy` it, or let the work read it; only a `net.conn`, an `fs.file`, an `fs.appended` or a `proc.child` can go along"),
                (false, false) => continue,
            };
            return self.no_work("E0714", a.value.at, &format!("an isolate only reads what is outside, since a trap {why}"), hint);
        }
        if self.w.class(&call.ty) == Class::View || call.lends(self.w).is_some() {
            return self.no_work("E0714", call.at, &format!("the work only lends its `{}`, and what comes out of an isolate is copied there", call.ty), "let it give a `copy`");
        }
        self.crosses(&call.ty, call.at, "what the work gives");
        fails.iter().for_each(|ty| self.crosses(ty, call.at, "what the work fails with"));
        let (mut lent, mut outside): (Vec<(usize, Span)>, _) = (vec![], vec![]);
        let bare = if let ExKind::Try(call) = &call.kind { call } else { &call };
        if let ExKind::Call { args, .. } = &bare.kind {
            for (_, a) in args {
                match asks(a) {
                    Some(f) => outside.push(f.clone()),
                    None => a.walk(&mut |e| if let ExKind::Local(i) = e.kind && i < first && !lent.iter().any(|l| l.0 == i) { lent.push((i, e.at)) }),
                }
            }
        }
        if let (false, [f, ..]) = (waits, &outside[..]) {
            return self.no_work("E0714", f.at, "this work never waits, and only work that does can ask what is outside of it", "let the function say `suspend`, and take a function that does");
        }
        for (i, at) in lent {
            let Local { name, ty, .. } = self.locals[i].clone();
            self.crosses(&ty, at, &format!("`{name}`"));
        }
        let (at_work, ret) = (call.at, call.ty.clone());
        let body = hir::Block { at: at_work, end: Span { start: at_work.end, ..at_work }, stmts: vec![], value: Some(Box::new(call)), ty: ret.clone() };
        // What the functions outside change is lent to them through the work.
        let changed: Vec<(Mode, usize)> = outside.iter().filter_map(|f| if let ExKind::Closure { captures, .. } = &f.kind { Some(captures) } else { None }).flatten().copied().collect();
        let mode = if !taken.is_empty() { Mode::Move } else if !changed.is_empty() { Mode::Mut } else { Mode::Read };
        let ty = FnTy { pointer: false, mode, params: vec![], ret, fails, needs: Some(needs) };
        let captures = taken.iter().map(|t| (Mode::Move, t.0)).chain(changed).collect();
        let work = Ex { at: at_work, ty: Ty::Fn(Arc::new(ty)), kind: ExKind::Closure { captures, params: taken.iter().map(|t| t.1).collect(), locals: (first, self.locals.len()), body } };
        let mut sig = sig.clone();
        if waits {
            let (name, own, ty) = &mut sig.params[2];
            sig.needs.iter_mut().filter(|n| *n == name).for_each(|n| *n = format!("{WAITS}{n}"));
            (*own, *ty) = (mode, ty.clone().passed(mode));
        } else if marks.wait != Wait::No {
            // Another thread may do the work meanwhile.
            sig.needs.extend(["suspend", "par"].map(String::from));
        }
        for f in &outside {
            for n in self.does(f).1 {
                self.need(&n, f.at, "the function that the work asks");
            }
        }
        self.through(&sig, Make::Fn("isolate".into()), types, &[most.clone(), within.clone(), f.clone()], Some((2, work)), want, at, marks)
    }

    /// `isolate.outside(f)`: a function for the work that waits while `f` runs on this side of the border.
    pub(super) fn outside(&mut self, args: &[ast::Arg], want: Option<&Ty>, at: Span) -> Ex {
        let Some(place) = self.asked.iter().position(|a| *a == at) else {
            return self.no_work("E0714", at, "`isolate.outside` is for the work of an isolate, and says that `f` stays with the caller", ONLY_ASKED);
        };
        self.asked.remove(place);
        let [f] = args else {
            return self.no_work("E0105", at, "`isolate.outside` takes one function", ONLY_ASKED);
        };
        let first = self.locals.len();
        let f = self.expr(&f.value, want);
        let Ty::Fn(ty) = &f.ty else {
            return if f.ty == Ty::Never { f } else { self.no_work("E0110", f.at, &format!("`isolate.outside` takes a function, and this is a `{}`", f.ty), ONLY_ASKED) };
        };
        let ty = ty.clone();
        let written = matches!(f.kind, ExKind::Closure { .. });
        match ty.mode {
            Mode::Read => {}
            Mode::Mut if written => {}
            Mode::Mut => return self.no_work("E0714", f.at, "this function changes what it has with it, so what that is has to be seen here", "write a closure that calls it: `isolate.outside(fn[mut f](q: …) { … f(q) })`"),
            Mode::Move => return self.no_work("E0714", f.at, "the work may ask any number of times, and this function runs once", "let it change what it takes, by `mut`, or `copy` it"),
        }
        for (mode, asked) in &ty.params {
            if *mode != Mode::Read {
                return self.no_work("E0714", f.at, "a question is only lent, since what is in the isolate goes when that ends", "take it to read, and `copy` what stays outside");
            }
            self.crosses(asked, f.at, "the question");
        }
        if self.w.class(&ty.ret) == Class::View || !self.w.copyable(&ty.ret, &self.generics) {
            return self.no_work("E0714", f.at, &format!("an answer is copied into the isolate, and a `{}` cannot be", ty.ret), "answer with what the work wants to know of it");
        }
        self.crosses(&ty.ret, f.at, "the answer");
        let (fails, needs) = self.does(&f);
        fails.iter().for_each(|ty| self.crosses(ty, f.at, "what it fails with"));
        let pause = || vec!["suspend".to_string()];
        let inner = FnTy { pointer: false, needs: Some([needs, pause()].concat()), fails: fails.clone(), ..(*ty).clone() };
        let outer = FnTy { needs: Some(pause()), ..inner.clone() };
        let mut sig = Sig { kind: FnKind::Plain, name: "outside".into(), generics: self.generics.clone(), params: vec![("f".into(), ty.mode, Ty::Fn(Arc::new(inner)))], ret: ty.ret.clone(), lends: None, from: vec![], fails: fails.clone(), fails_like: vec![], needs: pause() };
        let captures = if let ExKind::Closure { captures, .. } = &f.kind { captures.clone() } else { vec![] };
        let (mut given, mut params) = (vec![(ty.mode, f)], vec![]);
        for (_, asked) in &ty.params {
            self.locals.push(Local { name: "asked".into(), at, ty: asked.clone(), origin: Origin::Ref { mutable: false } });
            params.push(self.locals.len() - 1);
            given.push((Mode::Read, Ex { at, ty: asked.clone(), kind: ExKind::Local(self.locals.len() - 1) }));
            sig.params.push((String::new(), Mode::Read, asked.clone()));
        }
        let mut call = Ex { at, ty: ty.ret.clone(), kind: ExKind::Call { callee: Callee::Fn("isolate".into(), "outside".into(), Arc::new(sig)), types: self.generics.iter().map(|g| Ty::Param(g.name.text.clone())).collect(), args: given, fails: fails.clone(), wait: Wait::Inside, heap: false } };
        if !fails.is_empty() {
            call = Ex { at, ty: ty.ret.clone(), kind: ExKind::Try(Box::new(call)) };
        }
        let body = hir::Block { at, end: Span { start: at.end, ..at }, stmts: vec![], value: Some(Box::new(call)), ty: ty.ret.clone() };
        Ex { at, ty: Ty::Fn(Arc::new(outer)), kind: ExKind::Closure { captures, params, locals: (first, self.locals.len()), body } }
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
        let Some(why) = self.w.stays_out(peel(ty), &self.generics) else { return };
        let told = |p: &str| if self.generics.iter().any(|g| g.name.text == p) {
            format!("write `[{p}: {CROSSES}]`, and whoever calls this gives a type that may")
        } else {
            format!("let the type of `{p}` say what it fails with")
        };
        let hint = if let Ty::Param(p) = peel(ty) { Some(told(p)) } else { None };
        let said = self.say("E0714", at, format!("{what}, a `{ty}`, does not cross the border of an isolate: {why}"));
        hint.into_iter().for_each(|h| { said.hint(h); });
    }
}

/// Every call and block that the program may come to from `body`, however far down, with the function that it is in. What work
/// asks of a function outside is done there, so without `with_asked` that of `body` is left out. Then `body` is such work, and
/// what it calls was made in there too, but for pointers.
fn reached<'a>(p: &'a Program, body: &'a hir::Block, with_asked: bool, see: &mut dyn FnMut(&str, &[&'a Ex], &[&'a hir::St])) {
    let fns = by_name(p);
    let known = |f: &str| called(&fns, apart(f).1, |of| of == apart(f).0).map(|f| f.0).collect::<Vec<_>>();
    // A pointer may be any of its type that a program makes.
    let named: Vec<(&str, &Ty)> = bodies(p).flat_map(|b| b.exprs()).chain(p.consts.iter().map(|c| &c.2)).filter_map(|e| if let ExKind::FnName(f) = &e.kind && may_start(&e.ty) { Some((&**f, &e.ty)) } else { None }).collect();
    let (mut seen, mut todo) = (vec![false; p.fns.len()], vec![(String::new(), body)]);
    while let Some((of, b)) = todo.pop() {
        let (mut all, mut statements) = (b.exprs(), b.statements());
        // One further down is outside of an isolate within this one, and so still in here.
        if !with_asked && std::ptr::eq(b, body) {
            let apart: Vec<Span> = all.iter().filter_map(|e| asked(e)).map(|f| f.at).collect();
            let here = |at: Span| !apart.iter().any(|a| a.start <= at.start && at.end <= a.end);
            all.retain(|e| here(e.at));
            statements.retain(|s| here(s.at));
        }
        let mut found: Vec<usize> = vec![];
        for inner in &all {
            let held = match &inner.kind {
                ExKind::FnName(_) => None,
                ExKind::Call { callee: Callee::Value(held), .. } if with_asked => Some(&held.ty),
                _ => Some(&inner.ty).filter(|ty| matches!(peel(ty), Ty::Fn(f) if f.pointer) && may_start(ty)),
            };
            found.extend(held.iter().flat_map(|held| named.iter().filter(|(_, ty)| alike(ty, held))).flat_map(|(f, _)| known(f)));
            match &inner.kind {
                ExKind::Call { callee, .. } => found.extend(meant(&fns, callee)),
                ExKind::FnName(f) => found.extend(known(f)),
                _ => {}
            }
        }
        todo.extend(found.into_iter().filter(|f| !std::mem::replace(&mut seen[*f], true)).map(|f| (format!(" in `{}`", p.fns[f].name), &p.fns[f].body)));
        see(&of, &all, &statements);
    }
}

/// Whether a function of this type may have something to do with tasks or threads. One that does not say what it needs may.
fn may_start(ty: &Ty) -> bool {
    matches!(peel(ty), Ty::Fn(f) if f.needs.as_ref().is_none_or(|needs| needs.iter().any(|n| n == "par" || pauses(n))))
}

/// The function outside, if this is the call of it that `Cx::outside` made.
pub fn asked(e: &Ex) -> Option<&Ex> {
    match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if module == "isolate" && name == "outside" => Some(&args[0].1),
        _ => None,
    }
}

/// The function outside that an argument of some work asks, if it is one that does.
pub(super) fn asks(e: &Ex) -> Option<&Ex> {
    let ExKind::Closure { body: hir::Block { value: Some(value), .. }, .. } = &e.kind else { return None };
    asked(if let ExKind::Try(call) = &value.kind { call } else { value })
}

fn is_asked(e: &Ex) -> bool {
    matches!(&e.kind, ExKind::Call { callee: Callee::Fn(module, name, _), .. } if module == "proc" && name == "asked")
}

/// Where work of an isolate that waits would start a task, share out a loop or wait for a signal, and what stands there. A
/// trap has one task to end, which is the one that trapped.
pub(super) fn starts_tasks(p: &Program) -> Vec<(usize, Span, String)> {
    let mut out = vec![];
    for (i, e) in bodies(p).enumerate().flat_map(|(i, b)| b.exprs().into_iter().map(move |e| (i, e))) {
        let Some(Ex { kind: ExKind::Closure { body, .. }, .. }) = isolates(e).filter(|work| work.ty.waits()) else { continue };
        reached(p, body, false, &mut |of, all, statements| {
            for inner in all {
                match &inner.kind {
                    ExKind::Spawn { times, .. } => out.push((i, e.at, format!("{}{of}, which a trap would leave running", if *times == 1 { "`spawn`" } else { "`await par for`" }))),
                    _ if is_asked(inner) => out.push((i, e.at, format!("`proc.asked`{of}, and whether the program is asked to end is not for one part of it"))),
                    _ => {}
                }
            }
            out.extend(statements.iter().filter(|s| matches!(s.kind, StKind::Par { .. })).map(|_| (i, e.at, format!("`par for`{of}, which a trap would leave running"))));
        });
    }
    out.dedup();
    out
}

/// Where the items of an `await par for` would wait for a signal. Only the tasks of the first thread hear of one.
pub(super) fn asked_by_items(p: &Program) -> Vec<(usize, Span)> {
    let mut out = vec![];
    for (i, s) in bodies(p).enumerate().flat_map(|(i, b)| b.statements().into_iter().map(move |s| (i, s))) {
        let StKind::AwaitPar { run, .. } = &s.kind else { continue };
        let run = if let ExKind::Try(run) = &run.kind { run } else { run };
        let ExKind::Nursery { body, .. } = &run.kind else { unreachable!("see `hands`") };
        reached(p, body, true, &mut |_, all, _| out.extend(all.iter().filter(|e| is_asked(e)).map(|_| (i, s.at))));
    }
    out.dedup();
    out
}

/// Whether a pointer of the one type may be one of the other, for all that a type parameter may stand for.
fn alike(a: &Ty, b: &Ty) -> bool {
    match (peel(a), peel(b)) {
        (Ty::Param(_), _) | (_, Ty::Param(_)) => true,
        (Ty::Named(a, of), Ty::Named(b, with)) => a == b && of.iter().zip(with).all(|(a, b)| alike(a, b)),
        (Ty::Fn(a), Ty::Fn(b)) => a.params.len() == b.params.len() && a.params.iter().zip(&b.params).all(|(a, b)| alike(&a.1, &b.1)) && alike(&a.ret, &b.ret),
        (a, b) => a == b,
    }
}
