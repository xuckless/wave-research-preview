//! `par for`: a loop whose items run on several cores. Its body is a function of the item that takes nothing along.

use super::*;

/// Whether something may be needed, or why not.
pub(super) type Fit = Result<(), &'static str>;

/// What the body of a plain loop may need, or why it may not. One that may wait can do io as well. Whatever is not here is refused as well: its name stands for what a caller
/// passes in, and that may be anything.
const IN_ITEMS: &[(&str, Fit)] = &[
    ("alloc", Ok(())),
    ("par", Ok(())),
    // Items share what a mutex holds.
    ("lock", Ok(())),
    ("io.clock", Ok(())),
    ("io.term", Ok(())),
    // All the rest of it.
    ("io", Err("so ask for that before the loop, and let the items use what came")),
    ("suspend", Err("which would hold up a whole core; tasks wait, so start them in a nursery")),
    (THREADS, Ok(())),
    ("ffi", Err("and C may not be ready for several calls at the same time")),
];

/// What the body of an `await par for` may need besides.
const IN_WAITING: &[(&str, Fit)] = &[("suspend", Ok(())), ("io", Ok(()))];

/// Library functions that lend pieces of which no two overlap. All others that loops go over give one after the other.
const PIECES: &[(&str, &str)] = &[("slice", "chunks")];

impl Cx<'_> {
    pub(super) fn par(&mut self, across: Across, binds: &[Bind], seq: &Expr, body: &ast::Block, at: Span) -> StKind {
        self.need("par", at, "`par for`");
        let (seq, items) = self.sequence(across, binds, seq);
        let pieces = matches!(&seq.kind, ExKind::Call { callee: Callee::Fn(m, n, _), .. } if PIECES.contains(&(m, n)));
        if (seq.opens().is_some() || peel(&seq.ty).is("items")) && !pieces {
            self.say("E0711", seq.at, "this gives one item after the other, and a `par for` needs all of them at once".into()).hint("loop over a list, a range, a map or `chunks`; `collect` makes a list");
        }
        let waits = across == Across::AwaitPar;
        // What the tasks of a loop that waits share lies outside them.
        let mut hidden = |ty, origin| self.hidden(ty, origin, at);
        let shared = waits.then(|| {
            let next = hidden(Ty::of("atomic", Ty::named("i64")), Origin::Owned { mutable: false });
            let over: Vec<usize> = match &seq.kind {
                ExKind::Range(a, _) => (0..2).map(|_| hidden(a.ty.clone(), Origin::Owned { mutable: false })).collect(),
                _ => vec![hidden(peel(&seq.ty).clone(), Origin::Ref { mutable: binds.iter().any(|b| b.mutable) })],
            };
            (next, over, hidden(Ty::named("nursery"), Origin::Ref { mutable: false }))
        });
        self.frames.push(Frame { ret: Returns::Item(across), lends: None, fails: vec![], needs: vec![], gathers: Gathers::Everything, loops: vec![], yields: None, locked: false });
        self.scopes.push(Vec::new());
        let nurseries = std::mem::take(&mut self.nurseries);
        let first = self.locals.len();
        let params: Vec<usize> = items.into_iter().map(|(name, ty, origin)| self.declare(name, ty, origin)).collect();
        let body = self.block(body, Some(&unit()));
        self.nurseries = nurseries;
        self.scopes.pop();
        self.of_c(&body, first);
        let Frame { fails, needs, .. } = self.frames.pop().unwrap();
        let allowed = [if waits { IN_WAITING } else { &[] }, IN_ITEMS].concat();
        for n in &needs {
            if let Some(why) = self.unfit(&allowed, n) {
                let (what, leads) = (quoted(n), if vouched(n) { self.leads(&body.exprs()) } else { String::new() });
                self.say("E0712", at, format!("the body of this `par for` needs {what}, {why}{leads}"));
            }
            self.need(n, at, "the body of this `par for`");
        }
        fails.iter().for_each(|ty| self.may_fail(ty, at));
        if let Some((next, over, name)) = shared {
            self.need("suspend", at, "`await par for`");
            self.need("alloc", at, "`await par for`, which has a frame for each task that takes part,");
            let run = self.hands((next, &over, name), &seq, params, (first, self.locals.len()), body, (fails, needs), at);
            return StKind::AwaitPar { seq, over, next, run };
        }
        let mode = |i: &usize| if self.locals[*i].origin == (Origin::Ref { mutable: true }) { Mode::Mut } else { Mode::Read };
        let ty = FnTy { pointer: false, mode: Mode::Read, params: params.iter().map(|i| (mode(i), self.locals[*i].ty.clone())).collect(), ret: unit(), fails, needs: Some(needs) };
        let kind = ExKind::Closure { captures: vec![], params, locals: (first, self.locals.len()), body };
        StKind::Par { seq, item: Ex { at, ty: Ty::Fn(Arc::new(ty)), kind } }
    }

    /// Several items may read what lies outside. C that may run on several threads wants an object of its own on each, and what
    /// only reads it here may let C change it.
    fn of_c(&mut self, body: &hir::Block, first: usize) {
        let held = |ty: &Ty| self.w.inside(peel(ty)).iter().any(|n| n == "cptr");
        let mut found: Vec<(usize, Span)> = Vec::new();
        for e in body.exprs() {
            if let ExKind::Local(i) = e.kind && i < first && held(&self.locals[i].ty) && !found.iter().any(|f| f.0 == i) {
                found.push((i, e.at));
            }
        }
        for (i, at) in found {
            let name = self.locals[i].name.clone();
            self.say("E0710", at, format!("`{name}` is from outside the `par for` and has something of C in it, which other items could use at the same time")).hint("make one in each item, or go over a list of them with `mut`");
        }
    }

    pub(super) fn hidden(&mut self, ty: Ty, origin: Origin, at: Span) -> usize {
        self.locals.push(Local { name: "shared".into(), at, ty, origin });
        self.locals.len() - 1
    }

    /// The nursery that runs an `await par for`.
    fn hands(&mut self, (next, over, name): (usize, &[usize], usize), seq: &Ex, binds: Vec<usize>, locals: (usize, usize), body: hir::Block, (fails, needs): (Vec<Ty>, Vec<String>), at: Span) -> Ex {
        let end = body.end;
        let ex = |ty: &Ty, kind| Ex { at: seq.at, ty: ty.clone(), kind };
        let block = |kind| hir::Block { at, stmts: vec![St { at, kind }], end, value: None, ty: unit() };
        let (seq, changes) = match (&seq.kind, over) {
            (ExKind::Range(a, b), [from, to]) => (ex(&seq.ty, ExKind::Range(Box::new(ex(&a.ty, ExKind::Local(*from))), Box::new(ex(&b.ty, ExKind::Local(*to))))), vec![]),
            _ => (ex(peel(&seq.ty), ExKind::Local(over[0])), vec![(Mode::Mut, over[0])]),
        };
        let turns = Some(ex(&Ty::of("atomic", Ty::named("i64")), ExKind::Local(next)));
        let ty = FnTy { pointer: false, mode: Mode::Move, params: vec![], ret: unit(), fails: fails.clone(), needs: Some(needs) };
        let looped = block(StKind::For { binds, seq, body, turns });
        let task = Ex { at, ty: Ty::Fn(Arc::new(ty)), kind: ExKind::Closure { captures: changes, params: vec![], locals, body: looped } };
        // Items run at the same time, so a function that waits is called again while another call of it does.
        self.room_for_each([&task]);
        let spawn = Ex { at, ty: unit(), kind: ExKind::Spawn { nursery: name, task: Box::new(task), wait: Wait::No, times: hir::HANDS } };
        let certain = fails.is_empty();
        let run = Ex { at, ty: unit(), kind: ExKind::Nursery { name, size: None, within: None, body: block(StKind::Do(spawn)), fails } };
        if certain { run } else { Ex { at, ty: unit(), kind: ExKind::Try(Box::new(run)) } }
    }

    /// Why what `table` is about may not need `n`. A method that a bound names does at most what its interface says, and a
    /// parameter what its type does.
    pub(super) fn unfit(&self, table: &[(&str, Fit)], n: &str) -> Option<&'static str> {
        if let Some(row) = table.iter().find(|row| covers(row.0, n)) {
            return row.1.err();
        }
        if let Some(limit) = self.limit(n) {
            return limit.iter().find_map(|n| self.unfit(table, n));
        }
        let method = passed(n).split_once('.').and_then(|(own, name)| {
            let bounds = self.generics.iter().filter(|g| g.name.text == own).flat_map(|g| &g.bounds);
            bounds.map(ast::Path::text).find_map(|b| self.w.interfaces.get(&b)?.iter().find(|s| s.name == name).cloned())
        });
        match method {
            Some(sig) => sig.needs.iter().filter(|n| !sig.params.iter().any(|p| p.0 == passed(n))).find_map(|n| self.unfit(table, n)),
            None => Some("and nothing says what that does; write `needs { … }` in its type"),
        }
    }
}
