//! `par for`: a loop whose items run on several cores. Its body is a function of the item that takes nothing along.

use super::*;

/// What a body may need, or why it may not. Whatever is not here is refused as well: its name stands for what a caller
/// passes in, and that may be anything.
const IN_ITEMS: &[(&str, Result<(), &str>)] = &[
    ("alloc", Ok(())),
    ("par", Ok(())),
    ("io.clock", Ok(())),
    ("io.term", Ok(())),
    // All the rest of it.
    ("io", Err("so ask for that before the loop, and let the items use what came")),
    ("suspend", Err("which would hold up a whole core; tasks wait, so start them in a nursery")),
    ("ffi", Err("and C may not be ready for several calls at the same time")),
];

/// Library functions that lend pieces of which no two overlap. All others that loops go over give one after the other.
const PIECES: &[(&str, &str)] = &[("slice", "chunks")];

impl Cx<'_> {
    pub(super) fn par(&mut self, binds: &[Bind], seq: &Expr, body: &ast::Block, at: Span) -> StKind {
        self.need("par", at, "`par for`");
        let (seq, items) = self.sequence(binds, seq);
        let pieces = matches!(&seq.kind, ExKind::Call { callee: Callee::Fn(m, n, _), .. } if PIECES.contains(&(m, n)));
        if (seq.opens().is_some() || peel(&seq.ty).is("items")) && !pieces {
            self.say("E0711", seq.at, "this gives one item after the other, and a `par for` needs all of them at once".into()).hint("loop over a list, a range, a map or `chunks`; `collect` makes a list");
        }
        self.frames.push(Frame { ret: Returns::Item, lends: None, fails: vec![], needs: vec![], gathers: Gathers::Everything, loops: vec![], yields: None });
        self.scopes.push(Vec::new());
        let nurseries = std::mem::take(&mut self.nurseries);
        let first = self.locals.len();
        let params: Vec<usize> = items.into_iter().map(|(name, ty, origin)| self.declare(name, ty, origin)).collect();
        let body = self.block(body, Some(&unit()));
        self.nurseries = nurseries;
        self.scopes.pop();
        let Frame { fails, needs, .. } = self.frames.pop().unwrap();
        for n in &needs {
            if let Some(why) = self.unfit(n) {
                self.say("E0712", at, format!("the body of this `par for` needs `{n}`, {why}"));
            }
            self.need(n, at, "the body of this `par for`");
        }
        fails.iter().for_each(|ty| self.may_fail(ty, at));
        let mode = |i: &usize| if self.locals[*i].origin == (Origin::Ref { mutable: true }) { Mode::Mut } else { Mode::Read };
        let ty = FnTy { pointer: false, mode: Mode::Read, params: params.iter().map(|i| (mode(i), self.locals[*i].ty.clone())).collect(), ret: unit(), fails, needs: Some(needs) };
        let kind = ExKind::Closure { captures: vec![], params, locals: (first, self.locals.len()), body };
        StKind::Par { seq, item: Ex { at, ty: Ty::Fn(Rc::new(ty)), kind } }
    }

    /// Why a body may not need `n`. A method that a bound names does at most what its interface says.
    fn unfit(&self, n: &str) -> Option<&'static str> {
        if let Some(row) = IN_ITEMS.iter().find(|row| covers(row.0, n)) {
            return row.1.err();
        }
        let method = passed(n).split_once('.').and_then(|(own, name)| {
            let bounds = self.generics.iter().filter(|g| g.name.text == own).flat_map(|g| &g.bounds);
            bounds.map(ast::Path::text).find_map(|b| self.w.interfaces.get(&b)?.iter().find(|s| s.name == name).cloned())
        });
        match method {
            Some(sig) => sig.needs.iter().filter(|n| !sig.params.iter().any(|p| p.0 == passed(n))).find_map(|n| self.unfit(n)),
            None => Some("and nothing says what that does; write `needs { … }` in its type"),
        }
    }
}
