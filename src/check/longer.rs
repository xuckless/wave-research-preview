//! What is written out although the language has a word for it. `check --fix` writes the shorter one.

use super::*;

impl Cx<'_> {
    fn longer(&mut self, at: Span, short: &str, edits: Vec<Edit>) {
        self.say("longer", at, format!("`{short}` says the same")).fix(Fixer::Mechanical, "write that", edits);
    }

    /// A `catch` in a `test` that does nothing but end it.
    pub(super) fn caught_in_test(&mut self, at: Span, inner: &Expr, name: &Name, body: &ast::Block) {
        let told = |e: &Expr| match &e.kind {
            ExprKind::Bool(false) => true,
            ExprKind::Binary(BinOp::Eq, a, b) => matches!((&a.kind, &b.kind), (ExprKind::Str(a), ExprKind::Str(b)) if b.is_empty()
                && matches!(&a[..], [Part::Expr(Expr { kind: ExprKind::Name(n), .. })] if *n == name.text)),
            _ => false,
        };
        let ends = match body.stmts.iter().map(|s| &s.kind).collect::<Vec<_>>()[..] {
            [StmtKind::Return(None)] => true,
            [StmtKind::Assert(e)] | [StmtKind::Assert(e), StmtKind::Return(None)] => told(e),
            _ => false,
        };
        if ends && self.ends_test() {
            self.longer(at, "try f()", vec![Edit::before(inner.at, "try "), Edit::Replace(Span { start: inner.at.end, end: body.end.end, ..at }, String::new())]);
        }
    }
}
