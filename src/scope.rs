//! What the spec lists under "Later". It is refused by name, never half-built.

use crate::diag::Diag;
use crate::lex::{Tok, Token};

enum Next {
    Anything,
    Sym(&'static str),
    Name,
}

/// A keyword, what must follow it to mean the later feature, and what to say.
const LATER: &[(&str, Next, &str)] = &[
    ("await", Next::Anything, "`await`: file and terminal io block in 0.1, so call them without it"),
    ("nursery", Next::Anything, "tasks"),
    ("access", Next::Anything, "`access fn`"),
    ("iter", Next::Anything, "`iter fn`"),
    ("yield", Next::Anything, "`yield`"),
    ("interrupt", Next::Anything, "interrupts"),
    ("audit", Next::Anything, "`audit` clauses"),
    ("par", Next::Anything, "`par`"),
    ("all", Next::Name, "`all`"),
    ("any", Next::Name, "`any` as a quantifier"),
    ("extern", Next::Sym("fn"), "exported functions"),
    ("extern", Next::Sym("struct"), "C struct layouts"),
    ("move", Next::Sym("fn"), "`move fn`"),
];

pub fn later(toks: &[Token]) -> Vec<Diag> {
    let hit = |(word, next, what): &(&'static str, Next, &str)| {
        let i = toks.windows(2).position(|w| {
            w[0].tok == Tok::Sym(word)
                && match next {
                    Next::Anything => true,
                    Next::Sym(s) => w[1].tok == Tok::Sym(s),
                    Next::Name => matches!(w[1].tok, Tok::Name(_)),
                }
        })?;
        Some(Diag::new("E0001", toks[i].at, format!("not in 0.1: {what}")))
    };
    LATER.iter().filter_map(hit).collect()
}
