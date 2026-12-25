//! What the spec lists under "Later". It is refused by name, never half-built.

use crate::ast::File;
use crate::diag::{Class, Diag, Edit};
use crate::lex::{Tok, Token};

enum Next {
    Anything,
    Sym(&'static str),
}

/// A keyword, what must follow it to mean the later feature, and what to say.
const LATER: &[(&str, Next, &str)] = &[
    ("interrupt", Next::Anything, "interrupts"),
    ("extern", Next::Sym("fn"), "exported functions"),
];

pub fn later(toks: &[Token]) -> Vec<Diag> {
    let hit = |(word, next, what): &(&'static str, Next, &str)| {
        let i = toks.windows(2).position(|w| {
            w[0].tok == Tok::Sym(word)
                && match next {
                    Next::Anything => true,
                    Next::Sym(s) => w[1].tok == Tok::Sym(s),
                }
        })?;
        Some(Diag::new("E0001", toks[i].at, format!("not in 0.3: {what}")))
    };
    LATER.iter().filter_map(hit).collect()
}

/// Imports that nothing in the file needs.
pub fn unused(file: &File, toks: &[Token]) -> Vec<Diag> {
    let used = |m: &str| toks.windows(3).any(|w| match &w[1].tok {
        Tok::Name(n) => w[0].tok != Tok::Sym("import") && (n == m && w[2].tok == Tok::Sym(".") || n.strip_suffix("_err") == Some(m)),
        // Text may call something between its braces.
        Tok::Str(s) => s.contains(&format!("{m}.")),
        Tok::Sym(_) | Tok::Raw(_) | Tok::Int(_) | Tok::Float(_) | Tok::Char(_) | Tok::Newline | Tok::End => false,
    });
    file.imports.iter().filter(|p| !used(&p.text())).map(|p| {
        let mut d = Diag::new("unused", p.at, format!("nothing here uses `{}`", p.text()));
        d.fix(Class::Mechanical, "leave the import out", vec![Edit::RemoveImport(p.text())]);
        d
    }).collect()
}
