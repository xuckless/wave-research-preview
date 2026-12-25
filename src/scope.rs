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
    ("await", Next::Sym("par"), "`await par for`"),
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
        Some(Diag::new("E0001", toks[i].at, format!("not in 0.2: {what}")))
    };
    LATER.iter().filter_map(hit).collect()
}

/// Library types that need no import to be named, and so do not show that theirs is used.
const TYPES_OF: &[(&str, &[&str])] = &[("fs", &["file", "temp_file", "fs_err", "entry_kind", "dir_entry"]), ("net", &["conn", "reading", "writing", "listener", "net_err"]), ("rand", &["repeatable"]), ("env", &["env_err"])];

/// Imports that nothing in the file needs.
pub fn unused(file: &File, toks: &[Token]) -> Vec<Diag> {
    let types = |m: &str| TYPES_OF.iter().find(|t| t.0 == m).map_or(&[][..], |t| t.1);
    let used = |m: &str| toks.windows(3).any(|w| match &w[1].tok {
        Tok::Name(n) => w[0].tok != Tok::Sym("import") && (n == m && w[2].tok == Tok::Sym(".") || types(m).contains(&n.as_str())),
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
