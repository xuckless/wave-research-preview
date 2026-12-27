//! What the spec lists under "Later". It is refused by name, never half-built.

use crate::ast::{ItemKind, Path};
use crate::diag::{Class, Diag, Edit};
use crate::lex::{Tok, Token};
use crate::source::{Part, Source, short};

/// A keyword that no feature of today has, and what to say.
pub(crate) const LATER: &[(&str, &str)] = &[("interrupt", "interrupts")];

pub fn later(toks: &[Token]) -> Vec<Diag> {
    let hit = |(word, what): &(&'static str, &str)| {
        let first = toks.iter().find(|t| t.tok == Tok::Sym(word))?;
        Some(Diag::new("E0001", first.at, format!("not in 0.3: {what}")))
    };
    LATER.iter().filter_map(hit).collect()
}

/// Imports that nothing in the file needs.
pub fn unused(source: &Source, Part { file, toks, names, .. }: &Part) -> Vec<Diag> {
    // One of the program's own may have a type of its name, which is written alone.
    let used = |m: &str, own: bool| toks.windows(3).any(|w| match &w[1].tok {
        Tok::Name(n) => ![Tok::Sym("import"), Tok::Sym(".")].contains(&w[0].tok) && (n == m && (own || w[2].tok == Tok::Sym(".")) || n.strip_suffix("_err") == Some(m)),
        // Text may call something between its braces.
        Tok::Str(s) => s.contains(&format!("{m}.")) || own && s.contains(m),
        Tok::Sym(_) | Tok::Raw(_) | Tok::Int(_) | Tok::Float(_) | Tok::Char(_) | Tok::Newline | Tok::End => false,
    });
    let own = |p: &Path| names.contains_key(short(&p.text()));
    // A call of a method does not name the module of its interface.
    let calls = |p: &Path| {
        let items = source.parts.iter().filter(|m| own(p) && Some(&m.module) == names.get(short(&p.text()))).flat_map(|m| &m.file.items);
        let mut heads = items.filter_map(|i| if let ItemKind::Interface(_, heads) = &i.kind { Some(heads) } else { None }).flatten();
        heads.any(|h| toks.iter().any(|t| t.tok == Tok::Name(h.name.text.clone())))
    };
    file.imports.iter().filter(|p| !used(short(&p.text()), own(p)) && !calls(p)).map(|p| {
        let mut d = Diag::new("unused", p.at, format!("nothing here uses `{}`", p.text()));
        // With the import of a module goes whatever is checked in its file.
        let class = if own(p) { Class::Semantic } else { Class::Mechanical };
        d.fix(class, "leave the import out", vec![Edit::RemoveImport(p.at, p.text())]);
        d
    }).collect()
}
