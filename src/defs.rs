//! Definitions: what code is named by, instead of lines.

use crate::ast::{File, ItemKind, Span};

pub struct Def {
    /// `bank.withdraw`, `bank.shape for square`, `bank.shape for square.area` or `bank.test "overdrawn"`, and
    /// `geo.shapes.area` in the file `geo/shapes.wave`.
    pub name: String,
    pub at: Span,
    /// With its braces, for a function or a test.
    pub body: Option<Span>,
}

impl Def {
    pub fn source<'a>(&self, src: &'a str) -> &'a str {
        &src[self.at.start..self.at.end]
    }

    /// Everything but the body.
    pub fn head<'a>(&self, src: &'a str) -> &'a str {
        src[self.at.start..self.body.map_or(self.at.end, |b| b.start)].trim_end()
    }
}

/// Every definition in a file. A method lies inside its `impl`, and follows it.
pub fn all(module: &str, file: &File) -> Vec<Def> {
    let mut out = Vec::new();
    for item in &file.items {
        let name = match &item.kind {
            ItemKind::Type(t) => t.name.text.clone(),
            ItemKind::Const(name, ..) | ItemKind::Interface(name, _) => name.text.clone(),
            ItemKind::Fn(f) => f.head.name.text.clone(),
            ItemKind::ExternC(_, f) => f.head.name.text.clone(),
            ItemKind::Test(name, _) => format!("test \"{name}\""),
            ItemKind::Impl { interface, target, .. } => format!("{} for {}", interface.text(), target.name()),
        };
        let body = match &item.kind {
            ItemKind::Fn(f) => Some(f.body.at),
            ItemKind::Test(_, body) => Some(body.at),
            ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Interface(..) | ItemKind::Impl { .. } | ItemKind::ExternC(..) => None,
        };
        out.push(Def { name: format!("{module}.{name}"), at: item.at, body });
        if let ItemKind::Impl { fns, .. } = &item.kind {
            out.extend(fns.iter().map(|f| Def { name: format!("{module}.{name}.{}", f.head.name.text), at: f.at, body: Some(f.body.at) }));
        }
    }
    out
}

/// The innermost definition around `at`.
pub fn around(defs: &[Def], at: Span) -> Option<&Def> {
    defs.iter().filter(|d| d.at.start <= at.start && at.end <= d.at.end).min_by_key(|d| d.at.end - d.at.start)
}

/// The one definition called `name`.
pub fn named<'a>(defs: &'a [Def], name: &str) -> Result<&'a Def, String> {
    let mut found = defs.iter().filter(|d| d.name == name);
    match (found.next(), found.next()) {
        (Some(def), None) => Ok(def),
        _ => {
            let meant = defs.iter().find(|d| d.name.strip_suffix(name).is_some_and(|module| module.ends_with('.') && !module.contains(' ')));
            let how = meant.map_or(String::new(), |d| format!("; its full name is `{}`", d.name));
            Err(format!("there is not exactly one `{name}` here{how}"))
        }
    }
}

/// The same text has the same number, on every machine and in every version.
pub fn number(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

pub fn hash(text: &str) -> String {
    format!("h:{:016x}", number(text))
}

/// Where `part` occurs in `whole`, also where two of them share letters.
pub fn places<'a>(whole: &'a str, part: &'a str) -> impl Iterator<Item = usize> + 'a {
    whole.char_indices().map(|c| c.0).filter(move |i| whole[*i..].starts_with(part))
}
