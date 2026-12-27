//! `wave.toml`, which holds facts and no logic, as sections of settings. What `[c]` says of the C library that a program calls
//! is read here, and what a package says of itself in `package.rs`.
//!
//! What this does not know is an error and never passed over, since a setting without effect looks like one that works.

use crate::ast::Span;
use crate::diag::{Diag, distance};
use crate::lex::unseen;
use crate::native;
use crate::paths;
use std::path::{Path, PathBuf};

pub const FILE: &str = "wave.toml";

/// How long a file of settings may be. It can come from anybody.
const LONGEST: u64 = 1 << 20;

/// Sections of a later version.
const LATER: &[&str] = &["target"];

/// Every section, and what each setting in it is. In `deps` each name is a package, whose own settings are those of `dep`.
const SETTINGS: &[(&str, &[(&str, Kind)])] = &[
    ("package", &[
        ("name", Kind::Text), ("version", Kind::Text), ("toolchain", Kind::Text), ("needs", Kind::List), ("public", Kind::List), ("trust", Kind::List),
        ("withdrawn", Kind::List), ("unsafe", Kind::Reasons), ("calls", Kind::Number),
    ]),
    ("deps", &[]),
    ("dep", &[("path", Kind::Text), ("git", Kind::Text), ("version", Kind::Text), ("needs", Kind::List)]),
    ("c", &[("library", Kind::Text), ("headers", Kind::List), ("sources", Kind::List), ("system", Kind::Flag), ("frameworks", Kind::List), ("vouches", Kind::Flag), ("threads", Kind::Flag), ("shared", Kind::List), ("abandon", Kind::Later)]),
];

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Text,
    List,
    Flag,
    Number,
    Table,
    /// A table with a text for each of the names that somebody chose.
    Reasons,
    /// Known, and not built yet.
    Later,
}

impl Kind {
    fn told(self) -> &'static str {
        match self {
            Kind::Text => "a text in quotes",
            Kind::List => "a list of texts, such as `[\"one\"]`",
            Kind::Flag => "`true` or `false`",
            Kind::Number => "a whole number, such as `50_000`",
            Kind::Table => "a table, such as `{ path = \"../one\", needs = [] }`",
            Kind::Reasons => "a table of texts, such as `{ \"1.4.2\" = \"writes outside of memory\" }`",
            Kind::Later => "nothing yet",
        }
    }
}

enum Value {
    Text(String),
    List(Vec<(String, Span)>),
    Flag(bool),
    Number(u64),
    Table(Section),
}

impl Value {
    fn kind(&self) -> Kind {
        match self {
            Value::Text(_) => Kind::Text,
            Value::List(_) => Kind::List,
            Value::Flag(_) => Kind::Flag,
            Value::Number(_) => Kind::Number,
            Value::Table(_) => Kind::Table,
        }
    }
}

/// The C that a program is built with.
#[derive(Clone)]
pub struct C {
    /// Where the section begins.
    pub at: Span,
    file: (String, String),
    /// Where `wave.toml` lies, without links.
    pub folder: PathBuf,
    pub library: String,
    /// As they stand behind `#include`.
    pub headers: Vec<(String, Span)>,
    /// From `folder` on, in order.
    pub sources: Vec<(String, Span)>,
    pub system: bool,
    /// Those of macOS that it is linked with there.
    frameworks: Vec<String>,
    pub vouched: Vouched,
    /// The externs that only read what they are lent while they wait, so several calls may have the same.
    pub shared: Vec<String>,
}

/// How far a package answers for its C, so that whoever calls its public functions needs no `ffi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Vouched {
    /// Not at all.
    No,
    /// It does what the signatures around it say.
    Calls,
    /// The same from several threads at once, each with objects of its own.
    Threads,
}

impl C {
    /// What a linker is told of what the system has of it.
    pub fn linked(&self) -> impl Iterator<Item = String> {
        let frameworks: &[String] = if cfg!(target_os = "macos") { &self.frameworks } else { &[] };
        self.system.then(|| format!("-l{}", self.library)).into_iter().chain(frameworks.iter().map(|f| format!("-Wl,-framework,{f}")))
    }

    /// This is wrong for a reason that only Clang could find.
    pub fn refused(&self, d: Diag) -> Refused {
        Refused { path: self.file.0.clone(), text: self.file.1.clone(), diags: vec![d] }
    }
}

/// A `wave.toml` that is wrong.
pub struct Refused {
    pub path: String,
    pub text: String,
    pub diags: Vec<Diag>,
}

/// A text whose settings were read, and where it lies.
pub struct Read {
    pub path: String,
    pub text: String,
    /// Without links.
    pub folder: PathBuf,
    pub sections: Vec<Section>,
}

impl Read {
    /// The file `path`, if it is there.
    pub fn file(path: &Path) -> Result<Option<Read>, Refused> {
        let refused = |why: String| Refused { path: path.display().to_string(), text: String::new(), diags: vec![Diag::new("E0810", Span { line: 1, col: 1, start: 0, end: 0 }, why)] };
        let unread = |e: std::io::Error| refused(format!("this cannot be read: {e}"));
        if std::fs::metadata(path).is_ok_and(|m| m.len() > LONGEST) {
            return Err(refused(format!("no settings have more than {LONGEST} bytes")));
        }
        let text = match std::fs::read_to_string(path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            text => text.map_err(unread)?,
        };
        let folder = paths::canonical(path).map_err(unread)?.parent().unwrap().to_path_buf();
        Read::text(path.display().to_string(), &folder, text).map(Some)
    }

    pub fn text(path: String, folder: &Path, text: String) -> Result<Read, Refused> {
        match Reader::new(&text).file() {
            Ok(sections) => Ok(Read { path, text, folder: folder.into(), sections }),
            Err(d) => Err(Refused { path, text, diags: vec![d] }),
        }
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.name == name)
    }

    pub fn refused(&self, diags: Vec<Diag>) -> Refused {
        Refused { path: self.path.clone(), text: self.text.clone(), diags }
    }

    /// The C library, if there is one and all is right with it.
    pub fn c(&self, diags: &mut Vec<Diag>) -> Option<C> {
        self.section("c")?.c(&self.folder, (self.path.clone(), self.text.clone()), diags)
    }

    /// Says of each section and setting that nobody knows it, or that it is of another kind.
    pub fn known(&self, diags: &mut Vec<Diag>) {
        for s in &self.sections {
            if LATER.contains(&s.name.split('.').next().unwrap()) {
                diags.push(Diag::new("E0001", s.at, format!("not in 0.3: `[{}]`, for targets other than this machine", s.name)));
            } else if s.name == "dep" || !SETTINGS.iter().any(|known| known.0 == s.name) {
                let mut d = Diag::new("E0810", s.at, format!("there is no section `[{}]`", s.name));
                d.hint("there are `[package]`, `[deps]` and `[c]`");
                diags.push(d);
            } else {
                s.known(diags);
            }
        }
    }
}

/// What stands under a name in brackets, or in a table.
pub struct Section {
    pub name: String,
    pub at: Span,
    settings: Vec<Setting>,
}

/// Its name, its value, and the place of each.
type Setting = (String, Span, Value, Span);

impl Section {
    pub fn text(&self, key: &str) -> Option<(&str, Span)> {
        self.settings.iter().find(|s| s.0 == key).and_then(|s| if let Value::Text(text) = &s.2 { Some((text.as_str(), s.3)) } else { None })
    }

    pub fn number(&self, key: &str) -> Option<(u64, Span)> {
        self.settings.iter().find(|s| s.0 == key).and_then(|s| if let Value::Number(n) = s.2 { Some((n, s.3)) } else { None })
    }

    /// Whether a setting is there and `true`.
    pub fn is_set(&self, key: &str) -> bool {
        self.settings.iter().any(|s| s.0 == key && matches!(s.2, Value::Flag(true)))
    }

    pub fn len(&self) -> usize {
        self.settings.len()
    }

    /// From where to where a setting stands, with its name.
    pub fn whole(&self, key: &str) -> Option<(usize, usize)> {
        self.settings.iter().find(|s| s.0 == key).map(|s| (s.1.start, s.3.end))
    }

    pub fn list(&self, key: &str) -> Option<&[(String, Span)]> {
        self.settings.iter().find(|s| s.0 == key).and_then(|s| if let Value::List(all) = &s.2 { Some(all.as_slice()) } else { None })
    }

    /// The names and texts of a table that somebody chose, with the place of each name.
    pub fn reasons(&self, key: &str) -> impl Iterator<Item = (&str, Span, &str)> {
        let table = self.settings.iter().find(|s| s.0 == key).and_then(|s| if let Value::Table(table) = &s.2 { Some(table) } else { None });
        table.into_iter().flat_map(|t| &t.settings).filter_map(|s| if let Value::Text(text) = &s.2 { Some((s.0.as_str(), s.1, text.as_str())) } else { None })
    }

    /// Each setting that is a table, with the place of its name.
    pub fn tables(&self) -> impl Iterator<Item = (&str, Span, &Section)> {
        self.settings.iter().filter_map(|s| if let Value::Table(table) = &s.2 { Some((s.0.as_str(), s.1, table)) } else { None })
    }

    fn known(&self, diags: &mut Vec<Diag>) {
        let known = SETTINGS.iter().find(|s| s.0 == self.name).unwrap().1;
        for (key, at, value, on) in &self.settings {
            let kind = match known.iter().find(|s| s.0 == key) {
                Some((_, kind)) => *kind,
                None if self.name == "deps" => Kind::Table,
                None => {
                    let near = known.iter().min_by_key(|s| distance(s.0, key)).unwrap().0;
                    let all: Vec<String> = known.iter().map(|s| format!("`{}`", s.0)).collect();
                    let of = if self.name == "dep" { "a dependency".into() } else { format!("`[{}]`", self.name) };
                    diags.push(Diag::new("E0810", *at, format!("{of} has no setting `{key}`")));
                    diags.last_mut().unwrap().hint(format!("there are {}, and the nearest is `{near}`", all.join(", ")));
                    continue;
                }
            };
            if kind == Kind::Later {
                diags.push(Diag::new("E0001", *at, format!("not in 0.3: `{key}`, by which a package would say that its C may be given up in the middle, as an isolate does")));
            } else if let (Kind::Reasons, Value::Table(table)) = (kind, value) {
                let other = table.settings.iter().filter(|s| s.2.kind() != Kind::Text);
                diags.extend(other.map(|s| Diag::new("E0810", s.3, format!("each entry of `{key}` is {}, and this is {}", Kind::Text.told(), s.2.kind().told()))));
            } else if value.kind() != kind {
                diags.push(Diag::new("E0810", *on, format!("`{key}` is {}, and this is {}", kind.told(), value.kind().told())));
            } else if let Value::Table(table) = value {
                table.known(diags);
            }
        }
    }

    fn c(&self, folder: &Path, file: (String, String), diags: &mut Vec<Diag>) -> Option<C> {
        let before = diags.len();
        let list = |key: &str| self.list(key).unwrap_or_default();
        let system = self.is_set("system");
        let vouched = match (self.is_set("vouches"), self.is_set("threads")) {
            (false, false) => Vouched::No,
            (true, false) => Vouched::Calls,
            (true, true) => Vouched::Threads,
            (false, true) => {
                let mut d = Diag::new("E0810", self.at, "`threads` says more of C that the package answers for, and nothing says that it does".into());
                d.owner("write `vouches = true` as well");
                diags.push(d);
                Vouched::No
            }
        };
        if vouched == Vouched::No && self.list("shared").is_some() {
            let mut d = Diag::new("E0810", self.at, "`shared` says more of C that the package answers for, and nothing says that it does".into());
            d.owner("write `vouches = true` as well");
            diags.push(d);
        }
        let shared = list("shared").iter().map(|s| s.0.clone()).collect();
        let library = match self.text("library") {
            Some((name, at)) => {
                if !name.starts_with(|c: char| c.is_ascii_alphanumeric()) || !name.chars().all(|c| c.is_ascii_alphanumeric() || "_+-.".contains(c)) {
                    diags.push(Diag::new("E0810", at, format!("`{name}` is no name of a library: `library = \"z\"` is what `-lz` is to a linker")));
                }
                name.to_string()
            }
            None => {
                diags.push(Diag::new("E0810", self.at, "`[c]` has to name its `library`, since a program has each only once".into()));
                String::new()
            }
        };
        if list("headers").is_empty() {
            diags.push(Diag::new("E0810", self.at, "`[c]` has to list the `headers` that say what the library has".into()));
        }
        if !system && list("sources").is_empty() {
            let mut d = Diag::new("E0810", self.at, "nothing says where the C comes from".into());
            d.hint("list its `sources`, or write `system = true` if the operating system has the library");
            diags.push(d);
        }
        if let Some(name) = native::hides(folder) {
            let mut d = Diag::new("E0810", self.at, format!("`{name}` has the name of a header of the system, which would read it in place of its own"));
            d.hint("give it another name, or put it in a folder");
            diags.push(d);
        }
        let mut headers = Vec::new();
        for (name, at) in list("headers") {
            match header(folder, name, system) {
                Ok(name) => headers.push((name, *at)),
                Err(why) => diags.push(Diag::new("E0810", *at, why)),
            }
        }
        let mut sources = Vec::new();
        for (pattern, at) in list("sources") {
            match matching(folder, pattern) {
                Ok(found) => sources.extend(found.into_iter().map(|name| (name, *at))),
                Err(why) => diags.push(Diag::new("E0810", *at, why)),
            }
        }
        let named = |name: &str| !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        diags.extend(list("frameworks").iter().filter(|f| !named(&f.0)).map(|(name, at)| Diag::new("E0810", *at, format!("`{name}` is no name of a framework of macOS: it has only letters, digits and `_`"))));
        let frameworks = list("frameworks").iter().map(|f| f.0.clone()).collect();
        sources.sort_by(|a, b| a.0.cmp(&b.0));
        sources.dedup_by(|a, b| a.0 == b.0);
        (diags.len() == before).then(|| C { at: self.at, file, folder: folder.into(), library, headers, sources, system, frameworks, vouched, shared })
    }
}

/// Whether a path names something below the folder it starts in, by its text.
fn stays(path: &str) -> bool {
    path.split('/').all(|part| !["", ".", ".."].contains(&part)) && path.chars().all(|c| (' '..='~').contains(&c) && !"\"\\<>:".contains(c))
}

/// The file `name` below `folder`, unless a link leads out.
fn inside(folder: &Path, name: &str) -> Result<Option<PathBuf>, String> {
    if !stays(name) {
        return Err(format!("`{name}` is no path below the folder of `{FILE}`: it has a `..`, starts with `/`, or has a character that is not for paths here"));
    }
    match paths::canonical(&folder.join(name)) {
        Ok(file) if !file.starts_with(folder) => Err(format!("`{name}` is a link that leads out of the folder of `{FILE}`")),
        Ok(file) if file.is_file() => Ok(Some(file)),
        Ok(_) | Err(_) => Ok(None),
    }
}

fn header(folder: &Path, name: &str, system: bool) -> Result<String, String> {
    match inside(folder, name)? {
        // Text in an `#include` has no escapes.
        Some(file) => file.to_str().map(paths::slashed).filter(|f| !f.contains(['"', '\\', '\n'])).map(|f| format!("\"{f}\"")).ok_or(format!("C cannot include `{name}`, because of a character in the path of its folder")),
        None if system => Ok(format!("<{name}>")),
        None => Err(format!("there is no file `{name}` beside `{FILE}`")),
    }
}

/// The sources that `pattern` stands for: one, or all of a folder, as in `zlib/*.c`.
fn matching(folder: &Path, pattern: &str) -> Result<Vec<String>, String> {
    if !native::KINDS.iter().any(|k| pattern.ends_with(k.0)) {
        return Err(format!("`{pattern}` is neither C nor assembly: `sources` lists names that end in `.c` or `.S`"));
    }
    let (within, last) = pattern.rsplit_once('/').map_or(("", pattern), |(within, last)| (within, last));
    let Some((first, rest)) = last.split_once('*') else {
        return inside(folder, pattern)?.map(|_| vec![pattern.into()]).ok_or(format!("there is no file `{pattern}` beside `{FILE}`"));
    };
    if within.contains('*') || rest.contains('*') {
        return Err(format!("`{pattern}` has a `*` too many: one may stand in the name of the file"));
    }
    if !stays(&pattern.replace('*', "x")) {
        return Err(format!("`{pattern}` is no path below the folder of `{FILE}`"));
    }
    let mut found = Vec::new();
    for entry in std::fs::read_dir(folder.join(within)).into_iter().flatten().flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        // As in a shell, a hidden file has to be named.
        if name.len() + 1 > last.len() && name.starts_with(first) && name.ends_with(rest) && !name.starts_with('.') {
            let name = if within.is_empty() { name } else { format!("{within}/{name}") };
            inside(folder, &name)?.map(|_| found.push(name));
        }
    }
    if found.is_empty() { Err(format!("no file is called `{pattern}`")) } else { Ok(found) }
}

/// Reads the part of TOML that settings need: sections, texts without escapes, lists of them, whole numbers, `true` and
/// `false`, and tables of all these on one line.
struct Reader<'a> {
    src: &'a str,
    at: usize,
}

type Parsed<T> = Result<T, Diag>;

impl<'a> Reader<'a> {
    fn new(src: &'a str) -> Reader<'a> {
        Reader { src, at: 0 }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.at..]
    }

    /// From `start` to here.
    fn since(&self, start: usize) -> Span {
        let before = &self.src[..start];
        let line = before.matches('\n').count() as u32 + 1;
        let col = before.rsplit('\n').next().unwrap().chars().count() as u32 + 1;
        Span { line, col, start, end: self.at }
    }

    fn wants<T>(&self, what: &str) -> Parsed<T> {
        let found = self.rest().chars().next().map_or("the end of the file".into(), |c| if c == '\n' { "the end of the line".into() } else { format!("`{c}`") });
        Err(Diag::new("E0810", self.since(self.at), format!("expected {what}, found {found}")))
    }

    fn opt(&mut self, c: char) -> bool {
        let hit = self.rest().starts_with(c);
        self.at += if hit { c.len_utf8() } else { 0 };
        hit
    }

    /// Passes over blanks and comments, and with `lines` over the ends of lines too.
    fn skip(&mut self, lines: bool) {
        loop {
            let rest = self.rest();
            let blank = rest.len() - rest.trim_start_matches(|c| " \t\r".contains(c) || lines && c == '\n').len();
            let comment = if rest[blank..].starts_with('#') { rest[blank..].find('\n').unwrap_or(rest.len() - blank) } else { 0 };
            self.at += blank + comment;
            if blank + comment == 0 {
                return;
            }
        }
    }

    fn word(&mut self, what: &str) -> Parsed<(String, Span)> {
        let start = self.at;
        let rest = self.rest();
        self.at += rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-' || c == '_')).unwrap_or(rest.len());
        if self.at == start { self.wants(what) } else { Ok((self.src[start..self.at].into(), self.since(start))) }
    }

    fn text(&mut self) -> Parsed<(String, Span)> {
        let start = self.at;
        if !self.opt('"') {
            return self.wants("a text in quotes");
        }
        let rest = self.rest();
        self.at += rest.find(['"', '\\', '\n']).unwrap_or(rest.len());
        let text = self.src[start + 1..self.at].to_string();
        if self.opt('"') { Ok((text, self.since(start))) } else { self.wants("`\"`, since a text here has no escapes and ends on its line") }
    }

    /// A table holds no table.
    fn value(&mut self, inner: bool) -> Parsed<(Value, Span)> {
        let start = self.at;
        if self.rest().starts_with('"') {
            return self.text().map(|(text, at)| (Value::Text(text), at));
        }
        if self.opt('[') {
            let mut all = Vec::new();
            loop {
                self.skip(true);
                if self.opt(']') {
                    return Ok((Value::List(all), self.since(start)));
                }
                all.push(self.text()?);
                self.skip(true);
                if !self.opt(',') && !self.rest().starts_with(']') {
                    return self.wants("`,` or `]`");
                }
            }
        }
        if !inner && self.opt('{') {
            let mut settings = Vec::new();
            loop {
                self.skip(false);
                if self.opt('}') {
                    let at = self.since(start);
                    return Ok((Value::Table(Section { name: "dep".into(), at, settings }), at));
                }
                self.setting(&mut settings, "a setting or `}`", true)?;
                self.skip(false);
                if !self.opt(',') && !self.rest().starts_with('}') {
                    return self.wants("`,` or `}`");
                }
            }
        }
        for (word, flag) in [("true", true), ("false", false)] {
            if self.rest().starts_with(word) {
                self.at += word.len();
                return Ok((Value::Flag(flag), self.since(start)));
            }
        }
        // Digits, which may be parted with `_`. One too large for any setting is read as the largest.
        if self.rest().starts_with(|c: char| c.is_ascii_digit()) {
            let digits = &self.rest()[..self.rest().find(|c: char| !c.is_ascii_digit() && c != '_').unwrap_or(self.rest().len())];
            self.at += digits.len();
            let number = digits.bytes().filter(u8::is_ascii_digit).fold(0u64, |n, d| n.saturating_mul(10).saturating_add(u64::from(d - b'0')));
            return Ok((Value::Number(number), self.since(start)));
        }
        self.wants(if inner { "a text in quotes, a list of them, a number, `true` or `false`" } else { "a text in quotes, a list of them, a table, a number, `true` or `false`" })
    }

    fn ends(&mut self) -> Parsed<()> {
        self.skip(false);
        if self.at == self.src.len() || self.opt('\n') { Ok(()) } else { self.wants("the end of the line") }
    }

    /// `key = value`, once for each key.
    fn setting(&mut self, settings: &mut Vec<Setting>, what: &str, inner: bool) -> Parsed<()> {
        // What somebody chose may have dots.
        let (key, at) = if inner && self.rest().starts_with('"') { self.text()? } else { self.word(what)? };
        self.skip(false);
        if !self.opt('=') {
            return self.wants("`=`");
        }
        self.skip(false);
        let (value, on) = self.value(inner)?;
        if settings.iter().any(|s| s.0 == key) {
            return Err(Diag::new("E0810", at, format!("`{key}` is there twice")));
        }
        settings.push((key, at, value, on));
        Ok(())
    }

    fn file(&mut self) -> Parsed<Vec<Section>> {
        let mut all: Vec<Section> = Vec::new();
        if let Some((mut d, _)) = unseen("E0810", self.src, Span { line: 1, col: 1, start: 0, end: self.src.len() }) {
            d.hint("leave it out");
            return Err(d);
        }
        loop {
            self.skip(true);
            let start = self.at;
            if self.at == self.src.len() {
                return Ok(all);
            }
            if self.opt('[') {
                self.skip(false);
                let name = self.name()?;
                self.skip(false);
                if !self.opt(']') {
                    return self.wants("`]`");
                }
                let at = self.since(start);
                self.ends()?;
                if all.iter().any(|s| s.name == name) {
                    return Err(Diag::new("E0810", at, format!("`[{name}]` is there twice")));
                }
                all.push(Section { name, at, settings: Vec::new() });
                continue;
            }
            let Some(section) = all.last_mut() else {
                let (key, at) = self.word("a setting or a section")?;
                return Err(Diag::new("E0810", at, format!("`{key}` stands in no section; begin with `[package]` or `[c]`")));
            };
            self.setting(&mut section.settings, "a setting or a section", false)?;
            self.ends()?;
        }
    }

    /// What stands in brackets: words with dots, or anything in quotes.
    fn name(&mut self) -> Parsed<String> {
        if self.rest().starts_with('"') {
            return self.text().map(|t| t.0);
        }
        let (mut name, _) = self.word("the name of a section")?;
        while self.opt('.') {
            name = format!("{name}.{}", self.word("the rest of the name")?.0);
        }
        Ok(name)
    }
}
