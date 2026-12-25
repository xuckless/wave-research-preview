//! `wave.toml`, which holds facts and no logic. Of it 0.3 knows the section `[c]`: the C library that a program calls.
//!
//! What this does not know is an error and never passed over, since a setting without effect looks like one that works.

use crate::ast::Span;
use crate::diag::{Diag, distance};
use std::path::{Path, PathBuf};

pub const FILE: &str = "wave.toml";

/// Sections that say something of a package.
const OF_PACKAGES: &[&str] = &["package", "deps", "target"];

/// The settings of `[c]`, and what each is.
const SETTINGS: &[(&str, Kind)] = &[("library", Kind::Text), ("headers", Kind::List), ("sources", Kind::List), ("system", Kind::Flag)];

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Text,
    List,
    Flag,
}

enum Value {
    Text(String),
    List(Vec<(String, Span)>),
    Flag(bool),
}

/// The C that a program is built with.
pub struct C {
    file: (String, String),
    /// Where `wave.toml` lies, without links.
    pub folder: PathBuf,
    pub library: String,
    /// As they stand behind `#include`.
    pub headers: Vec<(String, Span)>,
    /// From `folder` on, in order.
    pub sources: Vec<(String, Span)>,
    pub system: bool,
}

impl C {
    /// What a linker is told of it, if the system has it.
    pub fn linked(&self) -> Option<String> {
        self.system.then(|| format!("-l{}", self.library))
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

/// What the `wave.toml` beside `program` says of C, if there is one.
pub fn beside(program: &str) -> Result<Option<C>, Refused> {
    let path = Path::new(program).with_file_name(FILE);
    let refused = |text: &str, diags| Refused { path: path.display().to_string(), text: text.into(), diags };
    let unread = |e: std::io::Error| refused("", vec![Diag::new("E0810", Span { line: 1, col: 1, start: 0, end: 0 }, format!("this cannot be read: {e}"))]);
    let text = match std::fs::read_to_string(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        text => text.map_err(unread)?,
    };
    let folder = path.canonicalize().map_err(unread)?.parent().unwrap().to_path_buf();
    let mut diags = Vec::new();
    let c = match Reader::new(&text).file() {
        Ok(section) => section.and_then(|s| s.c(&folder, (path.display().to_string(), text.clone()), &mut diags)),
        Err(d) => return Err(refused(&text, vec![d])),
    };
    if diags.is_empty() { Ok(c) } else { Err(refused(&text, diags)) }
}

fn unknown(section: &str, at: Span) -> Diag {
    let whole = section.split('.').next().unwrap();
    if OF_PACKAGES.contains(&whole) {
        return Diag::new("E0001", at, format!("not in 0.3: `[{section}]`, which belongs to packages"));
    }
    let mut d = Diag::new("E0810", at, format!("there is no section `[{section}]`"));
    d.hint("the only one so far is `[c]`, with the C library that the program calls");
    d
}

/// What stands under `[c]`.
struct Section {
    at: Span,
    settings: Vec<(String, Span, Value, Span)>,
}

impl Section {
    fn c(&self, folder: &Path, file: (String, String), diags: &mut Vec<Diag>) -> Option<C> {
        let before = diags.len();
        for (key, at, value, on) in &self.settings {
            let Some((_, kind)) = SETTINGS.iter().find(|s| s.0 == key) else {
                let near = SETTINGS.iter().min_by_key(|s| distance(s.0, key)).unwrap().0;
                diags.push(Diag::new("E0810", *at, format!("`[c]` has no setting `{key}`")));
                diags.last_mut().unwrap().hint(format!("there are `library`, `headers`, `sources` and `system`, and the nearest is `{near}`"));
                continue;
            };
            let (is, wants) = match value {
                Value::Text(_) => (Kind::Text, "a text in quotes"),
                Value::List(_) => (Kind::List, "a list of texts"),
                Value::Flag(_) => (Kind::Flag, "`true` or `false`"),
            };
            if is != *kind {
                let kind = match kind { Kind::Text => "a text in quotes", Kind::List => "a list of texts, such as `[\"one.h\"]`", Kind::Flag => "`true` or `false`" };
                diags.push(Diag::new("E0810", *on, format!("`{key}` is {kind}, and this is {wants}")));
            }
        }
        if diags.len() > before {
            return None;
        }
        let find = |key: &str| self.settings.iter().find(|s| s.0 == key).map(|s| (&s.2, s.3));
        let list = |key: &str| match find(key) { Some((Value::List(all), _)) => all.as_slice(), _ => &[] };
        let system = matches!(find("system"), Some((Value::Flag(true), _)));
        let library = match find("library") {
            Some((Value::Text(name), at)) => {
                if !name.starts_with(|c: char| c.is_ascii_alphanumeric()) || !name.chars().all(|c| c.is_ascii_alphanumeric() || "_+-.".contains(c)) {
                    diags.push(Diag::new("E0810", at, format!("`{name}` is no name of a library: `library = \"z\"` is what `-lz` is to a linker")));
                }
                name.clone()
            }
            _ => {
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
        sources.sort_by(|a, b| a.0.cmp(&b.0));
        sources.dedup_by(|a, b| a.0 == b.0);
        (diags.len() == before).then(|| C { file, folder: folder.into(), library, headers, sources, system })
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
    match folder.join(name).canonicalize() {
        Ok(file) if !file.starts_with(folder) => Err(format!("`{name}` is a link that leads out of the folder of `{FILE}`")),
        Ok(file) if file.is_file() => Ok(Some(file)),
        Ok(_) | Err(_) => Ok(None),
    }
}

fn header(folder: &Path, name: &str, system: bool) -> Result<String, String> {
    match inside(folder, name)? {
        // Text in an `#include` has no escapes.
        Some(file) => file.to_str().filter(|f| !f.contains(['"', '\\', '\n'])).map(|f| format!("\"{f}\"")).ok_or(format!("C cannot include `{name}`, because of a character in the path of its folder")),
        None if system => Ok(format!("<{name}>")),
        None => Err(format!("there is no file `{name}` beside `{FILE}`")),
    }
}

/// The C files that `pattern` stands for: one, or all of a folder, as in `zlib/*.c`.
fn matching(folder: &Path, pattern: &str) -> Result<Vec<String>, String> {
    if !pattern.ends_with(".c") {
        return Err(format!("`{pattern}` is no C file: `sources` lists names that end in `.c`"));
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

/// Reads the part of TOML that settings need: sections, texts without escapes, lists of them, `true` and `false`.
struct Reader<'a> {
    src: &'a str,
    at: usize,
}

type Read<T> = Result<T, Diag>;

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

    fn wants<T>(&self, what: &str) -> Read<T> {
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

    fn word(&mut self, what: &str) -> Read<(String, Span)> {
        let start = self.at;
        let rest = self.rest();
        self.at += rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-' || c == '_')).unwrap_or(rest.len());
        if self.at == start { self.wants(what) } else { Ok((self.src[start..self.at].into(), self.since(start))) }
    }

    fn text(&mut self) -> Read<(String, Span)> {
        let start = self.at;
        if !self.opt('"') {
            return self.wants("a text in quotes");
        }
        let rest = self.rest();
        self.at += rest.find(['"', '\\', '\n']).unwrap_or(rest.len());
        let text = self.src[start + 1..self.at].to_string();
        if self.opt('"') { Ok((text, self.since(start))) } else { self.wants("`\"`, since a text here has no escapes and ends on its line") }
    }

    fn value(&mut self) -> Read<(Value, Span)> {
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
        for (word, flag) in [("true", true), ("false", false)] {
            if self.rest().starts_with(word) {
                self.at += word.len();
                return Ok((Value::Flag(flag), self.since(start)));
            }
        }
        self.wants("a text in quotes, a list of them, `true` or `false`")
    }

    fn ends(&mut self) -> Read<()> {
        self.skip(false);
        if self.at == self.src.len() || self.opt('\n') { Ok(()) } else { self.wants("the end of the line") }
    }

    fn file(&mut self) -> Read<Option<Section>> {
        let mut c: Option<Section> = None;
        let twice = |what: String, at| Err(Diag::new("E0810", at, format!("{what} is there twice")));
        loop {
            self.skip(true);
            let start = self.at;
            if self.at == self.src.len() {
                return Ok(c);
            }
            if self.opt('[') {
                self.skip(false);
                let (mut name, _) = self.word("the name of a section")?;
                while self.opt('.') {
                    name = format!("{name}.{}", self.word("the rest of the name")?.0);
                }
                self.skip(false);
                if !self.opt(']') {
                    return self.wants("`]`");
                }
                let at = self.since(start);
                self.ends()?;
                if name != "c" {
                    return Err(unknown(&name, at));
                }
                if c.is_some() {
                    return twice("`[c]`".into(), at);
                }
                c = Some(Section { at, settings: Vec::new() });
                continue;
            }
            let (key, at) = self.word("a setting or a section")?;
            self.skip(false);
            if !self.opt('=') {
                return self.wants("`=`");
            }
            self.skip(false);
            let (value, on) = self.value()?;
            self.ends()?;
            let Some(section) = &mut c else {
                return Err(Diag::new("E0810", at, format!("`{key}` stands in no section; begin with `[c]`")));
            };
            if section.settings.iter().any(|s| s.0 == key) {
                return twice(format!("`{key}`"), at);
            }
            section.settings.push((key, at, value, on));
        }
    }
}
