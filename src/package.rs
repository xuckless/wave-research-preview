//! What a package says of itself in `wave.toml`: its name and version, the most that it may do, what others can import,
//! and which packages it uses.

use crate::ast::Span;
use crate::diag::Diag;
use crate::git::Address;
use crate::lex::KEYWORDS;
use crate::settings::{C, FILE, Read, Refused, Section, Vouched};
use crate::types::{has, library_modules};
use std::fmt::{Display, Formatter};
use std::path::{Path, PathBuf};

/// How deep calls may go where `calls` says nothing, and the most that it may say.
pub const CALLS: usize = 10_000;
const MOST_CALLS: u64 = 1_000_000;

/// The file that a program starts in.
pub const MAIN: &str = "main";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version(pub u32, pub u32, pub u32);

impl Version {
    /// `1.4.2`, and with fewer numbers the first version that begins so.
    pub fn read(text: &str) -> Option<Version> {
        let part = |p: &str| p.parse().ok().filter(|n: &u32| n.to_string() == p);
        let parts: Vec<u32> = text.split('.').map(part).collect::<Option<_>>()?;
        (parts.len() <= 3).then(|| Version(parts[0], parts.get(1).copied().unwrap_or(0), parts.get(2).copied().unwrap_or(0)))
    }

    /// Versions of one line replace each other, and two lines are two packages. Before 1.0 the second number begins a new one.
    pub fn line(self) -> (u32, u32) {
        (self.0, if self.0 == 0 { self.1 } else { 0 })
    }

    pub fn line_name(self) -> String {
        if self.0 == 0 { format!("0.{}", self.1) } else { self.0.to_string() }
    }
}

impl Display for Version {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}

/// The version of this `wave`.
pub fn toolchain() -> Version {
    Version::read(env!("CARGO_PKG_VERSION")).expect("cargo has a version")
}

/// What `[package]` says.
pub struct About {
    /// Where the section begins.
    pub at: Span,
    pub name: String,
    pub version: Version,
    pub needs: Vec<String>,
    /// What others can import, as they write it. The front is among them.
    pub public: Vec<String>,
    /// How deep calls may go. Only that of the program itself counts.
    pub calls: usize,
    /// The packages that may answer for their C in this program. Only that of the program itself counts.
    pub trust: Vec<(String, Span)>,
    /// Versions that nobody should use any more, and why where somebody can be harmed by them.
    pub withdrawn: Vec<(Version, Option<String>)>,
}

/// A row of `[deps]`.
pub struct Dep {
    pub name: String,
    pub at: Span,
    pub path: Option<(String, Span)>,
    pub git: Option<Address>,
    /// The lowest version that will do.
    pub version: Option<Version>,
    /// The most that it may do.
    pub needs: Vec<String>,
}

/// A `wave.toml` that is right.
pub struct Manifest {
    /// Its path and its text.
    pub file: (String, String),
    pub about: Option<About>,
    pub deps: Vec<Dep>,
    pub c: Option<C>,
}

impl Manifest {
    /// Reads `folder/wave.toml`, if there is one.
    pub fn beside(folder: &Path) -> Result<Option<Manifest>, Refused> {
        Read::file(&folder.join(FILE))?.map(Manifest::of).transpose()
    }

    fn of(read: Read) -> Result<Manifest, Refused> {
        let mut diags = Vec::new();
        read.known(&mut diags);
        if !diags.is_empty() {
            return Err(read.refused(diags));
        }
        let about = read.section("package").and_then(|s| about(s, &read.folder, &mut diags));
        let deps = read.section("deps").map_or(vec![], |s| {
            if read.section("package").is_none() {
                diags.push(Diag::new("E0810", s.at, "only a package has `[deps]`, and there is no `[package]` here".into()));
            }
            s.tables().filter_map(|(name, at, table)| dep(name, at, table, &mut diags)).collect()
        });
        if let Some(d) = about.as_ref().and_then(|a| deps.iter().find(|d: &&Dep| d.name == a.name)) {
            diags.push(Diag::new("E0810", d.at, format!("`{}` is this package itself", d.name)));
        }
        let c = read.c(&mut diags);
        if let (Some(about), Some(s)) = (&about, read.section("c")) && !about.needs.iter().any(|n| n == "ffi") {
            let mut d = Diag::new("E0550", s.at, format!("`[c]` needs `ffi`, which is above the ceiling of `{}`", about.name));
            d.owner("add \"ffi\" to `needs` of `[package]`");
            diags.push(d);
        }
        if let (None, Some(c)) = (read.section("package"), &c) && c.vouched != Vouched::No {
            diags.push(Diag::new("E0810", c.at, "only a package answers for its C, and there is no `[package]` here".into()));
        }
        if !diags.is_empty() {
            return Err(read.refused(diags));
        }
        Ok(Manifest { file: (read.path, read.text), about, deps, c })
    }

    /// The same file with another text, which is not on the disk.
    pub fn with(&self, folder: &Path, text: String) -> Result<Manifest, Refused> {
        Manifest::of(Read::text(self.file.0.clone(), folder, text)?)
    }

    pub fn refused(&self, d: Diag) -> Refused {
        Refused { path: self.file.0.clone(), text: self.file.1.clone(), diags: vec![d] }
    }
}

/// The file of a module, from the folder of its package.
pub fn file_of(module: &str) -> String {
    module.replace('.', "/") + ".wave"
}

fn about(s: &Section, folder: &Path, diags: &mut Vec<Diag>) -> Option<About> {
    let before = diags.len();
    let mut wants = |key: &str, what: &str| s.text(key).or_else(|| {
        diags.push(Diag::new("E0810", s.at, format!("`[package]` has to say its `{key}`, {what}")));
        None
    });
    let name = wants("name", "which others write behind `import`");
    let version = wants("version", "such as \"0.1.0\"");
    let made_for = wants("toolchain", &format!("the version of `wave` that it is written for, such as \"{}.{}\"", toolchain().0, toolchain().1));
    if let Some((name, at)) = name {
        if let Err(why) = named(name) {
            diags.push(Diag::new("E0810", at, why));
        } else if name == MAIN {
            diags.push(Diag::new("E0810", at, format!("`{MAIN}.wave` is where a program starts, so no package is called `{MAIN}`")));
        } else if ![name, MAIN].iter().any(|f| folder.join(file_of(f)).is_file()) {
            diags.push(Diag::new("E0810", at, format!("there is neither `{name}.wave`, which others would import, nor `{MAIN}.wave`, where a program starts")));
        }
    }
    let read = version.and_then(|(text, at)| {
        let version = Version::read(text).filter(|v| v.to_string() == text);
        if version.is_none() {
            diags.push(Diag::new("E0810", at, format!("`{text}` is no version: it is three numbers, such as \"1.4.2\"")));
        }
        version
    });
    if let Some((text, at)) = made_for {
        match Version::read(text) {
            None => diags.push(Diag::new("E0810", at, format!("`{text}` is no version of `wave`"))),
            Some(v) if v > toolchain() => {
                let mut d = Diag::new("E0810", at, format!("this package is written for `wave` {text}, and this one is {}", toolchain()));
                d.hint("use that `wave`; an older one would misunderstand it");
                diags.push(d);
            }
            Some(_) => {}
        }
    }
    let needs = ceiling(s, "`[package]`", diags);
    let mut public: Vec<String> = name.iter().map(|n| n.0.to_string()).collect();
    for (module, at) in s.list("public").unwrap_or_default() {
        let own = name.and_then(|(n, _)| if module == n { Some(n) } else { module.strip_prefix(n)?.strip_prefix('.') });
        match own {
            None => diags.push(Diag::new("E0810", *at, format!("`{module}` is not what others would import: that begins with the name of the package, as in \"{0}\" or \"{0}.part\"", name.map_or("", |n| n.0)))),
            Some(own) if !own.split('.').all(|p| named(p).is_ok()) || !folder.join(file_of(own)).is_file() => diags.push(Diag::new("E0810", *at, format!("there is no file `{}` beside `{FILE}`", file_of(own)))),
            Some(_) if !public.contains(module) => public.push(module.clone()),
            Some(_) => {}
        }
    }
    let mut withdrawn = Vec::new();
    let plain = s.list("withdrawn").unwrap_or_default().iter().map(|(text, at)| (text.as_str(), *at, None));
    for (text, at, why) in plain.chain(s.reasons("unsafe").map(|(text, at, why)| (text, at, Some(why.to_string())))) {
        if Version::read(text).is_none_or(|v| v.to_string() != *text || Some(v) == read) {
            diags.push(Diag::new("E0810", at, format!("`{text}` is no other version of this package, such as \"1.4.2\"")));
        }
        withdrawn.extend(Version::read(text).map(|v| (v, why)));
    }
    let calls = s.number("calls").map_or(CALLS, |(n, at)| {
        if !(1..=MOST_CALLS).contains(&n) {
            diags.push(Diag::new("E0810", at, format!("`calls` is how deep calls may go, from 1 to {MOST_CALLS}")));
        }
        n as usize
    });
    let trust = s.list("trust").unwrap_or_default().to_vec();
    (diags.len() == before).then(|| About { at: s.at, name: name.unwrap().0.into(), version: read.unwrap(), needs, public, calls, trust, withdrawn })
}

/// The effects that `needs` lists, where it has to be.
fn ceiling(s: &Section, whose: &str, diags: &mut Vec<Diag>) -> Vec<String> {
    let Some(all) = s.list("needs") else {
        let mut d = Diag::new("E0810", s.at, format!("{whose} has to say in `needs` the most that it may do"));
        d.owner("list the effects, such as `needs = [\"alloc\"]`, or `needs = []` for none");
        diags.push(d);
        return Vec::new();
    };
    for (name, at) in all {
        if !has(name) {
            diags.push(Diag::new("E0501", *at, format!("there is no effect `{name}`")));
        }
    }
    all.iter().map(|n| n.0.clone()).collect()
}

/// Whether a package or a module can have this name.
pub fn named(name: &str) -> Result<(), String> {
    if !name.starts_with(|c: char| c.is_ascii_lowercase()) || !name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_') || KEYWORDS.contains(&name) {
        return Err(format!("`{name}` is no name for `import`: it begins with a small letter, has only small letters, digits and `_`, and is no word of the language"));
    }
    if library_modules().any(|m| m == name) {
        return Err(format!("`{name}` is a module of the library"));
    }
    Ok(())
}

fn dep(name: &str, at: Span, s: &Section, diags: &mut Vec<Diag>) -> Option<Dep> {
    let before = diags.len();
    diags.extend(named(name).err().map(|why| Diag::new("E0810", at, why)));
    let version = s.text("version").and_then(|(text, at)| {
        let version = Version::read(text);
        if version.is_none() {
            diags.push(Diag::new("E0810", at, format!("`{text}` is no version: it is up to three numbers, such as \"1.4\", and means that one or a later one")));
        }
        version
    });
    let path = s.text("path").map(|(path, at)| (path.to_string(), at));
    let git = s.text("git").and_then(|(text, at)| Address::read(text).map_err(|why| diags.push(Diag::new("E0810", at, why))).ok());
    if s.text("git").is_some() && s.text("version").is_none() {
        let mut d = Diag::new("E0810", at, format!("nothing says which `version` of `{name}` will do"));
        d.hint("write the lowest one, as in `version = \"1.4\"`");
        diags.push(d);
    }
    if s.text("git").is_none() && path.is_none() {
        let mut d = Diag::new("E0810", at, format!("nothing says where `{name}` is"));
        d.hint("write its address or its folder, as in `git = \"https://example.com/bytes\"` or `path = \"../bytes\"`");
        diags.push(d);
    }
    let needs = ceiling(s, &format!("`{name}`"), diags);
    (diags.len() == before).then(|| Dep { name: name.into(), at, path, git, version, needs })
}

/// Where `path` leads from `folder`, without a detour.
pub fn joined(folder: &Path, path: &str) -> PathBuf {
    let mut out = folder.to_path_buf();
    for part in Path::new(path).components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir if out.file_name().is_some() => drop(out.pop()),
            part => out.push(part),
        }
    }
    out
}
