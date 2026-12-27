//! The files of a program. Their texts lie one behind the other, so a position also says which file it is in.

use crate::ast::{File, Path, Span};
use crate::defs::{self, Def};
use crate::diag::{Class, Diag, Edit, applied};
use crate::lex::Token;
use crate::package::file_of;
use crate::parse::parse_all;
use crate::paths;
use crate::project::Project;
use crate::settings::{C, Refused};
use crate::types::{library_modules, written};
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;

pub struct Part {
    /// `geo.shapes`, or "" for the file that `wave` was given, and `png@1.chunk` for a file of another package.
    pub module: String,
    /// What its definitions have in front: the module, or for the first file its own name.
    pub name: String,
    /// As it is printed.
    pub path: String,
    pub start: usize,
    pub end: usize,
    pub file: File,
    pub toks: Vec<Token>,
    /// The program's modules that it imports, by what they are called there.
    pub names: HashMap<String, String>,
    /// The number of its package.
    pub package: usize,
}

#[derive(Default)]
pub struct Source {
    pub text: String,
    /// The file that `wave` was given comes first.
    pub parts: Vec<Part>,
    /// What does not parse.
    pub slips: Vec<Diag>,
    /// What is wrong with the imports.
    pub refused: Vec<Diag>,
    pub project: Arc<Project>,
}

/// Files that were read already, by module. They need not be what is on the disk.
pub type Texts = HashMap<String, String>;

struct Loader<'a> {
    source: Source,
    known: &'a Texts,
    /// The place of each file, once links are followed, and its module.
    found: HashMap<PathBuf, String>,
    /// The modules whose imports are being read.
    open: Vec<String>,
}

/// The last part of a module's name, which is what an importing file calls it.
pub fn short(module: &str) -> &str {
    let last = module.rsplit('.').next().unwrap();
    // Behind the `@` of a package stands its version, which may have a dot: `png@0.3` is the front of `png`.
    if last.contains('@') || last.starts_with(|c: char| c.is_ascii_digit()) { module.split('@').next().unwrap() } else { last }
}

/// A full name as its module and its own name. The module of the first file is "".
pub fn apart(name: &str) -> (&str, &str) {
    name.rsplit_once('.').unwrap_or(("", name))
}

/// The order of errors of different types. The module only counts between two of one name, which no single file has, so
/// a program means the same in one file as in several.
pub fn by_name(a: &str, b: &str) -> std::cmp::Ordering {
    let key = |name| { let (module, own) = apart(name); (own, module) };
    key(a).cmp(&key(b))
}

/// The full name of what `module` calls `own`.
pub fn whole(module: &str, own: &str) -> String {
    if module.is_empty() { own.into() } else { format!("{module}.{own}") }
}

impl Source {
    /// Reads and parses `path` and every file it reaches, each once. What `known` holds is not read again.
    pub fn load(path: &str, known: &Texts, project: Arc<Project>) -> Source {
        let mut l = Loader { source: Source { project, ..Source::default() }, known, found: HashMap::new(), open: Vec::new() };
        l.found.extend(paths::canonical(std::path::Path::new(path)).ok().map(|real| (real, String::new())));
        let name = std::path::Path::new(path).file_stem().and_then(|s| s.to_str()).unwrap_or(path);
        l.add(String::new(), name.into(), path.into(), &known[""], 0);
        l.source
    }

    /// The same program with other texts. Only a file that none of them is gets read.
    pub fn with(&self, texts: &Texts) -> Source {
        Source::load(&self.parts[0].path, texts, self.project.clone())
    }

    /// One file by itself, whatever it imports, to say where something is in it.
    pub fn alone(path: &str, text: String) -> Source {
        let part = Part { module: String::new(), name: String::new(), path: path.into(), start: 0, end: text.len(), file: File::default(), toks: Vec::new(), names: HashMap::new(), package: 0 };
        Source { text, parts: vec![part], ..Source::default() }
    }

    pub fn texts(&self) -> Texts {
        self.parts.iter().map(|p| (p.module.clone(), self.text[p.start..p.end].into())).collect()
    }

    /// The text of the file that `at` is in, and where it starts.
    pub fn text_at(&self, at: Span) -> (&str, usize) {
        self.part(at).map_or(("", 0), |p| (&self.text[p.start..p.end], p.start))
    }

    /// The number of the file that `at` is in.
    pub fn number(&self, at: Span) -> usize {
        self.parts.partition_point(|p| p.start <= at.start).saturating_sub(1)
    }

    pub fn part(&self, at: Span) -> Option<&Part> {
        self.parts.get(self.number(at))
    }

    /// Whether the file that `at` is in imports `module`, which may be one of the library.
    pub fn imports(&self, module: &str, at: Span) -> bool {
        self.part(at).is_some_and(|p| p.file.imports.iter().any(|i| {
            let name = i.text();
            p.names.get(short(&name)).unwrap_or(&name) == module
        }))
    }

    /// What the file that `at` is in would have to write behind `import` for `part`, if it may.
    pub fn import_of(&self, part: &Part, at: Span) -> Option<String> {
        let from = &self.project.packages[self.part(at)?.package];
        let (package, own) = (&self.project.packages[part.package], self.project.packages[part.package].own(&part.module));
        if std::ptr::eq(from, package) {
            return Some(own.into());
        }
        let used = from.uses.iter().any(|u| u.1 == part.package) && package.opens(own);
        used.then(|| if own == package.name { own.into() } else { format!("{}.{own}", package.name) })
    }

    /// The numbers of the packages that have a file in the program.
    pub fn packages(&self) -> Vec<usize> {
        (0..self.project.packages.len()).filter(|i| self.parts.iter().any(|p| p.package == *i)).collect()
    }

    /// The C that the program is built with. A library of C is in a program once, whoever brings it.
    pub fn c(&self) -> Result<Vec<&C>, Refused> {
        let mut all: Vec<&C> = Vec::new();
        for c in self.packages().into_iter().filter_map(|i| self.project.packages[i].c.as_ref()) {
            // Both may use what the system has. Whoever has sources would supply it.
            if let Some(other) = all.iter().find(|o| o.library == c.library && !(o.sources.is_empty() && c.sources.is_empty())) {
                let mut d = Diag::new("E0810", c.at, format!("the C library `{}` is in this program twice: it is also in `{}`", c.library, other.folder.display()));
                d.hint("C has a single space of names, so only one package may bring it; let both use a third that has it");
                return Err(c.refused(d));
            }
            all.push(c);
        }
        Ok(all)
    }

    /// What the files of its package write behind `import` for `part`. That holds for the first file too.
    pub fn own_name(&self, part: &Part) -> String {
        let package = &self.project.packages[part.package];
        if !part.module.is_empty() {
            return package.own(&part.module).into();
        }
        let file = std::path::Path::new(&part.path);
        let real = paths::canonical(file).ok();
        let inside = real.iter().zip(&package.real).find_map(|(file, folder)| file.strip_prefix(folder).ok());
        paths::slashed(&inside.unwrap_or(file).with_extension("").to_string_lossy()).replace('/', ".")
    }

    /// Whether `at` is in the package of the program, which alone is changed and tested here.
    pub fn own(&self, at: Span) -> bool {
        self.part(at).is_none_or(|p| p.package == 0)
    }

    pub fn path(&self, at: Span) -> &str {
        self.part(at).map_or("", |p| &p.path)
    }

    /// The module that `at` is in.
    pub fn module(&self, at: Span) -> &str {
        self.part(at).map_or("", |p| &p.module)
    }

    /// Where it is, for what already begins with the path of the first file.
    pub fn place(&self, at: Span) -> String {
        let path = if self.number(at) > 0 { format!("{}:", self.path(at)) } else { String::new() };
        format!("{path}{}:{}", at.line, at.col)
    }

    pub fn has(&self, module: &str) -> bool {
        self.parts.iter().any(|p| p.module == module)
    }

    pub fn defs(&self) -> Vec<Def> {
        self.parts.iter().flat_map(|p| defs::all(&p.name, &p.file)).collect()
    }

    /// The full name of what is defined there.
    pub fn full(&self, def: &Def) -> String {
        let part = self.part(def.at).expect("a definition is in a file");
        whole(&part.module, def.name.strip_prefix(&part.name).map_or("", |own| &own[1..]))
    }

    /// The other way round: what the definition with this full name is called where it is asked about.
    pub fn def_name(&self, full: &str) -> String {
        if apart(full).0.is_empty() { format!("{}.{full}", self.parts[0].name) } else { full.into() }
    }

    /// The text of each file with the edits made.
    pub fn applied(&self, edits: &[Edit]) -> Texts {
        self.parts.iter().enumerate().map(|(i, p)| {
            let mine: Vec<Edit> = edits.iter().filter(|e| self.number(e.at()) == i).map(|e| e.back_by(p.start)).collect();
            (p.module.clone(), applied(&self.text[p.start..p.end], &mine))
        }).collect()
    }
}

impl Loader<'_> {
    fn add(&mut self, module: String, name: String, path: String, text: &str, package: usize) {
        // Messages show it, and it is the same file.
        let path = paths::slashed(&path);
        let start = if self.source.parts.is_empty() { 0 } else { self.source.text.len() + 1 };
        if start > 0 {
            self.source.text.push('\n');
        }
        self.source.text.push_str(text);
        let end = self.source.text.len();
        // Behind a file that does not parse the others still have a place.
        let parsed = parse_all(&self.source.text, Span { line: 1, col: 1, start, end });
        let (file, toks) = parsed.unwrap_or_else(|slips| {
            self.source.slips.extend(slips);
            (File::default(), Vec::new())
        });
        let i = self.source.parts.len();
        let imports: Vec<(Span, String)> = file.imports.iter().map(|p: &Path| (p.at, p.text())).collect();
        self.source.parts.push(Part { module: module.clone(), name, path, start, end, file, toks, names: HashMap::new(), package });
        self.open.push(module);
        let mut seen: Vec<(Span, String)> = Vec::new();
        for (at, module) in imports {
            if let Some((first, other)) = seen.iter().find(|s| short(&s.1) == short(&module)) {
                let mut d = Diag::new("E0902", at, if *other == module { format!("`{module}` is imported twice") } else { format!("`{other}` and `{module}` would both be called `{}` here", short(&module)) });
                d.because.push((*first, "the first one".into()));
                if *other == module { d.fix(Class::Mechanical, "leave the second one out", vec![Edit::RemoveImport(at, module)]) } else { d.hint("rename one of the files, or let another module use one of them") };
                self.source.refused.push(d);
                continue;
            }
            seen.push((at, module.clone()));
            match self.import(at, &module, package) {
                Ok(Some(full)) => drop(self.source.parts[i].names.insert(short(&module).into(), full)),
                Ok(None) => {}
                Err(d) => self.source.refused.push(d),
            }
        }
        self.open.pop();
    }

    /// The package that `wanted` is in, seen from the package `from`, and its name there.
    fn home(&self, at: Span, wanted: &str, from: usize) -> Result<(usize, String), Diag> {
        let packages = &self.source.project.packages;
        let Some((name, to)) = packages[from].uses.iter().find(|u| u.0 == wanted.split('.').next().unwrap()) else { return Ok((from, wanted.into())) };
        let mine = packages[from].folder.join(file_of(wanted));
        if mine.is_file() {
            let mut d = Diag::new("E0902", at, format!("`{wanted}` is the file `{}` and a module of the dependency `{name}`", mine.display()));
            d.hint("rename the file: no order says which of them is meant");
            return Err(d);
        }
        let own = packages[*to].shows(wanted).ok_or_else(|| {
            let mut d = Diag::new("E0127", at, format!("`{wanted}` is nothing that the package `{name}` shows to others"));
            d.hint(format!("it shows {}", packages[*to].shown()));
            d
        })?;
        Ok((*to, own.into()))
    }

    /// The full name of `module` if it is one of the program's, which is read then. One of the library is looked at by
    /// `types::collect`.
    fn import(&mut self, at: Span, module: &str, from: usize) -> Result<Option<String>, Diag> {
        let (package, own) = self.home(at, module, from)?;
        let home = &self.source.project.packages[package];
        let (wanted, module) = (file_of(&own), home.module(&own));
        let (module, folder) = (module.as_str(), home.real.clone());
        let file = home.folder.join(&wanted);
        let path = paths::slashed(&file.display().to_string());
        let there = self.known.contains_key(module) || file.is_file();
        if library_modules().any(|m| m == short(&own)) {
            let mut d = Diag::new("E0902", at, format!("`{path}` has the name of the library's module `{}`", short(&own)));
            d.hint("rename the file");
            let ours = written(&own);
            // What is known of one of ours is its own text. The file it is made from lies beside whichever of ours is checked.
            let other = file.is_file() && ours.is_none_or(|text| std::fs::read_to_string(&file).ok().as_deref() != Some(text));
            if own.contains('.') || !home.library && (other || there && ours.is_none()) {
                return Err(d);
            }
            return Ok(ours.map(|text| {
                if !self.source.has(&own) {
                    let package = Arc::make_mut(&mut self.source.project).library();
                    self.add(own.clone(), own.clone(), format!("std/{own}.wave"), text, package);
                }
                own
            }));
        }
        if !there {
            let what = if home.name.is_empty() { "neither in the library nor as".into() } else { format!("neither in the library, nor among the dependencies of `{}`, nor as", home.name) };
            let mut d = Diag::new("E0101", at, format!("there is no module `{own}`: {what} the file `{path}`"));
            let up = folder.iter().flat_map(|r| r.ancestors().skip(1)).find(|up| up.join(&wanted).is_file());
            d.hint(match up {
                Some(up) => format!("there is one from `{}`, but modules are looked for from the folder of {}", up.display(), if home.name.is_empty() { "the file that `wave` is given" } else { "the package" }),
                None if home.name.is_empty() => "a module is looked for from the folder of the file that `wave` is given".into(),
                None => "a module is looked for from the folder of the package; another package has to stand in `[deps]` of `wave.toml`".into(),
            });
            return Err(d);
        }
        // A text that was given may have no file yet.
        let real = paths::canonical(&file).unwrap_or_else(|_| file.clone());
        let bad = |why: String| Err(Diag::new("E0903", at, why));
        if let Some(folder) = folder.as_ref().filter(|_| real != file) {
            let Ok(inside) = real.strip_prefix(folder) else {
                return bad(format!("`{path}` is a link that leads out of the folder of the program"));
            };
            let inside = paths::slashed(&inside.to_string_lossy());
            if inside != wanted && inside.eq_ignore_ascii_case(&wanted) {
                return bad(format!("the file is called `{inside}`, and not every system finds it by another spelling"));
            }
        }
        let first = self.found.get(&real).cloned();
        if let Some(i) = first.as_ref().and_then(|f| self.open.iter().position(|m| m == f)) {
            let named = |m: &String| if m.is_empty() { self.source.parts[0].name.clone() } else { m.clone() };
            let circle: Vec<String> = self.open[i..].iter().chain([&self.open[i]]).map(|m| format!("`{}`", named(m))).collect();
            let mut d = Diag::new("E0901", at, format!("these modules import each other in a circle: {}", circle.join(" imports ")));
            d.hint("move what both need into a module of its own");
            return Err(d);
        }
        match first {
            Some(first) if first == module => return Ok(Some(first)),
            Some(first) => return bad(format!("`{module}` and `{first}` are the same file")),
            None => {}
        }
        let text = match self.known.get(module) {
            Some(text) => text.clone(),
            None => match std::fs::read_to_string(&file) {
                Ok(text) => text,
                Err(e) => return bad(format!("cannot read `{path}`: {e}")),
            },
        };
        let module = module.to_string();
        self.found.insert(real, module.clone());
        self.add(module.clone(), module.clone(), path, &text, package);
        Ok(Some(module))
    }
}
