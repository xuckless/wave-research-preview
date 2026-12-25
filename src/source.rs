//! The files of a program. Their texts lie one behind the other, so a position also says which file it is in.

use crate::ast::{File, Path, Span};
use crate::defs::{self, Def};
use crate::diag::{Class, Diag, Edit, applied};
use crate::lex::Token;
use crate::parse::parse_all;
use crate::types::library_modules;
use std::collections::HashMap;
use std::path::PathBuf;

pub struct Part {
    /// `geo.shapes`, or "" for the file that `wave` was given.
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
}

/// Files that were read already, by module. They need not be what is on the disk.
pub type Texts = HashMap<String, String>;

struct Loader<'a> {
    source: Source,
    known: &'a Texts,
    /// Where the modules are looked for, as it is printed and as the system calls it.
    folder: PathBuf,
    real: Option<PathBuf>,
    /// The place of each file, once links are followed, and its module.
    found: HashMap<PathBuf, String>,
    /// The modules whose imports are being read.
    open: Vec<String>,
}

/// The last part of a module's name, which is what an importing file calls it.
pub fn short(module: &str) -> &str {
    module.rsplit('.').next().unwrap()
}

/// A full name as its module and its own name. The module of the first file is "".
pub fn apart(name: &str) -> (&str, &str) {
    name.rsplit_once('.').unwrap_or(("", name))
}

/// The full name of what `module` calls `own`.
pub fn whole(module: &str, own: &str) -> String {
    if module.is_empty() { own.into() } else { format!("{module}.{own}") }
}

impl Source {
    /// Reads and parses `path` and every file it reaches, each once. What `known` holds is not read again.
    pub fn load(path: &str, known: &Texts) -> Source {
        let folder = std::path::Path::new(path).parent().map_or_else(PathBuf::new, PathBuf::from);
        let here = if folder.as_os_str().is_empty() { std::path::Path::new(".") } else { &folder };
        let mut l = Loader { source: Source::default(), known, real: here.canonicalize().ok(), folder, found: HashMap::new(), open: Vec::new() };
        l.found.extend(std::path::Path::new(path).canonicalize().ok().map(|real| (real, String::new())));
        let name = std::path::Path::new(path).file_stem().and_then(|s| s.to_str()).unwrap_or(path);
        l.add(String::new(), name.into(), path.into(), &known[""]);
        l.source
    }

    /// The same program with other texts. Only a file that none of them is gets read.
    pub fn with(&self, texts: &Texts) -> Source {
        Source::load(&self.parts[0].path, texts)
    }

    /// One file by itself, whatever it imports, to say where something is in it.
    pub fn alone(path: &str, text: String) -> Source {
        let part = Part { module: String::new(), name: String::new(), path: path.into(), start: 0, end: text.len(), file: File::default(), toks: Vec::new(), names: HashMap::new() };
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

    pub fn imports(&self, module: &str, at: Span) -> bool {
        self.part(at).is_some_and(|p| p.file.imports.iter().any(|i| i.text() == module))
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
    fn add(&mut self, module: String, name: String, path: String, text: &str) {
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
        self.source.parts.push(Part { module: module.clone(), name, path, start, end, file, toks, names: HashMap::new() });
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
            match self.import(at, &module) {
                Ok(true) => drop(self.source.parts[i].names.insert(short(&module).into(), module)),
                Ok(false) => {}
                Err(d) => self.source.refused.push(d),
            }
        }
        self.open.pop();
    }

    /// Whether `module` is one of the program's, which is read then. One of the library is looked at by `types::collect`.
    fn import(&mut self, at: Span, module: &str) -> Result<bool, Diag> {
        let wanted = module.replace('.', "/") + ".wave";
        let file = self.folder.join(&wanted);
        let path = file.display().to_string();
        let there = self.known.contains_key(module) || file.is_file();
        if library_modules().any(|m| m == short(module)) {
            let mut d = Diag::new("E0902", at, format!("`{path}` has the name of the library's module `{}`", short(module)));
            d.hint("rename the file");
            return if module.contains('.') || there { Err(d) } else { Ok(false) };
        }
        if !there {
            let mut d = Diag::new("E0101", at, format!("there is no module `{module}`: neither in the library nor as the file `{path}`"));
            let up = self.real.iter().flat_map(|r| r.ancestors().skip(1)).find(|up| up.join(&wanted).is_file());
            d.hint(match up {
                Some(up) => format!("there is one from `{}`, but modules are looked for from the folder of the file that `wave` is given", up.display()),
                None => "a module is looked for from the folder of the file that `wave` is given".into(),
            });
            return Err(d);
        }
        // A text that was given may have no file yet.
        let real = file.canonicalize().unwrap_or_else(|_| file.clone());
        let bad = |why: String| Err(Diag::new("E0903", at, why));
        if let Some(folder) = self.real.as_ref().filter(|_| real != file) {
            let Ok(inside) = real.strip_prefix(folder) else {
                return bad(format!("`{path}` is a link that leads out of the folder of the program"));
            };
            let inside = inside.to_string_lossy();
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
            Some(first) if first == module => return Ok(true),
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
        self.found.insert(real, module.into());
        self.add(module.into(), module.into(), path, &text);
        Ok(true)
    }
}
