//! The packages that a program is made of: its own first, and then every one that it uses, itself or through another.

use crate::ast::Span;
use crate::diag::Diag;
use crate::package::{About, Dep, MAIN, Manifest, Version, file_of, joined};
use crate::settings::{C, FILE, Refused};
use crate::types::covers;
use std::path::{Path, PathBuf};

/// Programs that use the package as any other would.
pub const EXAMPLES: &str = "examples";
/// What was built.
pub const OUT: &str = "out";
/// Copies of the dependencies.
const VENDOR: &str = "vendor";

/// The most that a package may do, as one of the `wave.toml` says it.
#[derive(Clone)]
pub struct Ceiling {
    /// Whose `wave.toml` says so, and of which package: itself, one that it uses, or one that came along with that.
    pub by: usize,
    pub of: usize,
    pub needs: Vec<String>,
}

pub struct Package {
    /// What the names of its modules begin with: `png@1`, or "" for the package of the program.
    pub label: String,
    /// "" where nothing says it.
    pub name: String,
    pub version: Option<Version>,
    /// As it is printed, and as the system calls it.
    pub folder: PathBuf,
    pub real: Option<PathBuf>,
    public: Vec<String>,
    /// The packages that it can import, by name.
    pub uses: Vec<(String, usize)>,
    /// It may do what all of them allow.
    pub ceilings: Vec<Ceiling>,
    pub c: Option<C>,
}

pub struct Project {
    pub packages: Vec<Package>,
}

impl Default for Project {
    /// A file by itself.
    fn default() -> Project {
        Project { packages: vec![Package::plain(PathBuf::new())] }
    }
}

impl Package {
    /// A folder that no `wave.toml` calls a package.
    fn plain(folder: PathBuf) -> Package {
        Package { label: String::new(), name: String::new(), version: None, real: real(&folder), folder, public: vec![], uses: vec![], ceilings: vec![], c: None }
    }

    /// The full name of its module `own`, which is a file in its folder.
    pub fn module(&self, own: &str) -> String {
        if self.label.is_empty() {
            own.into()
        } else if own == self.name {
            self.label.clone()
        } else {
            format!("{}.{own}", self.label)
        }
    }

    /// The other way round: what its own files write behind `import`.
    pub fn own<'m>(&'m self, module: &'m str) -> &'m str {
        if self.label.is_empty() { module } else { module.strip_prefix(&self.label).map_or(module, |rest| rest.strip_prefix('.').unwrap_or(&self.name)) }
    }

    /// The module that others import as `wanted`, if it is there for them.
    pub fn shows(&self, wanted: &str) -> Option<&str> {
        let known = self.public.iter().find(|p| *p == wanted)?;
        Some(known.strip_prefix(&self.name)?.strip_prefix('.').unwrap_or(&self.name))
    }

    /// The first ceiling that does not allow `effect`.
    pub fn above(&self, effect: &str) -> Option<&Ceiling> {
        self.ceilings.iter().find(|c| !c.needs.iter().any(|have| covers(have, effect)))
    }

    /// Its name and version.
    pub fn title(&self) -> String {
        format!("{} {}", self.name, self.version.map_or(String::new(), |v| v.to_string())).trim_end().into()
    }

    /// What others see of it, for a message.
    pub fn shown(&self) -> String {
        self.public.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>().join(", ")
    }

    /// Whether other packages see all of the types in this module of its own.
    pub fn opens(&self, own: &str) -> bool {
        self.public.iter().any(|p| self.shows(p) == Some(own))
    }
}

/// A package while its dependencies are being read.
struct Found {
    manifest: Manifest,
    folder: PathBuf,
    uses: Vec<usize>,
}

impl Found {
    fn about(&self) -> &About {
        self.manifest.about.as_ref().expect("it was read as a package")
    }
}

impl Project {
    /// The project of the program that starts in `file`: the package around it, or only the C beside it.
    pub fn around(file: &Path) -> Result<Project, Refused> {
        let beside = file.parent().map_or_else(PathBuf::new, PathBuf::from);
        let Some((folder, manifest)) = package_around(&beside)? else {
            let c = Manifest::beside(&beside)?.and_then(|m| m.c);
            return Ok(Project { packages: vec![Package { c, ..Package::plain(beside) }] });
        };
        let own = Project::of(folder.clone(), manifest)?;
        let in_examples = real(&beside).zip(real(&folder.join(EXAMPLES))).is_some_and(|(at, examples)| at.starts_with(examples));
        Ok(if in_examples { own.from_outside(beside) } else { own })
    }

    /// The same, seen by a program in `folder` that uses the package as others do, and may use whatever it uses.
    fn from_outside(mut self, folder: PathBuf) -> Project {
        let later = |i: usize| i + 1;
        for p in &mut self.packages {
            p.uses.iter_mut().for_each(|u| u.1 = later(u.1));
            p.ceilings.iter_mut().for_each(|c| (c.by, c.of) = (later(c.by), later(c.of)));
        }
        let own = &mut self.packages[0];
        let front = own.folder.join(file_of(&own.name)).is_file();
        own.label = label(&own.name, own.version.expect("a package has one"));
        let uses = own.uses.iter().cloned().chain(front.then(|| (own.name.clone(), 1))).collect();
        self.packages.insert(0, Package { uses, ..Package::plain(folder) });
        self
    }

    /// The package in `folder` with all that it uses.
    pub fn of(folder: PathBuf, manifest: Manifest) -> Result<Project, Refused> {
        let mut all = vec![Found { manifest, folder, uses: vec![] }];
        let mut next = 0;
        while next < all.len() {
            let from = &all[next];
            let mut uses = Vec::new();
            let mut new: Vec<Found> = Vec::new();
            for dep in &from.manifest.deps {
                let (folder, manifest) = read(from, dep)?;
                                let known = all.iter().chain(&new).position(|f| real(&f.folder) == real(&folder));
                uses.push(known.unwrap_or(all.len() + new.len()));
                if known.is_none() {
                    new.push(Found { manifest, folder, uses: vec![] });
                }
            }
            all[next].uses = uses;
            all.extend(new);
            next += 1;
        }
        if let Some(refused) = circle(&all, 0, &mut vec![0], &mut vec![]) {
            return Err(refused);
        }
        Ok(Project { packages: packages(all) })
    }

    /// The package around the folder that `wave` was started in.
    pub fn here() -> Result<Option<Project>, Refused> {
        package_around(Path::new(""))?.map(|(folder, manifest)| Project::of(folder, manifest)).transpose()
    }

    /// Where the package starts as a program, or as a library.
    pub fn start(&self, library: bool) -> Option<PathBuf> {
        let own = &self.packages[0];
        let file = own.folder.join(file_of(if library { &own.name } else { MAIN }));
        file.is_file().then_some(file)
    }

    /// The most that this package may do together with all that it brings along, as each says it of itself.
    pub fn asks(&self, package: usize) -> Vec<String> {
        let (mut found, mut i) = (vec![package], 0);
        while i < found.len() {
            let new: Vec<usize> = self.packages[found[i]].uses.iter().map(|u| u.1).filter(|u| !found.contains(u)).collect();
            found.extend(new);
            i += 1;
        }
        let mut all: Vec<String> = found.iter().flat_map(|i| &self.packages[*i].ceilings).filter(|c| c.by == c.of).flat_map(|c| c.needs.clone()).collect();
        all.sort();
        all.dedup();
        let wider = |n: &String| all.iter().any(|m| m != n && covers(m, n));
        all.iter().filter(|n| !wider(n)).cloned().collect()
    }

    /// Where what is built from it goes.
    pub fn out(&self) -> PathBuf {
        self.packages[0].folder.join(OUT).join(format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH))
    }

    /// Every file of the package, in the order in which they are looked at as programs. A file that an earlier one imports
    /// needs no look of its own.
    pub fn programs(&self) -> Result<Vec<PathBuf>, (String, std::io::Error)> {
        let folder = &self.packages[0].folder;
        let mut found = Vec::new();
        files(folder, &mut found).map_err(|e| (folder.display().to_string(), e))?;
        let first = [MAIN, &self.packages[0].name].map(|f| folder.join(file_of(f)));
        found.sort_by_key(|f| {
            let inside = f.strip_prefix(folder).unwrap_or(f);
            // An example of several files is a folder, and its first file has the folder's name.
            let leads = f.parent().and_then(Path::file_name) == f.file_stem();
            (inside.starts_with(EXAMPLES), first.iter().position(|p| p == f).unwrap_or(first.len()), inside.components().count(), !leads, inside.to_path_buf())
        });
        Ok(found)
    }
}

/// A folder as the system calls it. That without a name is the one that `wave` was started in.
fn real(folder: &Path) -> Option<PathBuf> {
    if folder.as_os_str().is_empty() { Path::new(".") } else { folder }.canonicalize().ok()
}

/// The files of Wave below `folder`, without those of other packages, of what was built, and of hidden folders.
pub fn files(folder: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let here = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
    for entry in std::fs::read_dir(here)? {
        let entry = entry?;
        let (name, path) = (entry.file_name(), folder.join(entry.file_name()));
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        // A link to a folder is not followed: it may lead back up.
        if entry.file_type()?.is_dir() {
            if ![OUT, VENDOR].iter().any(|n| name == *n) && !path.join(FILE).is_file() {
                files(&path, out)?;
            }
        } else if path.extension().is_some_and(|e| e == "wave") {
            out.push(path);
        }
    }
    Ok(())
}

/// The nearest package that has `folder` in it. What stands in the folder itself decides before all further up.
fn package_around(folder: &Path) -> Result<Option<(PathBuf, Manifest)>, Refused> {
    let mut at = folder.to_path_buf();
    loop {
        let Some(place) = real(&at) else { return Ok(None) };
        if let Some(manifest) = Manifest::beside(&at)? {
            if manifest.about.is_some() {
                return Ok(Some((at, manifest)));
            }
            if at == folder {
                return Ok(None);
            }
        }
        if place.parent().is_none() {
            return Ok(None);
        }
        let up = joined(&at, "..");
        // Where `at` is a link, its name does not say what is above it.
        at = if real(&up).as_deref() == place.parent() { up } else { place.parent().unwrap().into() };
    }
}

/// The package that a row of `[deps]` means.
fn read(from: &Found, dep: &Dep) -> Result<(PathBuf, Manifest), Refused> {
    let refused = |at: Span, why: String, how: &str| {
        let mut d = Diag::new("E0810", at, why);
        d.hint(how);
        Err(from.manifest.refused(d))
    };
    let (path, at) = dep.path.as_ref().expect("there is nothing else yet");
    let folder = joined(&from.folder, path);
    let folder = if real(&folder) == real(&from.folder.join(path)) { folder } else { from.folder.join(path) };
    let Some(manifest) = Manifest::beside(&folder)? else {
        return refused(*at, format!("there is no package `{}`: `{}` is not there", dep.name, folder.join(FILE).display()), "the path starts in the folder of this `wave.toml`");
    };
    let Some(about) = &manifest.about else {
        return refused(*at, format!("`{}` has no `[package]`", folder.join(FILE).display()), "what others use says its name, its version and the most that it may do");
    };
    if about.name != dep.name {
        return refused(dep.at, format!("the package in `{path}` is called `{}`", about.name), "a dependency has the name that its package has");
    }
    if !folder.join(file_of(&about.name)).is_file() {
        return refused(dep.at, format!("`{0}` has no `{0}.wave`, so there is nothing to import", dep.name), &format!("a package with only `{MAIN}.wave` is a program"));
    }
    if let Some(wants) = dep.version.filter(|v| about.version < *v || about.version.line() != v.line()) {
        return refused(dep.at, format!("the package in `{path}` is version {}, and this wants {wants} or a later one of the same line", about.version), "versions of one line begin with the same number, and before 1.0 with the same two");
    }
    Ok((folder, manifest))
}

/// Why nothing can be built where packages use each other in a circle.
fn circle(all: &[Found], at: usize, open: &mut Vec<usize>, done: &mut Vec<usize>) -> Option<Refused> {
    for (dep, to) in all[at].manifest.deps.iter().zip(&all[at].uses) {
        if let Some(i) = open.iter().position(|o| o == to) {
            let names: Vec<String> = open[i..].iter().chain([to]).map(|p| format!("`{}`", all[*p].about().name)).collect();
            let mut d = Diag::new("E0901", dep.at, format!("these packages use each other in a circle: {}", names.join(" uses ")));
            d.hint("move what both need into a package of its own");
            return Some(all[at].manifest.refused(d));
        }
        if done.contains(to) {
            continue;
        }
        open.push(*to);
        let found = circle(all, *to, open, done);
        open.pop();
        if found.is_some() {
            return found;
        }
        done.push(*to);
    }
    None
}

fn label(name: &str, version: Version) -> String {
    format!("{name}@{}", version.line_name())
}

fn packages(all: Vec<Found>) -> Vec<Package> {
    let mut labels: Vec<String> = vec![String::new()];
    for f in &all[1..] {
        let label = label(&f.about().name, f.about().version);
        // Two authors may call their packages alike.
        let same = labels.iter().filter(|l| **l == label || l.starts_with(&format!("{label}-"))).count();
        labels.push(if same == 0 { label } else { format!("{label}-{}", same + 1) });
    }
    let mut ceilings: Vec<Vec<Ceiling>> = all.iter().enumerate().map(|(i, f)| vec![Ceiling { by: i, of: i, needs: f.about().needs.clone() }]).collect();
    // What a package is allowed holds for all that it brings along too. Its own ceiling does not: it calls what needs more in
    // vain, since that shows in its own signatures.
    let mut todo = vec![0];
    while let Some(from) = todo.pop() {
        for (dep, to) in all[from].manifest.deps.iter().zip(&all[from].uses) {
            let given: Vec<Ceiling> = ceilings[from].iter().filter(|c| c.by != c.of).cloned().chain([Ceiling { by: from, of: *to, needs: dep.needs.clone() }]).collect();
            let new: Vec<Ceiling> = given.into_iter().filter(|g| !ceilings[*to].iter().any(|c| (c.by, c.of) == (g.by, g.of))).collect();
            if !new.is_empty() {
                ceilings[*to].extend(new);
                todo.push(*to);
            }
        }
    }
    let parts = all.into_iter().zip(labels).zip(ceilings);
    parts.map(|((f, label), ceilings)| {
        let Some(about) = f.manifest.about else { unreachable!("each was read as a package") };
        let uses = f.manifest.deps.iter().map(|d| d.name.clone()).zip(f.uses).collect();
        Package { label, name: about.name, version: Some(about.version), public: about.public, uses, ceilings, c: f.manifest.c, ..Package::plain(f.folder) }
    }).collect()
}
