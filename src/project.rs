//! The packages that a program is made of: its own first, and then every one that it uses, itself or through another.

use crate::paths;
use crate::ast::Span;
use crate::diag::Diag;
use crate::git::Address;
use crate::package::{About, CALLS, Dep, MAIN, Manifest, Version, file_of, joined};
use crate::settings::{C, FILE, Refused, Vouched};
use crate::store::{LOCK, Store, VENDOR};
use crate::types::covers;
use std::path::{Path, PathBuf};

/// Programs that use the package as any other would.
pub const EXAMPLES: &str = "examples";
/// What was built.
pub const OUT: &str = "out";

/// The most that a package may do, as one of the `wave.toml` says it.
#[derive(Clone)]
pub struct Ceiling {
    /// Whose `wave.toml` says so, and of which package: itself, one that it uses, or one that came along with that.
    pub by: usize,
    pub of: usize,
    pub needs: Vec<String>,
}

#[derive(Clone)]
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
    /// Whether the program says that it trusts the package with the C that this answers for.
    pub trusted: bool,
    /// It has the modules of the library that are written in Wave, which are no files of this machine.
    pub library: bool,
}

#[derive(Clone)]
pub struct Project {
    pub packages: Vec<Package>,
    /// How deep calls may go in the program.
    pub calls: usize,
}

impl Default for Project {
    /// A file by itself.
    fn default() -> Project {
        Project { packages: vec![Package::plain(PathBuf::new())], calls: CALLS }
    }
}

impl Package {
    /// A folder that no `wave.toml` calls a package.
    fn plain(folder: PathBuf) -> Package {
        Package { label: String::new(), name: String::new(), version: None, real: real(&folder), folder, public: vec![], uses: vec![], ceilings: vec![], c: None, trusted: false, library: false }
    }

    fn library() -> Package {
        Package { name: "std".into(), real: None, library: true, ..Package::plain("std".into()) }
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

    /// What it says itself that it may do.
    pub fn own_ceiling(&self) -> Vec<String> {
        self.ceilings.iter().filter(|c| c.by == c.of).flat_map(|c| c.needs.clone()).collect()
    }

    /// How far it answers for its C.
    pub fn vouched(&self) -> Vouched {
        self.c.as_ref().map_or(Vouched::No, |c| c.vouched)
    }

    /// The first ceiling that does not allow `effect`.
    pub fn above(&self, effect: &str) -> Option<&Ceiling> {
        self.ceilings.iter().find(|c| !c.needs.iter().any(|have| covers(have, effect)))
    }

    /// Its name and version.
    pub fn title(&self) -> String {
        format!("{} {}", self.name, self.version.map_or(String::new(), |v| v.to_string())).trim_end().into()
    }

    /// The modules that others can import.
    pub fn modules(&self) -> &[String] {
        &self.public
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

/// How a package came here.
#[derive(Clone, PartialEq)]
pub enum Came {
    /// The package that `wave` was asked about.
    Asked,
    /// By its folder.
    Beside,
    Fetched(Address),
}

/// A package while its dependencies are being read.
pub struct Found {
    pub manifest: Manifest,
    pub folder: PathBuf,
    pub came: Came,
    /// Its name in `wave.lock`.
    label: Option<String>,
    uses: Vec<usize>,
}

/// Where a dependency is.
pub enum Whence {
    Folder(PathBuf),
    Git(Address, Version),
}

/// The packages that the program takes from a folder in the place of an address, by that and their version.
pub type Instead = Vec<(Address, Version, PathBuf)>;

impl Found {
    pub fn new(folder: PathBuf, manifest: Manifest, came: Came) -> Found {
        Found { manifest, folder, came, label: None, uses: vec![] }
    }

    /// Reads the packages that this, which is the program's own, has beside it while their address is known too.
    pub fn instead(&self) -> Result<Instead, Refused> {
        let mut all = Vec::new();
        for dep in &self.manifest.deps {
            if let (Some(git), Some(_)) = (&dep.git, &dep.path) {
                let folder = self.beside(dep);
                let manifest = self.package(dep, &folder)?;
                all.push((git.clone(), manifest.about.unwrap().version, folder));
            }
        }
        Ok(all)
    }

    /// The folder that the `path` of a row leads to.
    fn beside(&self, dep: &Dep) -> PathBuf {
        let path = &dep.path.as_ref().expect("it has one").0;
        let folder = joined(&self.folder, path);
        if real(&folder) == real(&self.folder.join(path)) { folder } else { self.folder.join(path) }
    }

    /// Where the package of a row of `[deps]` comes from. A `path` counts only while the package that has it is the
    /// program's own, or where there is nothing else.
    pub fn whence(&self, dep: &Dep, instead: &Instead) -> Result<Whence, Refused> {
        let refused = |why: String, how: &str| Err(self.refused(dep, why, how));
        let counts = match self.came {
            Came::Asked => dep.path.is_some(),
            Came::Beside => dep.path.is_some() && dep.git.is_none(),
            Came::Fetched(_) => false,
        };
        if counts {
            return Ok(Whence::Folder(self.beside(dep)));
        }
        let (Some(git), Some(version)) = (&dep.git, dep.version) else {
            return refused(format!("`{}` has only a `path`, which leads nowhere for a package that was fetched", dep.name), "its author has to name an address with `git`");
        };
        if git.local() && matches!(&self.came, Came::Fetched(from) if !from.local()) {
            return refused(format!("`{}` would be a folder of this machine, and a package from elsewhere cannot know any", dep.name), "its author has to name an address that others can reach");
        }
        let Some((_, there, folder)) = instead.iter().find(|i| i.0 == *git && i.1.line() == version.line()) else { return Ok(Whence::Git(git.clone(), version)) };
        if *there < version {
            return refused(format!("this wants version {version} of `{}`, and the `path` of the program has {there}", dep.name), "bring that folder up to date");
        }
        Ok(Whence::Folder(folder.clone()))
    }

    pub fn refused(&self, dep: &Dep, why: String, how: &str) -> Refused {
        let mut d = Diag::new("E0810", dep.at, why);
        d.hint(how);
        self.manifest.refused(d)
    }

    pub fn about(&self) -> &About {
        self.manifest.about.as_ref().expect("it was read as a package")
    }
}

impl Project {
    /// The project of the program that starts in `file`: the package around it, or only the C beside it.
    pub fn around(file: &Path) -> Result<Project, Refused> {
        let beside = file.parent().map_or_else(PathBuf::new, PathBuf::from);
        let Some((folder, manifest)) = package_around(&beside)? else {
            let c = Manifest::beside(&beside)?.and_then(|m| m.c);
            return Ok(Project { packages: vec![Package { c, ..Package::plain(beside) }], ..Project::default() });
        };
        Ok(Project::of(folder, manifest)?.of_program(file))
    }

    /// The same for the program that starts in a file of the package: one in `examples/` uses it as others do.
    pub fn of_program(self, file: &Path) -> Project {
        let beside = file.parent().map_or_else(PathBuf::new, PathBuf::from);
        let in_examples = real(&beside).zip(real(&self.packages[0].folder.join(EXAMPLES))).is_some_and(|(at, examples)| at.starts_with(examples));
        if in_examples { self.from_outside(beside) } else { self }
    }

    /// The same, seen by a program in `folder` that uses the package as others do, and may use whatever it uses.
    fn from_outside(self, folder: PathBuf) -> Project {
        let own = &self.packages[0];
        let front = own.folder.join(file_of(&own.name)).is_file();
        let uses = own.uses.iter().cloned().chain(front.then(|| (own.name.clone(), 0))).collect();
        self.used_by(folder, uses)
    }

    /// The same, seen by a program that uses only the package with that number, which gets the next one.
    pub fn seen(&self, package: usize) -> Project {
        // In a file there is no other, so nothing is imported from there.
        let nowhere = self.packages[package].folder.join(FILE);
        let mut all = self.clone();
        // What this program allows it says nothing about the package.
        all.packages.iter_mut().for_each(|p| p.ceilings.retain(|c| c.by == c.of));
        all.used_by(nowhere, vec![(self.packages[package].name.clone(), package)])
    }

    /// The same with a program in front that is in no package and uses these.
    fn used_by(mut self, folder: PathBuf, uses: Vec<(String, usize)>) -> Project {
        let later = |i: usize| i + 1;
        for p in &mut self.packages {
            p.uses.iter_mut().for_each(|u| u.1 = later(u.1));
            p.ceilings.iter_mut().for_each(|c| (c.by, c.of) = (later(c.by), later(c.of)));
        }
        // What is in front of the package is in none, and says nothing of how deep its calls may go.
        self.calls = CALLS;
        let own = &mut self.packages[0];
        own.label = label(&own.name, own.version.expect("a package has one"));
        let uses = uses.into_iter().map(|(name, i)| (name, later(i))).collect();
        self.packages.insert(0, Package { uses, ..Package::plain(folder) });
        self
    }

    /// The package in `folder` with all that it uses.
    pub fn of(folder: PathBuf, manifest: Manifest) -> Result<Project, Refused> {
        let store = Store::beside(&folder)?;
        let (file, about) = (manifest.file.clone(), manifest.about.as_ref().expect("it was read as a package"));
        let (at, trust) = (about.at, about.trust.clone());
        let project = Project::with(Found::new(folder, manifest, Came::Asked), &store)?;
        match project.trust(&trust, at) {
            None => Ok(project),
            Some(d) => Err(Refused { path: file.0, text: file.1, diags: vec![d] }),
        }
    }

    /// The packages that answer for C of their own, and that the program does not say it trusts.
    pub fn untrusted(&self) -> Vec<&Package> {
        self.packages.iter().skip(1).filter(|p| p.vouched() != Vouched::No && !p.trusted).collect()
    }

    /// What is wrong with whom the program trusts, all of it at once.
    fn trust(&self, given: &[(String, Span)], at: Span) -> Option<Diag> {
        if let Some((name, at)) = given.iter().find(|(name, _)| !self.packages.iter().skip(1).any(|p| p.name == *name && p.vouched() != Vouched::No)) {
            let mut d = Diag::new("E0810", *at, format!("no package `{name}` in this program answers for C of its own, so there is nothing to trust it with"));
            d.hint("leave it out");
            return Some(d);
        }
        let asking = self.untrusted();
        if asking.is_empty() {
            return None;
        }
        // Whoever has it by another package may never have heard of it.
        let told = |p: &&Package| {
            let direct = self.packages[0].uses.iter().any(|u| self.packages[u.1].label == p.label);
            let user = self.packages.iter().find(|q| q.uses.iter().any(|u| self.packages[u.1].label == p.label)).map_or("", |q| &q.name);
            format!("`{}`{}", p.name, if direct { String::new() } else { format!(", which `{user}` brings along,") })
        };
        let names: Vec<String> = asking.iter().map(told).collect();
        let (answer, it) = if names.len() == 1 { ("answers", "it") } else { ("answer", "them") };
        let mut d = Diag::new("E0550", at, format!("{} {answer} for C that no signature shows, and this program does not say that it trusts {it}", names.join(" and ")));
        let mut all: Vec<String> = given.iter().map(|g| &g.0).chain(asking.iter().map(|p| &p.name)).map(|n| format!("\"{n}\"")).collect();
        all.dedup();
        d.owner(format!("only the owner of the program may say so: write `trust = [{}]` under `[package]`", all.join(", ")));
        Some(d)
    }

    /// The project of a package with what `store` has locked.
    pub fn with(root: Found, store: &Store) -> Result<Project, Refused> {
        let mut all = vec![root];
        let instead = all[0].instead()?;
        let mut next = 0;
        while next < all.len() {
            let from = &all[next];
            let mut uses = Vec::new();
            let mut new: Vec<Found> = Vec::new();
            for dep in &from.manifest.deps {
                let found = from.locked(dep, &instead, store)?;
                let known = all.iter().chain(&new).position(|f| real(&f.folder) == real(&found.folder));
                uses.push(known.unwrap_or(all.len() + new.len()));
                if known.is_none() {
                    new.push(found);
                }
            }
            all[next].uses = uses;
            all.extend(new);
            next += 1;
        }
        if let Some(refused) = circle(&all, 0, &mut vec![0], &mut vec![]) {
            return Err(refused);
        }
        let calls = all[0].about().calls;
        Ok(Project { packages: packages(all), calls })
    }

    /// The package around the folder that `wave` was started in.
    pub fn here() -> Result<Option<Project>, Refused> {
        package_around(Path::new(""))?.map(|(folder, manifest)| Project::of(folder, manifest)).transpose()
    }

    /// The number of the package with the library's modules, which is there once somebody asks for it.
    pub fn library(&mut self) -> usize {
        self.packages.iter().position(|p| p.library).unwrap_or_else(|| {
            self.packages.push(Package::library());
            self.packages.len() - 1
        })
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
        let own = |p: &Package| p.own_ceiling().into_iter().filter(|n| n != "ffi" || p.vouched() == Vouched::No).collect::<Vec<_>>();
        let mut all: Vec<String> = found.iter().flat_map(|i| own(&self.packages[*i])).collect();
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
pub fn real(folder: &Path) -> Option<PathBuf> {
    paths::canonical(if folder.as_os_str().is_empty() { Path::new(".") } else { folder }).ok()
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
pub fn package_around(folder: &Path) -> Result<Option<(PathBuf, Manifest)>, Refused> {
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

impl Found {
    /// The package in `folder`, if it is the one that a row of `[deps]` means.
    pub fn package(&self, dep: &Dep, folder: &Path) -> Result<Manifest, Refused> {
        let refused = |why: String, how: &str| Err(self.refused(dep, why, how));
        let place = folder.join(FILE);
        let Some(manifest) = Manifest::beside(folder)? else {
            return refused(format!("there is no package `{}`: `{}` is not there", dep.name, place.display()), "a `path` starts in the folder of this `wave.toml`");
        };
        let Some(about) = &manifest.about else {
            return refused(format!("`{}` has no `[package]`", place.display()), "what others use says its name, its version and the most that it may do");
        };
        if about.name != dep.name {
            return refused(format!("the package there is called `{}`, and not `{}`", about.name, dep.name), "a dependency has the name that its package has");
        }
        if !folder.join(file_of(&about.name)).is_file() {
            return refused(format!("`{0}` has no `{0}.wave`, so there is nothing to import", dep.name), &format!("a package with only `{MAIN}.wave` is a program"));
        }
        if let Some(wants) = dep.version.filter(|v| about.version < *v || about.version.line() != v.line()) {
            return refused(format!("the package `{}` is there in version {}, and this wants {wants} or a later one of the same line", dep.name, about.version), "versions of one line begin with the same number, and before 1.0 with the same two");
        }
        Ok(manifest)
    }

    /// The same by what the project has locked, with its name there.
    fn locked(&self, dep: &Dep, instead: &Instead, store: &Store) -> Result<Found, Refused> {
        let (folder, came, label) = match self.whence(dep, instead)? {
            Whence::Folder(folder) => (folder, Came::Beside, None),
            Whence::Git(git, version) => {
                let Some(row) = store.find(&git, version) else {
                    return Err(self.refused(dep, format!("`{LOCK}` has no version {version} of `{}`, or a later one that would do", dep.name), &format!("`wave update` shows what would bring `{LOCK}` up to date")));
                };
                let folder = store.folder(row).map_err(|why| self.refused(dep, why, "nothing was changed"))?;
                (folder, Came::Fetched(git), Some(row.label.clone()))
            }
        };
        Ok(Found { label, ..Found::new(folder.clone(), self.package(dep, &folder)?, came) })
    }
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

pub fn label(name: &str, version: Version) -> String {
    format!("{name}@{}", version.line_name())
}

/// `label`, or with a number behind it if there is one already: two authors may call their packages alike.
pub fn apart(label: String, taken: &[String]) -> String {
    (1..).map(|n| if n == 1 { label.clone() } else { format!("{label}-{n}") }).find(|l| !taken.contains(l)).unwrap()
}

fn packages(all: Vec<Found>) -> Vec<Package> {
    let mut labels: Vec<String> = vec![String::new()];
    for f in &all[1..] {
        let wanted = f.label.clone().unwrap_or_else(|| label(&f.about().name, f.about().version));
        labels.push(apart(wanted, &labels));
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
    let trust = all[0].about().trust.clone();
    let parts = all.into_iter().zip(labels).zip(ceilings);
    parts.map(|((f, label), mut ceilings)| {
        let Some(about) = f.manifest.about else { unreachable!("each was read as a package") };
        let uses = f.manifest.deps.iter().map(|d| d.name.clone()).zip(f.uses).collect();
        // The C that it answers for is a matter of trust, and of no ceiling but its own.
        if f.manifest.c.as_ref().is_some_and(|c| c.vouched != Vouched::No) {
            ceilings.iter_mut().filter(|c| c.by != c.of).for_each(|c| c.needs.push("ffi".into()));
        }
        let trusted = trust.iter().any(|t| t.0 == about.name);
        Package { label, name: about.name, version: Some(about.version), public: about.public, uses, ceilings, c: f.manifest.c, trusted, ..Package::plain(f.folder) }
    }).collect()
}
