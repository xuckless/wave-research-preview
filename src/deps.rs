//! Changes the dependencies of a package: which versions a program is made of, and the commands that show a change and make
//! it once its owner accepts.

use crate::paths;
use crate::ast::{Item, ItemKind};
use crate::content;
use crate::git::{self, Address};
use crate::package::{About, Manifest, Version, file_of};
use crate::parse::parse;
use crate::project::{Came, Found, Project, Whence, apart, label};
use crate::settings::{FILE, Read, Refused, Section, Vouched};
use crate::store::{self, LOCK, Locked, Store, VENDOR};
use crate::types::{covers, has};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// How many versions of packages may be looked at for one program.
const MOST: usize = 1000;

/// Why a command did nothing: something in a `wave.toml`, or anything else.
pub enum Not {
    Settings(Refused),
    Said(String),
}

impl From<Refused> for Not {
    fn from(refused: Refused) -> Not {
        Not::Settings(refused)
    }
}

impl From<String> for Not {
    fn from(why: String) -> Not {
        Not::Said(why)
    }
}

type Done = Result<String, Not>;

/// A version of a package that was looked at.
struct Seen {
    git: Address,
    version: Version,
    content: String,
    found: Found,
}

/// The rows of `wave.lock` for a package with these settings. Of each line of a package it is the highest of all versions that
/// somebody asks for: the lowest that will do for everybody. Whoever asks counts, also a version that is not taken in the
/// end, so no order of asking makes a difference. What `known` has is not fetched again.
pub fn solve(root: Found, known: &Store) -> Result<Vec<Locked>, Not> {
    let instead = root.instead()?;
    let (mut beside, mut seen): (Vec<Found>, Vec<Seen>) = (vec![root], vec![]);
    let (mut next, mut next_seen) = (0, 0);
    while next < beside.len() || next_seen < seen.len() {
        let from = if next < beside.len() { &beside[next] } else { &seen[next_seen].found };
        let mut new = Vec::new();
        for dep in &from.manifest.deps {
            match from.whence(dep, &instead)? {
                Whence::Folder(folder) if beside.iter().any(|f| f.folder == folder) => {}
                Whence::Folder(folder) => new.push((Found::new(folder.clone(), from.package(dep, &folder)?, Came::Beside), None)),
                Whence::Git(git, version) if seen.iter().any(|s| s.git == git && s.version == version) => {}
                Whence::Git(git, version) => {
                    let row = known.locked.iter().find(|l| l.git == git && l.version == version);
                    let got = row.map_or_else(|| store::fetch(&git, version), |row| Ok((row.content.clone(), known.folder(row)?)));
                    let (content, folder) = got.map_err(|why| from.refused(dep, why, "nothing was changed"))?;
                    let manifest = from.package(dep, &folder)?;
                    let says = manifest.about.as_ref().unwrap().version;
                    if says != version {
                        return Err(from.refused(dep, format!("the tag {} of `{}` has a package that says it is version {says}", git::tag(version), dep.name), "its author has to repair that").into());
                    }
                    new.push((Found::new(folder, manifest, Came::Fetched(git.clone())), Some((git, version, content))));
                }
            }
        }
        if next < beside.len() { next += 1 } else { next_seen += 1 }
        for (found, of) in new {
            match of {
                None => beside.push(found),
                Some((git, version, _)) if seen.iter().any(|s| s.git == git && s.version == version) => {}
                Some((git, version, content)) => seen.push(Seen { git, version, content, found }),
            }
        }
        if seen.len() + beside.len() > MOST {
            return Err(Not::Said(format!("this program would be made of more than {MOST} packages")));
        }
    }
    let highest = |git: &Address, version: Version| seen.iter().filter(|s| s.git == *git && s.version.line() == version.line()).max_by_key(|s| s.version).expect("it was looked at");
    let mut taken: Vec<&Seen> = Vec::new();
    let mut todo: Vec<&Found> = vec![&beside[0]];
    let mut passed: Vec<PathBuf> = Vec::new();
    while let Some(from) = todo.pop() {
        for dep in &from.manifest.deps {
            match from.whence(dep, &instead)? {
                Whence::Folder(folder) => if !passed.contains(&folder) {
                    todo.push(beside.iter().find(|f| f.folder == folder).expect("it was read"));
                    passed.push(folder);
                },
                Whence::Git(git, version) => {
                    let best = highest(&git, version);
                    if !taken.iter().any(|t| std::ptr::eq(*t, best)) {
                        taken.push(best);
                        todo.push(&best.found);
                    }
                }
            }
        }
    }
    taken.sort_by(|a, b| (&a.found.about().name, a.version, a.git.text()).cmp(&(&b.found.about().name, b.version, b.git.text())));
    let mut rows: Vec<Locked> = Vec::new();
    for s in taken {
        let labels: Vec<String> = rows.iter().map(|r| r.label.clone()).collect();
        let about = s.found.about();
        rows.push(Locked { label: apart(label(&about.name, s.version), &labels), git: s.git.clone(), version: s.version, content: s.content.clone(), effects: effects(&s.found.folder, about)?, vouches: s.found.manifest.c.as_ref().is_some_and(|c| c.vouched != Vouched::No) });
    }
    Ok(rows)
}

/// What the public functions of a package need, by its signatures.
fn effects(folder: &Path, about: &About) -> Result<Vec<String>, String> {
    let mut all = BTreeSet::new();
    for module in &about.public {
        let own = module.strip_prefix(&about.name).unwrap().strip_prefix('.').unwrap_or(&about.name);
        let path = folder.join(file_of(own));
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let (file, _) = parse(&text).map_err(|d| format!("{}:{}:{}: {} {}", path.display(), d.at.line, d.at.col, d.code, d.message))?;
        all.extend(file.items.iter().flat_map(needs).filter(|n| has(n).is_some()));
    }
    Ok(all.into_iter().collect())
}

/// What the clauses of an item that others can use say behind `needs`.
fn needs(item: &Item) -> Vec<String> {
    let heads = match &item.kind {
        ItemKind::Fn(f) | ItemKind::ExternC(_, f) if item.public => vec![&f.head],
        ItemKind::Interface(_, heads) if item.public => heads.iter().collect(),
        ItemKind::Impl { fns, .. } => fns.iter().map(|f| &f.head).collect(),
        ItemKind::Fn(_) | ItemKind::ExternC(..) | ItemKind::Interface(..) | ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Test(..) => vec![],
    };
    heads.into_iter().flat_map(|h| &h.needs).map(|e| e.path.text()).collect()
}

/// What the owner of the program says to a change.
#[derive(Default)]
pub struct Consent {
    pub given: bool,
    /// The effects that the owner allows by their names.
    pub allowed: Vec<String>,
    /// The packages that the owner trusts with their C, by name.
    pub trusted: Vec<String>,
}

impl Consent {
    /// Reads `--accept` and `--allow a,b` behind a command.
    pub fn read<'a>(words: &[&'a str]) -> Option<(Vec<&'a str>, Consent)> {
        let (mut rest, mut consent, mut words) = (Vec::new(), Consent::default(), words);
        while let [word, more @ ..] = words {
            words = more;
            match (*word, more) {
                ("--accept", _) => consent.given = true,
                ("--allow", [list, more @ ..]) => {
                    consent.allowed = list.split(',').map(String::from).collect();
                    words = more;
                }
                ("--trust", [list, more @ ..]) => {
                    consent.trusted = list.split(',').map(String::from).collect();
                    words = more;
                }
                (word, _) => rest.push(word),
            }
        }
        consent.allowed.iter().all(|e| has(e).is_some()).then_some((rest, consent))
    }

    /// Which of these nobody has allowed.
    pub fn lacks(&self, wanted: &[String]) -> Vec<String> {
        wanted.iter().filter(|w| !self.allowed.iter().any(|a| covers(a, w))).cloned().collect()
    }

    /// What the owner still has to say before these effects and packages come in: as a sentence, and behind the command.
    pub fn asks(&self, effects: &[String], trust: &[String]) -> (String, String) {
        let row = |word: &str, all: &[String]| if all.is_empty() { String::new() } else { format!(" --{word} {}", all.join(",")) };
        let untold: Vec<String> = trust.iter().filter(|t| !self.trusted.contains(t)).cloned().collect();
        let lacks = [(self.lacks(effects), "allowed"), (untold, "said to trust the C of")];
        let told = lacks.iter().filter(|l| self.given && !l.0.is_empty()).map(|(all, what)| format!("Nobody has {what} {}. ", all.join(", "))).collect();
        (told, row("allow", effects) + &row("trust", trust))
    }

    /// Whether nothing of that is open.
    pub fn covers(&self, effects: &[String], trust: &[String]) -> bool {
        self.given && self.lacks(effects).is_empty() && trust.iter().all(|t| self.trusted.contains(t))
    }
}

/// The package around this folder, whose settings are to change.
pub struct Own {
    pub folder: PathBuf,
    pub manifest: Manifest,
    pub store: Store,
}

impl Own {
    pub fn here() -> Result<Own, Not> {
        let (folder, manifest) = crate::project::package_around(Path::new(""))?.ok_or(format!("this folder is in no package: there is no `{FILE}` with a `[package]` here or above"))?;
        let store = Store::beside(&folder)?;
        Ok(Own { folder, manifest, store })
    }

    pub fn text(&self) -> &str {
        &self.manifest.file.1
    }

    /// The package with these settings, which are not written yet.
    pub fn draft(&self, settings: String) -> Result<Found, Not> {
        let folder = if self.folder.as_os_str().is_empty() { Path::new(".") } else { &self.folder };
        let real = paths::canonical(&folder).map_err(|e| format!("{}: {e}", folder.display()))?;
        Ok(Found::new(self.folder.clone(), self.manifest.with(&real, settings)?, Came::Asked))
    }

    /// Writes both files. Where only the first gets there, `wave update` brings the other one up to date.
    pub fn write(&self, settings: &str, rows: Vec<Locked>) -> Result<(), Not> {
        let write = |name: &str, text: &str| {
            let (path, new) = (self.folder.join(name), self.folder.join(format!(".{name}.new")));
            std::fs::write(&new, text).and_then(|()| std::fs::rename(&new, &path)).map_err(|e| Not::Said(format!("{}: {e}", path.display())))
        };
        if settings != self.text() {
            write(FILE, settings)?;
        }
        let lock = self.folder.join(LOCK);
        if rows.is_empty() {
            return if lock.is_file() { std::fs::remove_file(&lock).map_err(|e| Not::Said(format!("{}: {e}", lock.display()))) } else { Ok(()) };
        }
        write(LOCK, &Store::new(rows).text())
    }
}

pub fn quoted(all: &[String]) -> String {
    format!("[{}]", all.iter().map(|n| format!("\"{n}\"")).collect::<Vec<_>>().join(", "))
}

pub fn listed(all: &[String]) -> String {
    if all.is_empty() { "nothing".into() } else { all.join(", ") }
}

/// `wave add ADDRESS [VERSION]`.
pub fn add(address: &str, version: Option<&str>, consent: &Consent) -> Done {
    let own = Own::here()?;
    let git = Address::read(address)?;
    let version = match version {
        Some(text) => Version::read(text).ok_or(format!("`{text}` is no version, such as 1.4.2"))?,
        None => newest(&git, |_| true)?,
    };
    let (_, folder) = store::fetch(&git, version)?;
    let about = Manifest::beside(&folder)?.and_then(|m| m.about).ok_or(format!("{} has no `{FILE}` with a `[package]`", git.text()))?;
    if own.manifest.deps.iter().any(|d| d.name == about.name) {
        return Err(Not::Said(format!("`{0}` is a dependency already; `wave update {0}` looks for a newer version", about.name)));
    }
    // What it asks for is known once all that it brings along is.
    let row = |needs: &[String]| format!("{} = {{ git = \"{}\", version = \"{version}\", needs = {} }}", about.name, git.text(), quoted(needs));
    let draft = || own.draft(with_row(own.text(), &row(&[])));
    let store = Store::new(solve(draft()?, &own.store)?);
    let whole = Project::with(draft()?, &store)?;
    let at = whole.packages[0].uses.iter().find(|u| u.0 == about.name).expect("it was added").1;
    let asks = whole.asks(at);
    let trust = new_trust(&whole);
    let mut out = String::new();
    for l in store.locked.iter().filter(|l| !own.store.locked.contains(l)) {
        let folder = store.shared(l)?;
        let files = content::read(&folder)?;
        let along = if l.git == git && l.version == version { "" } else { ", brought along" };
        let ceiling = Manifest::beside(&folder)?.and_then(|m| m.about).map_or(vec![], |a| a.needs);
        let vouches = if l.vouches { "\n  its C      is what it answers for, so no signature shows it" } else { "" };
        out += &format!("{} {}{along}\n  from       {}\n  size       {} files, {} bytes\n  content    {}\n  may need   {}\n  its public functions need {}{vouches}\n",
            l.label, l.version, l.git.text(), files.len(), files.iter().map(|f| f.1.len()).sum::<usize>(), l.content, listed(&ceiling), listed(&l.effects));
    }
    out += &format!("`{FILE}` gets under `[deps]`\n  {}\n", row(&asks));
    let settings = with_trust(&own, with_row(own.text(), &row(&asks)), &trust);
    if !trust.is_empty() {
        out += &format!("and `trust` under `[package]` gets {}\n", trust.join(", "));
    }
    if !consent.covers(&asks, &trust) {
        let (missing, allow) = consent.asks(&asks, &trust);
        out += &format!("{missing}Nothing was changed. Only the owner of the program accepts this, with\n  wave add {address} {version} --accept{allow}");
        return if consent.given { Err(Not::Said(out)) } else { Ok(out) };
    }
    own.write(&settings, store.locked)?;
    Ok(out + &format!("`{}` was added", about.name))
}

fn newest(git: &Address, fits: impl Fn(Version) -> bool) -> Result<Version, String> {
    git::versions(git)?.into_iter().rfind(|v| fits(*v)).ok_or(format!("{} has no tag of a version, such as v1.0.0", git.text()))
}

/// `wave remove NAME`. That takes something away and allows nothing, so nobody is asked.
pub fn remove(name: &str) -> Done {
    let own = Own::here()?;
    let mut text = without_row(&own, name).ok_or(format!("there is no `{name}` under `[deps]`"))?;
    let rows = solve(own.draft(text.clone())?, &own.store)?;
    // Whom nobody uses any more needs no trust.
    let left = Project::with(own.draft(text.clone())?, &Store::new(rows.clone()))?;
    let given: Vec<String> = own.manifest.about.iter().flat_map(|a| &a.trust).map(|t| t.0.clone()).collect();
    let kept: Vec<String> = given.iter().filter(|t| left.packages.iter().skip(1).any(|p| p.name == **t)).cloned().collect();
    if kept != given {
        text = trusting(text, &kept);
    }
    own.write(&text, rows)?;
    Ok(format!("`{name}` was removed"))
}

/// `wave update` without a name: brings `wave.lock` up to date with `wave.toml`, whoever changed that.
pub fn relock(consent: &Consent) -> Done {
    let own = Own::here()?;
    let (rows, out) = stale(&own)?;
    if out.is_empty() {
        return Ok(format!("`{LOCK}` fits `{FILE}`"));
    }
    if !consent.given {
        return Ok(out + "Nothing was changed. Only the owner of the program accepts this, with\n  wave update --accept");
    }
    own.write(own.text(), rows)?;
    Ok(out + &format!("`{LOCK}` was written"))
}

/// What `wave.lock` has to hold for `wave.toml`, and a line for each row that would go or come.
pub fn stale(own: &Own) -> Result<(Vec<Locked>, String), Not> {
    let rows = solve(own.draft(own.text().into())?, &own.store)?;
    let new = rows.iter().filter(|r| !own.store.locked.contains(r)).map(|r| format!("+ {} {} {}\n", r.label, r.version, r.git.text()));
    let old = own.store.locked.iter().filter(|r| !rows.contains(r)).map(|r| format!("- {} {} {}\n", r.label, r.version, r.git.text()));
    let lines = old.chain(new).collect();
    Ok((rows, lines))
}

/// `wave vendor`: copies what is locked into the project.
pub fn vendor() -> Done {
    let own = Own::here()?;
    let vendor = own.folder.join(VENDOR);
    let failed = |e: std::io::Error| Not::Said(format!("{}: {e}", vendor.display()));
    // Only what an earlier `wave vendor` made goes.
    if vendor.is_dir() {
        for entry in std::fs::read_dir(&vendor).map_err(failed)? {
            let entry = entry.map_err(failed)?;
            if !entry.file_name().to_string_lossy().contains('@') || !entry.file_type().map_err(failed)?.is_dir() {
                return Err(Not::Said(format!("`{}` is no copy of a dependency, so nothing was changed; move it out of `{VENDOR}/`", entry.path().display())));
            }
        }
    }
    let shared: Vec<(&Locked, content::Files)> = own.store.locked.iter().map(|l| Ok((l, content::read(&own.store.shared(l)?)?))).collect::<Result<_, String>>()?;
    if vendor.is_dir() {
        std::fs::remove_dir_all(&vendor).map_err(failed)?;
    }
    if shared.is_empty() {
        return Ok("there is nothing to copy: no dependency was fetched".into());
    }
    for (l, files) in &shared {
        content::write(files, &vendor.join(&l.label)).map_err(failed)?;
    }
    Ok(format!("{} packages are in `{VENDOR}/`, and are taken from there as long as it is there", shared.len()))
}

// ---- the text of `wave.toml`, of which all else stays as somebody wrote it

/// The packages that answer for their C, and that the program does not trust yet.
pub fn new_trust(project: &Project) -> Vec<String> {
    let mut all: Vec<String> = project.untrusted().into_iter().map(|p| p.name.clone()).collect();
    all.sort();
    all.dedup();
    all
}

/// `text` with more names in `trust`.
pub fn with_trust(own: &Own, text: String, names: &[String]) -> String {
    let given = own.manifest.about.iter().flat_map(|a| &a.trust).map(|t| &t.0);
    if names.is_empty() { text } else { trusting(text, &given.chain(names).cloned().collect::<Vec<_>>()) }
}

/// `text` where `trust` has these names.
fn trusting(text: String, names: &[String]) -> String {
    let read = Read::text(String::new(), Path::new(""), text.clone()).ok();
    let about = read.as_ref().and_then(|r| r.section("package")).expect("it was read before");
    let row = format!("trust = {}", quoted(names));
    match about.whole("trust") {
        Some((start, end)) => format!("{}{row}{}", &text[..start], &text[end..]),
        None => {
            let end = about.whole("needs").expect("a package has them").1;
            format!("{}\n{row}{}", &text[..end], &text[end..])
        }
    }
}

/// `text` with one more row under `[deps]`.
pub fn with_row(text: &str, row: &str) -> String {
    let read = Read::text(String::new(), Path::new(""), text.into());
    let Some(at) = read.ok().and_then(|r| r.section("deps").map(|s| s.at.end)) else {
        return format!("{}\n\n[deps]\n{row}\n", text.trim_end());
    };
    let end = at + text[at..].find('\n').map_or(text.len() - at, |i| i + 1);
    let gap = if text[..end].ends_with('\n') { "" } else { "\n" };
    format!("{}{gap}{row}\n{}", &text[..end], &text[end..])
}

/// The start of the first line and the end of the last one of the row called `name`.
fn row_at(text: &str, name: &str) -> Option<(usize, usize)> {
    let read = Read::text(String::new(), Path::new(""), text.into()).ok()?;
    let deps: &Section = read.section("deps")?;
    let (start, end) = deps.whole(name)?;
    Some((text[..start].rfind('\n').map_or(0, |i| i + 1), end + text[end..].find('\n').map_or(text.len() - end, |i| i + 1)))
}

/// `text` with `row` in the place of the one called `name`.
pub fn replaced(text: &str, name: &str, row: &str) -> String {
    let read = Read::text(String::new(), Path::new(""), text.into()).ok();
    let (start, end) = read.and_then(|r| r.section("deps")?.whole(name)).expect("it was read before");
    format!("{}{row}{}", &text[..start], &text[end..])
}

fn without_row(own: &Own, name: &str) -> Option<String> {
    let (start, end) = row_at(own.text(), name)?;
    Some(own.text()[..start].to_string() + &own.text()[end..])
}
