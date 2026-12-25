//! What a newer version of a dependency would change for this program, before anything is changed.

use crate::context;
use crate::deps::{Consent, Not, Own, listed, quoted, replaced, solve};
use crate::diag::Diag;
use crate::git::{self, Address};
use crate::package::{Dep, Manifest, Version};
use crate::project::Project;
use crate::promise::{self, Names, Promises, compare};
use crate::source::Source;
use crate::store::{self, LOCK, Store};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::sync::Arc;

/// How far an update goes.
#[derive(Clone, Copy, PartialEq)]
pub enum Reach {
    Line,
    Major,
}

/// `wave update NAME`, and with `--major`.
pub fn update(name: &str, reach: Reach, consent: &Consent) -> Result<String, Not> {
    let own = Own::here()?;
    let (dep, git, now) = locked(&own, name)?;
    let all = git::versions(&git)?;
    let Some(next) = all.iter().copied().rfind(|v| reach == Reach::Major || v.line() == now.line()).filter(|v| *v > now) else {
        return Ok(format!("`{name}` {now} is the newest version{}", further(&all, now)));
    };
    let before = Project::with(own.draft(own.text().into())?, &own.store)?;
    // What it asks for is known once all that it brings along is.
    let settings = |needs: &[String]| replaced(own.text(), name, &row(dep, &git, next, needs));
    let store = Store::new(solve(own.draft(settings(&dep.needs))?, &own.store)?);
    let after = Project::with(own.draft(settings(&dep.needs))?, &store)?;

    let at = |p: &Project| p.packages[0].uses.iter().find(|u| u.0 == name).expect("it is a dependency").1;
    let mut out = format!("{name} {now} -> {next}\n");
    let have = Consent { given: true, allowed: dep.needs.clone() };
    let new = have.lacks(&after.asks(at(&after)));
    let needs: Vec<String> = dep.needs.iter().chain(&new).cloned().collect();
    // From here on as if they were allowed, to see what else there is.
    let after = Project::with(own.draft(settings(&needs))?, &store)?;
    out += &new.iter().map(|e| format!("  effects   {e} is new, and above the ceiling\n")).collect::<String>();
    let old = tried(&before)?;
    out += &report(&before, at(&before), &after, at(&after), &old);
    // What it brings along changes with it.
    for (i, p) in before.packages.iter().enumerate().skip(1).filter(|(i, _)| *i != at(&before)) {
        match after.packages.iter().enumerate().find(|(j, q)| *j != at(&after) && q.label == p.label) {
            Some((_, q)) if q.version == p.version => {}
            Some((j, q)) => out += &format!("{} {} -> {}\n{}", p.name, p.version.unwrap(), q.version.unwrap(), report(&before, i, &after, j, &old)),
            None => out += &format!("{} is no longer brought along\n", p.title()),
        }
    }
    for q in after.packages.iter().skip(1).filter(|q| q.label != after.packages[at(&after)].label && !before.packages.iter().any(|p| p.label == q.label)) {
        out += &format!("{} is brought along, and may need {}\n", q.title(), listed(&q.own_ceiling()));
    }
    let found = tried(&after)?;
    let broken: Vec<&String> = found.wrong.iter().filter(|w| !old.wrong.contains(w)).collect();
    if broken.is_empty() {
        out += &format!("the program checks with it, and its {} examples and tests pass\n", found.trials);
    } else {
        out += &format!("the program does not check with it:\n{}", broken.iter().map(|w| format!("  {w}\n")).collect::<String>());
    }

    let lacks = consent.lacks(&new);
    if consent.given && lacks.is_empty() && broken.is_empty() {
        own.write(&settings(&needs), store.locked)?;
        return Ok(out + &format!("`{name}` is {next} now"));
    }
    out += "Nothing was changed. ";
    if !broken.is_empty() {
        out += &format!("To repair the program for {next}, write that version into `wave.toml`, and what it needs, and let the owner run `wave update --accept`");
        return if consent.given { Err(Not::Said(out)) } else { Ok(out) };
    }
    let allow = if new.is_empty() { String::new() } else { format!(" --allow {}", new.join(",")) };
    let major = if reach == Reach::Major { " --major" } else { "" };
    out += &format!("{}Only the owner of the program accepts this, with\n  wave update {name}{major} --accept{allow}", if consent.given { format!("Nobody has allowed {}. ", lacks.join(", ")) } else { String::new() });
    if consent.given { Err(Not::Said(out)) } else { Ok(out) }
}

/// The dependency with that name, where it is from and which version is in use.
fn locked<'a>(own: &'a Own, name: &str) -> Result<(&'a Dep, Address, Version), String> {
    let Some(dep) = own.manifest.deps.iter().find(|d| d.name == name) else {
        let along = own.store.locked.iter().any(|l| l.label.starts_with(&format!("{name}@")));
        return Err(if along { format!("`{name}` is brought along by another dependency, which says the version. A row of its own under `[deps]` can ask for a higher one") } else { format!("there is no `{name}` under `[deps]`") });
    };
    let (Some(git), Some(version), None) = (&dep.git, dep.version, &dep.path) else {
        return Err(format!("`{name}` is taken from its `path`, so whatever is there is used"));
    };
    let row = own.store.find(git, version).ok_or(format!("`{LOCK}` has no `{name}` yet; `wave update` brings it up to date"))?;
    Ok((dep, git.clone(), row.version))
}

fn row(dep: &Dep, git: &Address, version: Version, needs: &[String]) -> String {
    format!("{} = {{ git = \"{}\", version = \"{version}\", needs = {} }}", dep.name, git.text(), quoted(needs))
}

fn further(all: &[Version], now: Version) -> String {
    let next = all.last().filter(|v| v.line() != now.line() && **v > now);
    next.map_or(String::new(), |v| format!(" of its line; there is {v}, which `--major` would take"))
}

/// The programs of a package, checked.
pub struct Tried {
    /// What is wrong with them.
    pub wrong: Vec<String>,
    /// How many examples and tests there are.
    trials: usize,
    /// What each package is used for from outside of it, by its number, with the names that others write.
    used: HashMap<usize, BTreeSet<String>>,
}

pub fn tried(project: &Project) -> Result<Tried, Not> {
    let mut out = Tried { wrong: vec![], trials: 0, used: HashMap::new() };
    let mut told = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for path in project.programs().map_err(|(path, e)| Not::Said(format!("{path}: {e}")))? {
        let real = path.canonicalize().map_err(|e| Not::Said(format!("{}: {e}", path.display())))?;
        if seen.contains(&real) {
            continue;
        }
        let path_shown = path.display().to_string();
        let text = std::fs::read_to_string(&path).map_err(|e| Not::Said(format!("{path_shown}: {e}")))?;
        let own = Arc::new(project.clone().of_program(&path));
        // In front of a program outside the package stands one more.
        let later = own.packages.len() - project.packages.len();
        let source = Arc::new(Source::load(&path_shown, &HashMap::from([(String::new(), text)]), own));
        seen.extend(source.parts.iter().filter_map(|p| Path::new(&p.path).canonicalize().ok()));
        let (checked, diags) = crate::examined(source.clone(), &crate::Todo::Check(vec![]));
        for d in diags.iter().filter(|d| d.refuses()) {
            if told.insert(shown(&source, d)) {
                out.wrong.push(shown(&source, d));
            }
        }
        let Some((w, p)) = checked else { continue };
        out.trials += p.fns.iter().map(|f| f.examples.len()).sum::<usize>() + p.tests.len();
        let defs = source.defs();
        for n in context::nodes(&w, &p, &defs) {
            let from = source.part(n.def.at).map_or(0, |p| p.package);
            for (name, _) in n.uses.iter().chain(&n.types) {
                for package in (later + 1..source.project.packages.len()).filter(|i| *i != from) {
                    if let Some(name) = Names::new(&source.project, package).own(name) {
                        out.used.entry(package - later).or_default().insert(name);
                    }
                }
            }
        }
    }
    Ok(out)
}

/// One line for what is wrong.
fn shown(source: &Source, d: &Diag) -> String {
    let def = if d.def.is_empty() { String::new() } else { format!(" (in `{}`)", d.def) };
    let text = format!("{}:{}:{}: {} {}{def}", source.path(d.at), d.at.line, d.at.col, d.code, d.message);
    // Nobody knows a package by the folder that its content has.
    source.project.packages.iter().filter(|p| !p.label.is_empty()).fold(text, |text, p| text.replace(&format!("{}/", p.folder.display()), &format!("{}/", p.title())))
}

/// What is different between two versions of a package, as far as this program uses it.
fn report(before: &Project, i: usize, after: &Project, j: usize, tried: &Tried) -> String {
    let (old, new) = match (promise::of(before, i), promise::of(after, j)) {
        (Ok(old), Ok(new)) => (old, new),
        (Err(why), _) | (_, Err(why)) => return format!("  what it promises cannot be compared: {why}\n"),
    };
    let used = reached(tried.used.get(&i).cloned().unwrap_or_default(), &old);
    let (here, elsewhere): (Vec<_>, Vec<_>) = compare(&old, &new).into_iter().partition(|c| used.contains(&c.def));
    let mut out = String::new();
    let mut last = "";
    for c in &here {
        if last != c.def {
            out += &format!("  {}\n", c.def);
        }
        last = &c.def;
        out += &format!("    {:<13} {}\n", c.class.word(), c.what);
    }
    // No promise says it, and it is all there is to see of a change in what it does.
    let silent: Vec<String> = used.iter().filter(|u| !here.iter().any(|c| c.def == **u) && new.get(*u).is_some_and(|n| n.code != old[*u].code)).cloned().collect();
    if !silent.is_empty() {
        out += &format!("  the code of {} changed, and nothing that it promises\n", silent.join(", "));
    }
    let touched = used.iter().filter(|u| silent.contains(u) || here.iter().any(|c| c.def == **u)).count();
    let others: BTreeSet<&String> = elsewhere.iter().map(|c| &c.def).collect();
    out + &format!("  used here: {} of its {} public definitions, {} of them unchanged; {} others changed\n", used.len(), old.len(), used.len() - touched, others.len())
}

/// The definitions that these names mean, and the types that those speak of.
fn reached(names: BTreeSet<String>, all: &Promises) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut todo: Vec<String> = names.into_iter().collect();
    while let Some(name) = todo.pop() {
        for (def, promise) in all.iter().filter(|(def, _)| name == **def || name.strip_prefix(def.as_str()).is_some_and(|rest| rest.starts_with('.')) || implements(def, &name)) {
            if found.insert(def.clone()) {
                todo.extend(promise.types.iter().cloned());
            }
        }
    }
    found
}

/// Whether `def` is `png.show for image`, and `name` is `png.image`.
fn implements(def: &str, name: &str) -> bool {
    def.split_once(" for ").is_some_and(|(front, target)| front.rsplit_once('.').is_some_and(|(module, _)| name == format!("{module}.{target}")))
}

/// `wave outdated`.
pub fn outdated() -> Result<String, Not> {
    let own = Own::here()?;
    let mut out = String::new();
    for l in &own.store.locked {
        let all = git::versions(&l.git)?;
        let newest = all.iter().rfind(|v| v.line() == l.version.line()).filter(|v| **v > l.version);
        let mut says = newest.map_or(String::new(), |v| format!(" -> {v}"));
        if let Some(v) = all.last().filter(|v| v.line() != l.version.line() && **v > l.version) {
            says += &format!("; {v} is of a later line");
        }
        // Whoever withdraws a version says so in a later one.
        for version in newest.into_iter().chain(all.last()).filter(|v| **v > l.version) {
            let (_, folder) = store::fetch(&l.git, *version)?;
            if Manifest::beside(&folder)?.and_then(|m| m.about).is_some_and(|a| a.withdrawn.contains(&l.version)) {
                says += "; WITHDRAWN by its author, so do not use it any longer";
                break;
            }
        }
        if !says.is_empty() {
            out += &format!("{} {}{says}\n", l.label, l.version);
        }
    }
    Ok(if out.is_empty() { "every dependency is the newest version there is".into() } else { out.trim_end().into() })
}
