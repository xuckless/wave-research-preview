//! What a newer version of a dependency would change for this program, before anything is changed.

use crate::paths;
use crate::context;
use crate::deps::{Consent, Not, Own, listed, new_trust, quoted, replaced, solve, with_row, with_trust};
use crate::diag::Diag;
use crate::git::{self, Address};
use crate::package::{Manifest, Version};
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
    let InUse { git, now, label, needs: listed_needs } = in_use(&own, name)?;
    let all = git::versions(&git)?;
    let Some(next) = all.iter().copied().rfind(|v| reach == Reach::Major || v.line() == now.line()).filter(|v| *v > now) else {
        return Ok(format!("`{name}` {now} is the newest version{}", further(&all, now)));
    };
    let before = Project::with(own.draft(own.text().into())?, &own.store)?;
    let at = |p: &Project| {
        let direct = p.packages[0].uses.iter().find(|u| u.0 == name).map(|u| u.1);
        direct.or_else(|| p.packages.iter().position(|p| p.label == label)).expect("it is in the program")
    };
    let needs = listed_needs.clone().unwrap_or_else(|| before.asks(at(&before)));
    // One that another package brings along gets a row of its own, which asks for more.
    let settings = |needs: &[String]| {
        let row = row(name, &git, next, needs);
        if listed_needs.is_some() { replaced(own.text(), name, &row) } else { with_row(own.text(), &row) }
    };
    // What it asks for is known once all that it brings along is.
    let store = Store::new(solve(own.draft(settings(&needs))?, &own.store)?);
    let after = Project::with(own.draft(settings(&needs))?, &store)?;

    let mut out = format!("{name} {now} -> {next}\n");
    let have = Consent { given: true, allowed: needs.clone(), trusted: vec![] };
    let new = have.lacks(&after.asks(at(&after)));
    let needs: Vec<String> = needs.iter().chain(&new).cloned().collect();
    // From here on as if they were allowed, to see what else there is.
    let after = Project::with(own.draft(settings(&needs))?, &store)?;
    out += &new.iter().map(|e| format!("  effects   {e} is new, and above the ceiling\n")).collect::<String>();
    let trust = new_trust(&after);
    out += &trust.iter().map(|p| format!("  C         `{p}` answers for C of its own, and wants to be trusted with that\n")).collect::<String>();
    if listed_needs.is_none() {
        out += "  it is brought along by another package, and gets a row of its own under `[deps]`\n";
    }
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

    if consent.covers(&new, &trust) && broken.is_empty() {
        own.write(&with_trust(&own, settings(&needs), &trust), store.locked)?;
        return Ok(out + &format!("`{name}` is {next} now"));
    }
    out += "Nothing was changed. ";
    if !broken.is_empty() {
        out += &format!("To repair the program for {next}, write that version into `wave.toml`, and what it needs, and let the owner run `wave update --accept`");
        return if consent.given { Err(Not::Said(out)) } else { Ok(out) };
    }
    let (missing, allow) = consent.asks(&new, &trust);
    let major = if reach == Reach::Major { " --major" } else { "" };
    out += &format!("{missing}Only the owner of the program accepts this, with\n  wave update {name}{major} --accept{allow}");
    if consent.given { Err(Not::Said(out)) } else { Ok(out) }
}

/// A package of the program that was fetched.
struct InUse {
    git: Address,
    now: Version,
    /// Its name in `wave.lock`.
    label: String,
    /// What its row under `[deps]` allows, if it has one.
    needs: Option<Vec<String>>,
}

/// The package with that name, by its row under `[deps]`, or else by what is locked.
fn in_use(own: &Own, name: &str) -> Result<InUse, String> {
    let Some(dep) = own.manifest.deps.iter().find(|d| d.name == name) else {
        let along: Vec<_> = own.store.locked.iter().filter(|l| l.label.starts_with(&format!("{name}@"))).collect();
        return match along[..] {
            [] => Err(format!("there is no `{name}` under `[deps]`")),
            [l] => Ok(InUse { git: l.git.clone(), now: l.version, label: l.label.clone(), needs: None }),
            _ => Err(format!("several packages called `{name}` are brought along by others, so a row of its own under `[deps]` has to say which one is meant")),
        };
    };
    let (Some(git), Some(version), None) = (&dep.git, dep.version, &dep.path) else {
        return Err(format!("`{name}` is taken from its `path`, so whatever is there is used"));
    };
    let row = own.store.find(git, version).ok_or(format!("`{LOCK}` has no `{name}` yet; `wave update` brings it up to date"))?;
    Ok(InUse { git: git.clone(), now: row.version, label: row.label.clone(), needs: Some(dep.needs.clone()) })
}

fn row(name: &str, git: &Address, version: Version, needs: &[String]) -> String {
    format!("{name} = {{ git = \"{}\", version = \"{version}\", needs = {} }}", git.text(), quoted(needs))
}

/// What a stranger wrote, as a part of one line.
pub fn one_line(text: &str) -> String {
    text.chars().map(|c| if c.is_control() { ' ' } else { c }).take(200).collect()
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
        let real = paths::canonical(&path).map_err(|e| Not::Said(format!("{}: {e}", path.display())))?;
        if seen.contains(&real) {
            continue;
        }
        let path_shown = path.display().to_string();
        let text = std::fs::read_to_string(&path).map_err(|e| Not::Said(format!("{path_shown}: {e}")))?;
        let own = Arc::new(project.clone().of_program(&path));
        // In front of a program outside the package stands one more.
        let later = own.packages.len() - project.packages.len();
        let source = Arc::new(Source::load(&path_shown, &HashMap::from([(String::new(), text)]), own));
        seen.extend(source.parts.iter().filter_map(|p| paths::canonical(Path::new(&p.path)).ok()));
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
    let (mut out, mut harm) = (String::new(), false);
    for l in &own.store.locked {
        let all = git::versions(&l.git)?;
        let newest = all.iter().rfind(|v| v.line() == l.version.line()).filter(|v| **v > l.version);
        let mut reason = None;
        let mut says = newest.map_or(String::new(), |v| format!(" -> {v}"));
        if let Some(v) = all.last().filter(|v| v.line() != l.version.line() && **v > l.version) {
            says += &format!("; {v} is of a later line");
        }
        // Whoever withdraws a version says so in a later one.
        for version in newest.into_iter().chain(all.last()).filter(|v| **v > l.version) {
            let (_, folder) = store::fetch(&l.git, *version)?;
            let told = Manifest::beside(&folder)?.and_then(|m| m.about).and_then(|a| a.withdrawn.into_iter().find(|w| w.0 == l.version));
            if let Some((_, why)) = told {
                says += "; WITHDRAWN by its author, so do not use it any longer";
                if let Some(why) = &why {
                    says += &format!(". It is UNSAFE: {}", one_line(why));
                }
                reason = why;
                break;
            }
        }
        store::learn(&l.git, l.version, reason.as_deref())?;
        harm |= reason.is_some();
        if !says.is_empty() {
            out += &format!("{} {}{says}\n", l.label, l.version);
        }
    }
    let out = if out.is_empty() { "every dependency is the newest version there is".into() } else { out.trim_end().to_string() };
    // A job that runs at night has to notice.
    if harm { Err(Not::Said(out)) } else { Ok(out) }
}
