//! For whoever makes a package: what it promises, and its next version.

use crate::paths;
use crate::deps::{Not, Own, solve};
use crate::git::{self, Address};
use crate::json::{Json, map, text};
use crate::package::{Manifest, Version};
use crate::project::{Came, Found, Project};
use crate::promise::{self, Change, Class, Promises, compare};
use crate::settings::FILE;
use crate::store::{self, Store};
use crate::update::tried;
use std::path::Path;

/// What the package promises, which `wave accept` writes.
pub const PROMISES: &str = "spec.lock";

fn listed(changes: &[Change]) -> String {
    changes.iter().map(|c| format!("  {:<13} {} {}\n", c.class.word(), c.def, c.what)).collect()
}

/// The difference between `spec.lock` and what the package promises now, if it has that file.
pub fn against(project: &Project) -> Result<Option<Vec<Change>>, String> {
    let Some(old) = kept(&project.packages[0].folder.join(PROMISES))? else { return Ok(None) };
    Ok(Some(compare(&old, &promise::of(project, 0)?)))
}

/// The same for `check`, which has more to say of a package that does not pass.
pub fn differs(project: &Project) -> Result<Vec<Change>, String> {
    kept(&project.packages[0].folder.join(PROMISES))?;
    Ok(against(project).ok().flatten().unwrap_or_default())
}

/// A difference as `check --json` has it.
pub fn record(c: &Change) -> Json {
    map([
        ("schema", Json::Int(1)),
        ("code", text(c.class.word())),
        ("phase", text("contract")),
        ("def", text(c.def.as_str())),
        ("display", map([("file", text(PROMISES))])),
        ("message", text(c.what.as_str())),
    ])
}

fn kept(path: &Path) -> Result<Option<Promises>, String> {
    if !path.is_file() {
        return Ok(None);
    }
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    promise::read(&text).map(Some).ok_or(format!("`{}` was changed by hand; take it from the last commit, or delete it and write it anew with `wave accept`", path.display()))
}

/// `wave accept`: what the package promises now is what it is held to.
pub fn accept() -> Result<String, Not> {
    let own = Own::here()?;
    let project = Project::with(own.draft(own.text().into())?, &own.store)?;
    let new = promise::of(&project, 0)?;
    let path = own.folder.join(PROMISES);
    let old = kept(&path)?;
    std::fs::write(&path, promise::text(&new)).map_err(|e| format!("{}: {e}", path.display()))?;
    let changes = old.map_or(vec![], |old| compare(&old, &new));
    Ok(format!("{}`{PROMISES}` has what {} public definitions promise", listed(&changes), new.len()))
}

/// `wave publish`: checks what others would get, and gives it the tag of its version. `accepted` stands for the author who
/// has looked at the changes that nobody but a person can judge.
pub fn publish(accepted: bool) -> Result<String, Not> {
    let own = Own::here()?;
    let (repository, commit, files) = git::committed(&own.folder)?;
    let here = Address::read(&paths::canonical(&repository).map_err(|e| e.to_string())?.to_string_lossy())?;
    // What others get is not what lies here: a `path` beside an address does not count for them.
    let project = |files: (String, std::path::PathBuf)| -> Result<Project, Not> {
        let root = || -> Result<Found, Not> { Ok(Found::new(files.1.clone(), Manifest::beside(&files.1)?.ok_or(format!("the commit has no `{FILE}`"))?, Came::Fetched(here.clone()))) };
        let store = Store::new(solve(root()?, &own.store)?);
        Ok(Project::with(root()?, &store)?)
    };
    let new = project(store::keep(&files)?)?;
    let (name, version) = (new.packages[0].name.clone(), new.packages[0].version.ok_or(format!("the commit has no `[package]` in `{FILE}`"))?);
    if !new.packages[0].folder.join(crate::package::file_of(&name)).is_file() {
        return Err(Not::Said(format!("there is no `{name}.wave`, so nobody could import it; a program needs no `wave publish`")));
    }
    let found = tried(&new)?;
    if !found.wrong.is_empty() {
        let within = format!("{}/", new.packages[0].folder.display());
        return Err(Not::Said(format!("it does not check for others:\n{}", found.wrong.iter().map(|w| format!("  {}\n", w.replace(&within, ""))).collect::<String>()) + "Nothing was changed"));
    }
    let promises = promise::of(&new, 0)?;
    let all = git::versions(&here)?;
    let mut out = String::new();
    if let Some(last) = all.iter().rfind(|v| **v <= version) {
        let changes = compare(&promise::of(&project(store::fetch(&here, *last)?)?, 0)?, &promises);
        let class = changes.iter().map(|c| c.class).max();
        let lowest = next(*last, class);
        out += &format!("compared with {last}:\n{}", if changes.is_empty() { "  no promise changed\n".into() } else { listed(&changes) });
        if version < lowest {
            let how = format!("Nothing was changed. The next version is {lowest} or a higher one; write it into `{FILE}` and commit");
            return Err(Not::Said(out + &how));
        }
        // It may break others or not, and the number says which the author thinks.
        if class == Some(Class::Unknown) && version < next(*last, Some(Class::Weakened)) && !accepted {
            return Err(Not::Said(out + &format!("Nothing was changed. Nobody but the author can say whether what is `{}` breaks others. If it does, the next version is {}; if not, `wave publish --accept`", Class::Unknown.word(), next(*last, Some(Class::Weakened)))));
        }
    }
    git::mark(&repository, version, &commit)?;
    let tag = git::tag(version);
    Ok(out + &format!("{name} {version} has the tag `{tag}`. Others get it once you run\n  git push origin {tag}"))
}

/// The lowest version that may follow, as SPEC.md has it under "Making a package for others".
fn next(last: Version, class: Option<Class>) -> Version {
    let Version(major, minor, patch) = last;
    match (class, major) {
        (Some(Class::Weakened), 0) => Version(0, minor + 1, 0),
        (Some(Class::Weakened), _) => Version(major + 1, 0, 0),
        (Some(Class::Strengthened | Class::Unknown), 1..) => Version(major, minor + 1, 0),
        (Some(Class::Strengthened | Class::Unknown), 0) | (None, _) => Version(major, minor, patch + 1),
    }
}

#[cfg(test)]
mod tests {
    use super::{Class, Version, next};

    #[test]
    fn a_change_says_the_next_version() {
        for (last, class, wants) in [
            (Version(1, 4, 2), None, Version(1, 4, 3)), (Version(1, 4, 2), Some(Class::Strengthened), Version(1, 5, 0)), (Version(1, 4, 2), Some(Class::Unknown), Version(1, 5, 0)),
            (Version(1, 4, 2), Some(Class::Weakened), Version(2, 0, 0)), (Version(0, 4, 2), None, Version(0, 4, 3)), (Version(0, 4, 2), Some(Class::Strengthened), Version(0, 4, 3)),
            (Version(0, 4, 2), Some(Class::Weakened), Version(0, 5, 0)),
        ] {
            assert!(next(last, class) == wants, "{last} {class:?}");
        }
    }
}
