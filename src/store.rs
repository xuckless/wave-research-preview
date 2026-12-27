//! `wave.lock`, which names the exact content of every package that was fetched, and where that content lies: in `vendor/` of
//! the project, or in the folder that all projects of a user share.

use crate::content::{self, Files, hash};
use crate::diag::Diag;
use crate::git::{self, Address};
use crate::package::Version;
use crate::place;
use crate::sha256::sha256;
use crate::settings::{Read, Refused, Section};
use crate::types::has;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub const LOCK: &str = "wave.lock";
/// Copies of the dependencies.
pub const VENDOR: &str = "vendor";
/// Those that all projects share, below the folder of the user.
pub const PACKAGES: &str = "packages";
const HEAD: &str = "# Written by `wave`. It holds the exact content of each dependency, and is changed with `wave add`, `remove` and `update`.\n";

/// Below the folder of the user: why nobody should use a version, as its author said when somebody last asked. No version is
/// ever checked for this by itself, since the same commit has to pass today and tomorrow.
const UNSAFE: &str = "unsafe";

fn warning(git: &Address, version: Version) -> Result<PathBuf, String> {
    Ok(place::cache()?.join(UNSAFE).join(sha256(format!("{} {version}", git.text()).as_bytes())))
}

/// Keeps for later whether a version is unsafe, and why.
pub fn learn(git: &Address, version: Version, why: Option<&str>) -> Result<(), String> {
    let path = warning(git, version)?;
    let done = match why {
        Some(why) => std::fs::create_dir_all(path.parent().unwrap()).and_then(|()| std::fs::write(&path, why)),
        None if path.is_file() => std::fs::remove_file(&path),
        None => Ok(()),
    };
    done.map_err(|e| format!("{}: {e}", path.display()))
}

/// Why this version is unsafe, if `wave outdated` learned that on this machine.
#[cfg_attr(windows, allow(dead_code))]
pub fn learned(git: &Address, version: Version) -> Option<String> {
    std::fs::read_to_string(warning(git, version).ok()?).ok()
}

/// A row of `wave.lock`.
#[derive(Clone, PartialEq)]
pub struct Locked {
    /// `png@1`, and for a second package with that name and major version `png@1-2`.
    pub label: String,
    pub git: Address,
    pub version: Version,
    pub content: String,
    /// What its public functions need.
    pub effects: Vec<String>,
    /// It answers for its C, so its signatures do not say `ffi`.
    pub vouches: bool,
}

#[derive(Default)]
pub struct Store {
    pub locked: Vec<Locked>,
    /// Where the project would have its own copies.
    vendor: Option<PathBuf>,
}

impl Store {
    /// What the project in `folder` has locked.
    pub fn beside(folder: &Path) -> Result<Store, Refused> {
        let mut locked = Vec::new();
        if let Some(read) = Read::file(&folder.join(LOCK))? {
            for s in &read.sections {
                locked.push(row(s).ok_or_else(|| {
                    let mut d = Diag::new("E0810", s.at, format!("`{LOCK}` was changed by hand, and this is no row of it"));
                    d.hint("take the file from the last commit, or delete it and write it anew with `wave update`");
                    read.refused(vec![d])
                })?);
            }
        }
        Ok(Store { locked, vendor: Some(folder.join(VENDOR)) })
    }

    /// One that takes all from the shared folder.
    pub fn new(locked: Vec<Locked>) -> Store {
        Store { locked, vendor: None }
    }

    /// The row for a package that is wanted at least in this version.
    pub fn find(&self, git: &Address, version: Version) -> Option<&Locked> {
        self.locked.iter().find(|l| l.git == *git && l.version.line() == version.line() && l.version >= version)
    }

    /// Where the files of a row are. They are fetched if this machine does not have them yet.
    pub fn folder(&self, row: &Locked) -> Result<PathBuf, String> {
        if let Some(vendor) = self.vendor.as_ref().filter(|v| v.is_dir()) {
            let own = vendor.join(&row.label);
            let found = content::read(&own).map_err(|why| format!("`{}` is there, so all dependencies are taken from it, and this one cannot: {why}. Write it anew with `wave vendor`", vendor.display()))?;
            return if hash(&found) == row.content { Ok(own) } else { Err(format!("`{}` is not what `{LOCK}` names: somebody changed it. Write it anew with `wave vendor`", own.display())) };
        }
        self.shared(row)
    }

    /// The same without `vendor/`.
    pub fn shared(&self, row: &Locked) -> Result<PathBuf, String> {
        match kept(&row.content)? {
            Some(folder) => Ok(folder),
            None => {
                let (content, folder) = fetch(&row.git, row.version)?;
                if content == row.content { Ok(folder) } else {
                    Err(format!("version {} at {} is not what `{LOCK}` names: its author or somebody else moved the tag. Do not use it before you know why; `wave update` would show the difference", row.version, row.git.text()))
                }
            }
        }
    }

    pub fn text(&self) -> String {
        let row = |l: &Locked| {
            let effects: Vec<String> = l.effects.iter().map(|e| format!("\"{e}\"")).collect();
            format!("\n[\"{}\"]\ngit = \"{}\"\nversion = \"{}\"\ncontent = \"{}\"\neffects = [{}]\n{}", l.label, l.git.text(), l.version, l.content, effects.join(", "), if l.vouches { "vouches = true\n" } else { "" })
        };
        HEAD.to_string() + &self.locked.iter().map(row).collect::<String>()
    }
}

fn row(s: &Section) -> Option<Locked> {
    let text = |key: &str| s.text(key).map(|t| t.0);
    let content = text("content").filter(|c| c.len() == 64 && c.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))?;
    // It becomes the name of a folder.
    let plain = s.name.split_once('@').is_some_and(|(name, line)| crate::package::named(name).is_ok() && line.bytes().all(|b| b.is_ascii_digit() || b".-".contains(&b)));
    let effects: Vec<String> = s.list("effects")?.iter().map(|e| e.0.clone()).collect();
    let vouches = s.is_set("vouches");
    let right = plain && s.len() == 4 + usize::from(vouches) && effects.iter().all(|e| has(e).is_some());
    Some(Locked { label: s.name.clone(), git: Address::read(text("git")?).ok()?, version: Version::read(text("version")?)?, content: content.into(), effects, vouches }).filter(|_| right)
}

/// The shared folder with this content, if it is there and whole. A damaged one is thrown away.
fn kept(content: &str) -> Result<Option<PathBuf>, String> {
    // Several programs of one package ask for the same.
    static WHOLE: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let folder = place::cache()?.join(PACKAGES).join(content);
    if WHOLE.lock().unwrap().iter().any(|c| c == content) {
        return Ok(Some(folder));
    }
    if !folder.is_dir() {
        return Ok(None);
    }
    if content::read(&folder).is_ok_and(|files| hash(&files) == content) {
        WHOLE.lock().unwrap().push(content.into());
        return Ok(Some(folder));
    }
    let away = aside()?;
    // Another `wave` may have done the same.
    let _ = std::fs::rename(&folder, &away);
    let _ = std::fs::remove_dir_all(&away);
    Ok(None)
}

/// A path in the shared folder that nobody else uses.
fn aside() -> Result<PathBuf, String> {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let packages = place::cache()?.join(PACKAGES);
    std::fs::create_dir_all(&packages).map_err(|e| format!("{}: {e}", packages.display()))?;
    Ok(packages.join(format!(".new-{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed))))
}

/// Fetches a version into the shared folder, and gives the hash of its content and where it is.
pub fn fetch(git: &Address, version: Version) -> Result<(String, PathBuf), String> {
    let scratch = aside()?;
    let failed = |e: std::io::Error| format!("{}: {e}", scratch.display());
    std::fs::create_dir(&scratch).map_err(failed)?;
    let files = git::fetch(git, version, &scratch);
    std::fs::remove_dir_all(&scratch).map_err(failed)?;
    keep(&files?)
}

/// Puts the files in their place at once, so that nobody sees a part of them.
pub fn keep(files: &Files) -> Result<(String, PathBuf), String> {
    let content = hash(files);
    if let Some(folder) = kept(&content)? {
        return Ok((content, folder));
    }
    let through = &aside()?;
    content::write(files, through).map_err(|e| format!("{}: {e}", through.display()))?;
    let folder = place::cache()?.join(PACKAGES).join(&content);
    match std::fs::rename(through, &folder) {
        // Two builds at once bring the same, and the later one throws its own away.
        Err(_) if kept(&content)?.is_some() => std::fs::remove_dir_all(through).map_err(|e| format!("{}: {e}", through.display()))?,
        done => done.map_err(|e| format!("{}: {e}", folder.display()))?,
    }
    Ok((content, folder))
}
