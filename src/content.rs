//! What is in a package, and the one hash of it. SPEC.md defines both, so that every system comes to the same.

use crate::sha256::sha256;
use crate::unseen;
use std::collections::HashMap;
use std::path::Path;

/// How much a package may hold.
const FILES: usize = 10_000;
pub const FILE: u64 = 16 << 20;
const ALL: u64 = 64 << 20;
const PATH: usize = 200;

/// The first line of what is hashed. Another way to do it would have another one.
const HEAD: &str = "wave content 1\n";

/// Names that some system keeps for itself, whatever stands behind a dot.
const RESERVED: &[&str] = &["con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8", "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9"];

/// The path of each file from the folder of the package on, with its bytes.
pub type Files = Vec<(String, Vec<u8>)>;

/// Whether every system can have a file with this path, and none takes it for another place.
pub fn sound(path: &str) -> Result<(), String> {
    let part = |p: &str| {
        let plain = p.chars().all(|c| (' '..='~').contains(&c) && !"\\:*?\"<>|".contains(c));
        let stem = p.split('.').next().unwrap().trim_end().to_ascii_lowercase();
        plain && !p.is_empty() && !p.ends_with(['.', ' ']) && !p.starts_with(' ') && !p.eq_ignore_ascii_case(".git") && !RESERVED.contains(&stem.as_str())
    };
    if path.len() <= PATH && path.split('/').all(part) { Ok(()) } else { Err(format!("a package cannot have a file `{}`, since not every system could", harmless(path))) }
}

/// Text from somebody else as it can be printed: on one line, and not without end.
pub fn harmless(text: &str) -> String {
    unseen::harmless(&text.chars().take(4 * PATH).collect::<String>()).replace('\n', "\\u{A}")
}

/// Counts what a package holds while it is read, and says when it is too much or names meet.
#[derive(Default)]
pub struct Counted {
    files: usize,
    bytes: u64,
    /// Every file and folder, by its name in small letters.
    names: HashMap<String, String>,
}

impl Counted {
    pub fn add(&mut self, path: &str, size: u64) -> Result<(), String> {
        sound(path)?;
        let ends = path.match_indices('/').map(|(i, _)| &path[..i]).chain([path]);
        for name in ends {
            let first = self.names.entry(name.to_ascii_lowercase()).or_insert_with(|| name.into());
            if first != name {
                return Err(format!("a package cannot have both `{first}` and `{name}`, which are one name on some systems"));
            }
        }
        (self.files, self.bytes) = (self.files + 1, self.bytes.saturating_add(size));
        if size > FILE {
            return Err(format!("`{path}` has {size} bytes, and a file of a package may have {FILE}"));
        }
        if self.files > FILES || self.bytes > ALL {
            return Err(format!("this is too large for a package, which may have {FILES} files and {ALL} bytes"));
        }
        Ok(())
    }
}

/// The hash of a package with these files, in any order.
pub fn hash(files: &Files) -> String {
    let mut rows: Vec<(&str, String)> = files.iter().map(|(path, bytes)| (path.as_str(), format!("{} {} {path}\n", sha256(bytes), bytes.len()))).collect();
    rows.sort();
    sha256((HEAD.to_string() + &rows.into_iter().map(|r| r.1).collect::<String>()).as_bytes())
}

/// The files below `folder`, where nothing else may be.
pub fn read(folder: &Path) -> Result<Files, String> {
    fn walk(at: &Path, name: &str, counted: &mut Counted, out: &mut Files) -> Result<(), String> {
        let failed = |e: std::io::Error| format!("{}: {e}", at.display());
        for entry in std::fs::read_dir(at).map_err(failed)? {
            let entry = entry.map_err(failed)?;
            let own = entry.file_name().into_string().map_err(|n| format!("a package cannot have a file `{}`", harmless(&n.to_string_lossy())))?;
            let path = if name.is_empty() { own } else { format!("{name}/{own}") };
            let kind = entry.file_type().map_err(failed)?;
            if kind.is_dir() {
                sound(&path)?;
                walk(&entry.path(), &path, counted, out)?;
            } else if kind.is_file() {
                counted.add(&path, entry.metadata().map_err(failed)?.len())?;
                out.push((path, std::fs::read(entry.path()).map_err(failed)?));
            } else {
                return Err(format!("a package has only files and folders, and `{path}` is a link or something else"));
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(folder, "", &mut Counted::default(), &mut out)?;
    Ok(out)
}

/// Writes the files into the new folder `folder`. Nobody is meant to change them, and none can be run.
pub fn write(files: &Files, folder: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(folder)?;
    for (path, bytes) in files {
        let to = folder.join(path);
        std::fs::create_dir_all(to.parent().unwrap())?;
        let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(&to)?;
        std::io::Write::write_all(&mut file, bytes)?;
        let mut may = file.metadata()?.permissions();
        may.set_readonly(true);
        file.set_permissions(may)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Counted, hash, sound};

    #[test]
    fn a_content_has_one_hash() {
        let file = |p: &str, b: &str| (p.to_string(), b.as_bytes().to_vec());
        // As `printf` and `shasum -a 256` give it by hand.
        assert_eq!(hash(&vec![]), "2548a2ae1254e556ad0db99e36a19f4e7ee1a5f4c7b304518fa2bfaa30517b5d");
        assert_eq!(hash(&vec![file("b.wave", "two\n"), file("a/c.wave", "one\n")]), "6e5f529c5e76dfc4647747ed14087fbd6a4e93b804302ce1a55712a525c78c1b");
        assert_eq!(hash(&vec![file("a/c.wave", "one\n"), file("b.wave", "two\n")]), "6e5f529c5e76dfc4647747ed14087fbd6a4e93b804302ce1a55712a525c78c1b");
    }

    #[test]
    fn only_sound_names_are_taken() {
        let long = "a/".repeat(100) + "a";
        for bad in ["", "/a", "a//b", "../a", "a/..", "a/./b", ".", ".git/config", "a/.GIT/x", "a\\b", "c:x", "a\nb", "\u{1b}[2J", "é", "a.", "a ", " a", "NUL", "aux.wave", "a/com1.txt", &long] {
            assert!(sound(bad).is_err(), "{bad:?}");
        }
        for good in ["a.wave", ".gitignore", "a b/c-d_e+f.txt", "console.wave", ".github/x.yml"] {
            assert!(sound(good).is_ok(), "{good:?}");
        }
    }

    #[test]
    fn names_that_meet_and_too_much_are_refused() {
        for (paths, fine) in [(["a.wave", "b.wave"], true), (["a.wave", "A.wave"], false), (["a/x", "A/y"], false), (["a/x", "a/y"], true), (["a", "A/y"], false)] {
            let mut counted = Counted::default();
            assert_eq!(paths.iter().all(|p| counted.add(p, 1).is_ok()), fine, "{paths:?}");
        }
        assert!(Counted::default().add("a", super::FILE).is_ok() && Counted::default().add("a", super::FILE + 1).is_err());
        let mut counted = Counted::default();
        assert_eq!((0..10).filter(|i| counted.add(&format!("f{i}"), super::FILE).is_ok()).count(), 4);
        let mut counted = Counted::default();
        assert_eq!((0..super::FILES + 5).filter(|i| counted.add(&format!("f{i}"), 0).is_ok()).count(), super::FILES);
    }
}
