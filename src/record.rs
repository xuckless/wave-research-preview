//! What the C of a package was made of, in one record for all of its sources, so that the next build takes the object and no
//! Clang has to read the headers again. It holds only if Clang would find and read the same. Where that cannot be told, there is
//! no record.

use crate::cache;
use crate::crew;
use crate::native::Traits;
use crate::paths;
use crate::sha256::sha256;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// A clock of files may stand still for so long.
const TICK: Duration = Duration::from_millis(20);
/// Text that is not the same tomorrow, or that reads a file which Clang does not name.
const VARIES: &[&str] = &["__DATE__", "__TIME__", "__TIMESTAMP__"];
const EMBEDS: &[&str] = &["embed", "__has_embed"];

/// The sources of a package in its `folder`, and all ways in which Clang is started for them, the first of them to read headers.
pub struct Asked<'a> {
    pub folder: &'a Path,
    pub sources: Vec<&'a str>,
    pub reads: Vec<Vec<String>>,
    pub compiles: Vec<Vec<String>>,
}

/// A file that includes another, both as Clang calls them.
pub type Edge = (String, String);

impl Asked<'_> {
    /// Where the record is, or nothing if nothing is kept.
    pub fn place(&self) -> Option<PathBuf> {
        let ways: Vec<_> = self.reads.iter().map(|w| (w, "-E")).chain(self.compiles.iter().map(|w| (w, "-c"))).collect();
        let plans = crew::all(ways.len(), || (), |(), i| cache::clang(ways[i].0, ways[i].1));
        let mut parts = vec!["object of a package".to_string(), env!("CARGO_PKG_VERSION").into(), self.folder.to_str()?.into(), self.sources.join("\0")];
        for ((way, _), plan) in ways.iter().zip(plans) {
            parts.extend([way.join("\0"), plan?]);
        }
        let all: String = parts.iter().map(|p| format!("{}:{p}", p.len())).collect();
        Some(cache::results()?.join(sha256(all.as_bytes())))
    }

    /// The object, if all is as it was.
    pub fn holds(&self, place: &Path) -> Option<(Vec<u8>, Traits)> {
        let text = String::from_utf8(cache::kept(place)?).ok()?;
        let lines: Vec<&str> = text.lines().collect();
        const AT_ONCE: usize = 256;
        let now = SystemTime::now();
        let parts: Vec<&[&str]> = lines.chunks(AT_ONCE).collect();
        let seen: Option<Vec<Vec<String>>> = crew::all(parts.len(), || (), |(), i| parts[i].iter().map(|l| self.still(l)).collect()).into_iter().collect();
        let new = seen?.concat();
        let object = cache::kept(&place.with_file_name(lines.iter().find_map(|l| l.strip_prefix("= "))?))?;
        let shows = lines.iter().filter_map(|l| l.strip_prefix("s ")).map(String::from).collect();
        let wants = lines.iter().filter_map(|l| l.strip_prefix("w ")?.split_once(' ')).filter_map(|(i, name)| Some((i.parse().ok()?, name.into()))).collect();
        // The next build need not read those of which only the time was new.
        if new.iter().ne(&lines) && self.settled(&new, now) {
            let _ = std::fs::remove_dir_all(place).and_then(|()| cache::keep(place, (new.join("\n") + "\n").as_bytes(), ""));
        }
        Some((object, Traits { shows, wants }))
    }

    /// The same line as it is now, or nothing if Clang would see a difference.
    fn still(&self, line: &str) -> Option<String> {
        let (kind, rest) = line.split_once(' ')?;
        let there = |path: &str| self.folder.join(path).is_file();
        match kind {
            "=" | "s" | "w" => true,
            "+" => there(rest),
            "-" => !there(rest),
            _ => {
                let (sum, path) = rest.split_once(' ')?;
                let is = stands(&self.folder.join(path))?;
                if is == kind {
                    return Some(line.into());
                }
                let own = Path::new(path).is_relative();
                let inside = !own || paths::canonical(&self.folder.join(path)).is_ok_and(|f| f.starts_with(self.folder));
                let bytes = std::fs::read(self.folder.join(path)).ok()?;
                return (inside && sha256(&bytes) == sum).then(|| format!("{is} {rest}"));
            }
        }
        .then(|| line.into())
    }

    /// Whether everything was changed before `then` for the last time, so that a later change has another time.
    fn settled(&self, lines: &[String], then: SystemTime) -> bool {
        let then = then.duration_since(UNIX_EPOCH).unwrap_or_default().saturating_sub(TICK).as_nanos();
        let before = |path: &str| changed_at(&self.folder.join(path)).is_some_and(|at| at < then);
        lines.iter().all(|l| match l.split_once(' ') {
            Some(("=" | "s" | "w" | "-", _)) => true,
            Some(("+", path)) => before(path),
            Some((_, rest)) => rest.split_once(' ').is_some_and(|(_, path)| before(path)),
            None => false,
        })
    }

    /// Writes the record of an object whose making began at `then`, or nothing if a later build could not rely on it. A build does
    /// not need it, so a full disk is no reason to stop.
    pub fn keep(&self, place: &Path, then: SystemTime, edges: &HashSet<Edge>, object: &[u8], traits: &Traits) {
        if let Some(mut lines) = self.made_of(edges).filter(|lines| self.settled(lines, then)) {
            let key = sha256(object);
            lines.extend(traits.shows.iter().map(|n| format!("s {n}")).chain(traits.wants.iter().map(|(i, n)| format!("w {i} {n}"))).chain([format!("= {key}")]));
            let _ = cache::keep(&place.with_file_name(key), object, "");
            // The old one, if there is one, does not hold any more.
            let _ = std::fs::remove_dir_all(place);
            let _ = cache::keep(place, (lines.join("\n") + "\n").as_bytes(), "");
        }
    }

    fn made_of(&self, edges: &HashSet<Edge>) -> Option<Vec<String>> {
        let mut files: BTreeSet<&str> = self.sources.iter().copied().collect();
        files.extend(edges.iter().flat_map(|(from, to)| [from.as_str(), to]));
        let files: Vec<&str> = files.into_iter().collect();
        let read = crew::all(files.len(), || (), |(), i| {
            let bytes = std::fs::read(self.folder.join(files[i])).ok()?;
            let line = format!("{} {} {}", stands(&self.folder.join(files[i]))?, sha256(&bytes), files[i]);
            Some((line, names(&String::from_utf8_lossy(&bytes))?))
        });
        let read: Vec<(String, Names)> = read.into_iter().collect::<Option<_>>()?;
        let defined: BTreeSet<&str> = read.iter().flat_map(|(_, n)| &n.defined).map(String::as_str).collect();
        let mut searched = Vec::new();
        for way in &self.reads {
            searched.extend(folders(self.folder, way)?);
        }
        searched.sort();
        searched.dedup();
        // Every place where Clang looks for something that one of the files names, and whether there is a file.
        let mut places: BTreeMap<String, Option<PathBuf>> = BTreeMap::new();
        let mut finds: HashMap<&str, HashSet<PathBuf>> = HashMap::new();
        for (file, (_, names)) in files.iter().zip(&read) {
            let beside = file.rsplit_once('/').map_or(".", |(folder, _)| folder);
            let computed = if names.computed { defined.iter().copied().collect() } else { vec![] };
            for name in names.included.iter().map(String::as_str).chain(computed) {
                let folders = searched.iter().map(|s| s.at(name)).chain([Some(joined(beside, name))]);
                for path in folders.flatten() {
                    let there = places.entry(path.clone()).or_insert_with(|| paths::canonical(&self.folder.join(&path)).ok().filter(|p| p.is_file()));
                    finds.entry(file).or_default().extend(there.clone());
                }
            }
        }
        // What Clang found has to be among them, or the names were not understood.
        let known = |(from, to): &Edge| paths::canonical(&self.folder.join(to)).is_ok_and(|to| finds.get(from.as_str()).is_some_and(|all| all.contains(&to)));
        let plain = places.keys().map(String::as_str).chain(files.iter().copied()).all(|p| !p.contains(['\n', '\\']));
        (plain && edges.iter().all(known)).then(|| {
            let read = read.into_iter().map(|(line, _)| line);
            read.chain(places.iter().map(|(path, there)| format!("{} {path}", if there.is_some() { '+' } else { '-' }))).collect()
        })
    }
}

/// What there is to know about a file without reading it, in one word.
#[cfg(unix)]
fn stands(path: &Path) -> Option<String> {
    use std::os::unix::fs::MetadataExt;
    let f = std::fs::metadata(path).ok()?;
    f.is_file().then(|| format!("{}.{}.{}.{}.{}.{}.{}", f.size(), f.mtime(), f.mtime_nsec(), f.ctime(), f.ctime_nsec(), f.dev(), f.ino()))
}

/// When the file or what is known of it was changed last, in nanoseconds since 1970.
#[cfg(unix)]
fn changed_at(path: &Path) -> Option<u128> {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(path).ok().map(|f| f.ctime() as u128 * 1_000_000_000 + f.ctime_nsec() as u128)
}

/// Windows does not say it, so there is no record.
#[cfg(windows)]
fn stands(_: &Path) -> Option<String> {
    None
}

#[cfg(windows)]
fn changed_at(_: &Path) -> Option<u128> {
    None
}

fn joined(folder: &str, name: &str) -> String {
    if name.starts_with('/') || folder == "." { name.into() } else { format!("{folder}/{name}") }
}

/// A folder in which Clang looks for headers. In one of frameworks `<A/b.h>` is `A.framework/Headers/b.h`.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Searched {
    path: String,
    frameworks: bool,
}

impl Searched {
    fn at(&self, name: &str) -> Option<String> {
        if !self.frameworks {
            return Some(joined(&self.path, name));
        }
        let (framework, header) = name.split_once('/')?;
        Some(format!("{}/{framework}.framework/Headers/{header}", self.path))
    }
}

/// All folders in which Clang looks for headers, those too that are not there.
fn folders(folder: &Path, way: &[String]) -> Option<Vec<Searched>> {
    let out = Command::new("clang").current_dir(folder).args(way).args(["-E", "-v"]).stdin(std::process::Stdio::null()).output().ok()?;
    let said = String::from_utf8(out.stderr).ok()?;
    let mut found = Vec::new();
    for line in said.lines() {
        let missing = line.strip_prefix("ignoring nonexistent directory \"").and_then(|l| l.strip_suffix('"'));
        if let Some(path) = missing.or_else(|| line.strip_prefix(' ').filter(|l| !l.starts_with(['"', ' ']))) {
            let (path, frameworks) = path.strip_suffix(" (framework directory)").map_or((path, path.ends_with("/Frameworks")), |p| (p, true));
            found.push(Searched { path: path.into(), frameworks });
        }
    }
    (out.status.success() && !found.is_empty()).then_some(found)
}

/// What a file names that Clang would look for.
#[derive(Default, Debug, PartialEq)]
struct Names {
    /// By `#include` and `__has_include`, whatever the conditions around it are.
    included: Vec<String>,
    /// An `#include` has a macro behind it, and `defined` what one may stand for.
    computed: bool,
    defined: Vec<String>,
}

/// Nothing if the file could change what it says by itself, or asks for something that only Clang can work out.
fn names(text: &str) -> Option<Names> {
    let mut names = Names::default();
    if VARIES.iter().any(|v| text.contains(v)) {
        return None;
    }
    let quoted = |s: &str| {
        let s = s.trim_start();
        let end = match s.chars().next()? {
            '"' => '"',
            '<' => '>',
            _ => return None,
        };
        Some(s[1..].split_once(end)?.0.to_string()).filter(|n| !n.contains('\n'))
    };
    for line in text.lines() {
        let directive = line.trim_start().strip_prefix('#').map(|l| l.trim_start().split_at_checked(l.trim_start().find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(l.trim_start().len())).unwrap());
        match directive {
            Some(("include" | "include_next" | "import", what)) => match quoted(what) {
                Some(name) => names.included.push(name),
                None => names.computed = true,
            },
            Some(("define", what)) => {
                let value = what.trim_start().split_once([' ', '\t']).map(|(_, v)| v);
                names.defined.extend(value.and_then(quoted).filter(|v| v.contains('.') && !v.contains(' ')));
            }
            Some((word, _)) if EMBEDS.contains(&word) => return None,
            _ => {}
        }
        if line.contains(EMBEDS[1]) {
            return None;
        }
        let mut before = 0;
        while let Some(at) = line[before..].find("__has_include").map(|i| i + before) {
            let rest = line[at + "__has_include".len()..].trim_start_matches("_next").trim_start();
            before = at + 1;
            // Without anything behind it, somebody asks whether there is such a word, or makes one.
            let Some(what) = rest.strip_prefix('(').filter(|_| !matches!(directive, Some(("define", w)) if w.trim_start().starts_with("__has_include"))) else { continue };
            names.included.push(quoted(what)?);
        }
    }
    Some(names)
}

/// Who includes whom in what the preprocessor made of `source`, by the lines `# 1 "lib/a.h" 1` where it enters a file. Nothing if a
/// name is written in a way that has to be read.
pub fn edges(source: &str, text: &str) -> Option<HashSet<Edge>> {
    let plain = |name: &str| name.strip_prefix("./").unwrap_or(name).to_string();
    let (mut found, mut inside) = (HashSet::new(), vec![source.to_string()]);
    for line in text.lines().filter_map(|l| l.strip_prefix("# ")) {
        let Some((name, flags)) = line.split_once(" \"").and_then(|(_, l)| l.rsplit_once('"')) else { continue };
        if name.contains('\\') {
            return None;
        }
        if name.starts_with('<') {
            continue;
        }
        match flags.split_whitespace().next() {
            Some("1") => {
                found.insert((inside.last()?.clone(), plain(name)));
                inside.push(plain(name));
            }
            Some("2") => _ = (inside.len() > 1).then(|| inside.pop()),
            _ => {}
        }
    }
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_says_what_clang_looks_for() {
        let text = "#include <a.h>\n # include_next \"b/c.h\" // there\n#ifdef __has_include\n#if __has_include(<d.h>) || __has_include_next ( \"e.h\")\n#endif\n#endif\n#define __has_include(x) 0\n#define FILE \"f.h\"\n#define SAID \"no name\"\n#include FILE\n";
        let all = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
        assert_eq!(names(text), Some(Names { included: all(&["a.h", "b/c.h", "d.h", "e.h"]), computed: true, defined: all(&["f.h"]) }));
        for unknown in ["#if __has_include(FILE)\n", "int then(void) { return sizeof __TIME__; }\n", "#embed \"a.bin\"\n", "#if __has_embed(\"a.bin\")\n"] {
            assert_eq!(names(unknown), None, "{unknown}");
        }
    }

    #[test]
    fn edges_are_read_from_the_marks() {
        let text = "# 1 \"./a.c\"\n# 1 \"<built-in>\" 1\n# 1 \"<command line>\" 1\n# 1 \"<built-in>\" 2\n# 1 \"./a.c\" 2\n# 1 \"./b.h\" 1\n# 1 \"/usr/include/c.h\" 1 3 4\n# 2 \"./b.h\" 2\n# 3 \"./a.c\" 2\n# 1 \"d.h\" 1\n";
        let edge = |from: &str, to: &str| (from.to_string(), to.to_string());
        assert_eq!(edges("a.c", text), Some([edge("a.c", "b.h"), edge("b.h", "/usr/include/c.h"), edge("a.c", "d.h")].into()));
        assert_eq!(edges("a.c", "# 1 \"a\\\"b.h\" 1\n"), None);
    }
}
