//! Object files that Clang made before. They are in one folder per user, under a name that says everything they depend on, so
//! one is never out of date, only unused.

use crate::paths;
use crate::crew;
use crate::place;
use crate::sha256::sha256;
use crate::store;
use std::fs;
use std::io::{Error, Result, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, SystemTime};

/// Assembly that reads a file which Clang does not name. It may be written in capitals too.
const READS: &[&str] = &[".incbin", ".include"];

const DAY: Duration = Duration::from_secs(24 * 60 * 60);
/// How long a result stays that nobody uses, and how many bytes all of them may take.
const UNUSED: Duration = Duration::from_secs(30 * 24 * 60 * 60);
const MOST: u64 = 5 << 30;

/// What is in the folder of a user, by the name of the folder it is in and by what people call it.
const RESULTS: &str = "results";
const KINDS: &[(&str, &str)] = &[(store::PACKAGES, "packages"), (RESULTS, "object files")];

/// The two files of a result. The second has the checksum of the first, and below it what the system's headers were like.
const OBJECT: &str = "object";
const SUM: &str = "sum";
/// Its time is when somebody last looked for results that nobody uses.
const SWEPT: &str = "swept";

/// A file of C or of assembly to be compiled.
pub struct Unit {
    /// What its object is called, without the ending.
    pub name: String,
    pub text: Vec<u8>,
    pub from: From,
    pub flags: Vec<String>,
}

impl Unit {
    /// Whether it may read a file that Clang does not name.
    pub fn reads(&self) -> bool {
        let text = self.text.to_ascii_lowercase();
        READS.iter().any(|r| text.windows(r.len()).any(|w| w == r.as_bytes()))
    }
}

pub enum From {
    /// `wave` itself has it. This is what it includes from the folder that the objects go to.
    Wave(String),
    /// The preprocessor has put in all that it includes. It is compiled in the folder it came from, whose name debuggers are told.
    Folder(PathBuf),
}

/// Compiles each of `units`, or finds what became of it before, and gives the objects, which are in the folder `dir`. Or else
/// the number of the first that Clang refused, whichever ended first, and what it said is told.
pub fn objects(dir: &str, units: &[Unit]) -> Result<std::result::Result<Vec<String>, usize>> {
    let results = results();
    let done = crew::all(units.len(), || (), |(), i| object(dir, &units[i], results.as_deref()));
    if let Some(results) = &results {
        sweep(results);
    }
    let mut objects = vec![];
    for (i, one) in done.into_iter().enumerate() {
        let (object, clang) = one?;
        if let Some(refused) = clang.filter(|c| !c.status.success()) {
            crew::Turn::to_print();
            std::io::stderr().write_all(&refused.stderr)?;
            return Ok(Err(i));
        }
        objects.push(object);
    }
    Ok(Ok(objects))
}

/// Writes one object, and gives its path and what Clang said if it had to be asked.
fn object(dir: &str, unit: &Unit, results: Option<&Path>) -> Result<(String, Option<Output>)> {
    let path = format!("{dir}/{}.o", unit.name);
    let place = results.and_then(|results| Some(results.join(key(unit)?)));
    if let Some(object) = place.as_deref().and_then(kept) {
        fs::write(&path, object)?;
        return Ok((path, None));
    }
    // Clang may run in another folder.
    let made = paths::canonical(Path::new(dir))?.join(&unit.name);
    let (out, headers) = (made.with_added_extension("o"), made.with_added_extension("d"));
    let (folder, rule) = match &unit.from {
        From::Wave(_) => (Path::new(dir), vec!["-MD".as_ref(), "-MT".as_ref(), OBJECT.as_ref(), "-MF".as_ref(), headers.as_os_str()]),
        From::Folder(folder) => (folder.as_path(), vec![]),
    };
    let mut clang = Command::new("clang")
        .current_dir(folder)
        .args(&unit.flags)
        .args(["-c", "-o"])
        .arg(out)
        .args(&rule)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // Clang may end before it has read all, and then says why.
    let _ = clang.stdin.take().unwrap().write_all(&unit.text);
    let said = clang.wait_with_output()?;
    if let (Some(place), true) = (place, said.status.success()) {
        // A build does not need the cache, so a full disk or a folder that nobody may write to is no reason to stop.
        let _ = fs::read(&path).and_then(|object| {
            let rule = if rule.is_empty() { String::new() } else { fs::read_to_string(&headers)? };
            keep(&place, &object, &rule)
        });
    }
    Ok((path, Some(said)))
}

/// Everything that an object depends on, except for the system's headers, which only Clang can name. Nothing if there may be more.
fn key(unit: &Unit) -> Option<String> {
    let from = match &unit.from {
        From::Wave(beside) => beside.as_bytes(),
        From::Folder(_) if unit.reads() => return None,
        From::Folder(folder) => folder.as_os_str().as_encoded_bytes(),
    };
    let parts = [env!("CARGO_PKG_VERSION").as_bytes(), clang(&unit.flags, "-c")?.as_bytes(), from, &unit.text].map(|p| [format!("{}:", p.len()).as_bytes(), p].concat());
    Some(sha256(&parts.concat()))
}

/// What Clang would do with these flags: which one it is, the target, and every option that it adds itself, reads in a file
/// of its own or takes from the environment, among them the folders of the system's headers. `until` says whether it compiles, `-c`,
/// or only reads headers, `-E`. Nothing if it does not say.
pub fn clang(flags: &[String], until: &'static str) -> Option<String> {
    type Plan = (Vec<String>, &'static str, String);
    static ASKED: Mutex<Vec<Plan>> = Mutex::new(Vec::new());
    let known = |asked: &Vec<Plan>| asked.iter().find(|a| a.0 == flags && a.1 == until).map(|a| a.2.clone());
    if let Some(plan) = known(&ASKED.lock().unwrap()) {
        return Some(plan);
    }
    // It names the folder it runs in, which must not make a difference.
    let done = Command::new("clang").current_dir("/").args(flags).args([until, "-o", OBJECT, "-###"]).stdin(Stdio::null()).output().ok()?;
    let mut plan = String::from_utf8_lossy(&done.stderr).into_owned();
    // That program may be built anew and still say that it is the same version, and a new header in one of the folders may hide
    // one that is known.
    let paths = plan.split('"').filter_map(|word| Some(&word[word.find('/')?..])).filter(|path| *path != "/");
    let named: String = paths.filter_map(header).collect();
    if named.is_empty() {
        return None;
    }
    plan.push_str(&named);
    // Another thread may have asked at the same time, and all go on with what the first one heard.
    let mut asked = ASKED.lock().unwrap();
    Some(known(&asked).unwrap_or_else(|| {
        asked.push((flags.to_vec(), until, plan.clone()));
        plan
    }))
}

/// The object at `place`, if it is there, whole, and made with the headers that the system has now.
pub fn kept(place: &Path) -> Option<Vec<u8>> {
    let (object, sum) = (fs::read(place.join(OBJECT)).ok(), fs::read_to_string(place.join(SUM)).ok());
    let fits = |object: &Vec<u8>| {
        let sum = sum?;
        let (checksum, headers) = sum.split_once('\n')?;
        (checksum == sha256(object) && headers.lines().all(|l| l.split_once(' ').is_some_and(|(_, path)| header(path).as_deref() == Some(l)))).then_some(())
    };
    let object = object.filter(|o| fits(o).is_some());
    match &object {
        // From now on it was used today.
        Some(_) => _ = fs::File::options().append(true).open(place.join(SUM)).and_then(|f| f.set_modified(SystemTime::now())),
        None => _ = fs::remove_dir_all(place),
    }
    object
}

/// Two builds may make the same result at once, so it is written under a name of its own and moved to its place in one step.
pub fn keep(place: &Path, object: &[u8], made_from: &str) -> Result<()> {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let mut sum = sha256(object) + "\n";
    for path in headers(made_from) {
        let line = header(&path).ok_or_else(|| Error::other(format!("{path} went away")))?;
        sum.extend([&line, "\n"]);
    }
    let new = place.with_file_name(format!(".{}.{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed)));
    fs::create_dir_all(&new)?;
    let done = fs::write(new.join(OBJECT), object).and_then(|()| fs::write(new.join(SUM), sum)).and_then(|()| fs::rename(&new, place));
    if done.is_err() {
        // Somebody else was faster, or it cannot be written.
        fs::remove_dir_all(&new)?;
    }
    done
}

/// What there is to know about a file without reading it.
fn header(path: &str) -> Option<String> {
    let file = fs::metadata(path).ok()?;
    let changed = file.modified().ok()?.duration_since(SystemTime::UNIX_EPOCH).ok()?;
    Some(format!("{}.{} {path}", changed.as_nanos(), file.len()))
}

/// The headers of the system in the rule for `make` that Clang writes. Those of the folder it runs in are part of the key.
fn headers(rule: &str) -> Vec<String> {
    let (mut all, mut word) = (vec![], String::new());
    let mut left = rule.replace("\\\n", " ").chars().collect::<Vec<_>>().into_iter().peekable();
    while let Some(c) = left.next() {
        match c {
            '\\' if left.peek().is_some_and(|c| " #\\".contains(*c)) => word.extend(left.next()),
            '$' if left.peek() == Some(&'$') => word.extend(left.next()),
            c if c.is_whitespace() => all.push(std::mem::take(&mut word)),
            c => word.push(c),
        }
    }
    all.push(word);
    all.retain(|w| Path::new(w).is_absolute());
    all
}

/// Without a folder for this user nothing is kept.
pub fn results() -> Option<PathBuf> {
    place::cache().ok().map(|f| f.join(RESULTS))
}

/// A result or a package that is there: when a result was last used, and how many bytes it has.
struct Entry {
    path: PathBuf,
    used: SystemTime,
    size: u64,
}

/// All that `wave` keeps in `folder`, and what one that was stopped left there.
fn entries(folder: &Path) -> Vec<Entry> {
    let entry = |path: PathBuf| {
        let name = path.file_name()?.to_str()?;
        let ours = name.len() == 64 && name.bytes().all(|b| b.is_ascii_hexdigit()) || name.starts_with('.');
        let used = fs::metadata(path.join(SUM)).or_else(|_| fs::metadata(&path)).ok()?.modified().ok()?;
        (ours && path.is_dir()).then(|| Entry { used, size: size(&path), path })
    };
    fs::read_dir(folder).into_iter().flatten().filter_map(|e| entry(e.ok()?.path())).collect()
}

/// How many bytes the files below `path` have.
fn size(path: &Path) -> u64 {
    let below = fs::read_dir(path).into_iter().flatten().flatten();
    below.map(|e| e.metadata().map_or(0, |m| if m.is_dir() { size(&e.path()) } else { m.len() })).sum()
}

/// Once a day, throws away what nobody used for long, and then the oldest until the rest is small enough.
fn sweep(results: &Path) {
    let (now, mark) = (SystemTime::now(), results.join(SWEPT));
    let since = |then: SystemTime| now.duration_since(then).unwrap_or_default();
    if fs::metadata(&mark).and_then(|m| m.modified()).is_ok_and(|then| since(then) < DAY) || fs::write(&mark, "").is_err() {
        return;
    }
    let mut all = entries(results);
    all.sort_by_key(|e| std::cmp::Reverse(e.used));
    let mut size = 0;
    for e in all {
        size += e.size;
        if since(e.used) > UNUSED || size > MOST {
            let _ = fs::remove_dir_all(e.path);
        }
    }
}

/// What `wave cache` says.
pub fn shown() -> std::result::Result<String, String> {
    let folder = place::cache()?;
    let row = |(kind, called): &(&str, &str)| {
        let all = entries(&folder.join(kind));
        format!("\n{} {called}, {:.1} MB", all.len(), all.iter().map(|e| e.size).sum::<u64>() as f64 / 1e6)
    };
    Ok(folder.display().to_string() + &KINDS.iter().map(row).collect::<String>())
}

/// `wave cache clean`. It takes away what it knows, and nothing else that lies there.
pub fn clean() -> std::result::Result<String, String> {
    let folder = place::cache()?;
    for e in KINDS.iter().flat_map(|k| entries(&folder.join(k.0))) {
        match fs::remove_dir_all(&e.path) {
            Err(why) if why.kind() != std::io::ErrorKind::NotFound => return Err(format!("{}: {why}", e.path.display())),
            _ => {}
        }
    }
    Ok(format!("{} is empty", folder.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headers_are_read_from_the_rule() {
        let rule = "a.o: - /usr/include/stdio.h \\\n  common.h /Some\\ Where/a\\#b$$c.h \\\n\n/x/y.h\n";
        assert_eq!(headers(rule), ["/usr/include/stdio.h", "/Some Where/a#b$c.h", "/x/y.h"]);
    }
}
