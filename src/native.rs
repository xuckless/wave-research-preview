//! The files of C and of assembly that `wave.toml` lists: compiled by the Clang that compiles the program, and looked at before they are linked.

use crate::CLANG;
use crate::paths;
use crate::cache::{self, From, Unit};
use crate::crew;
use crate::library;
use crate::record;
use crate::diag::Diag;
use crate::settings::{C, Refused};
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::Path;
use std::process::Command;
use std::time::SystemTime;

/// Where C finds the headers of its folder: before those of the system, which may have others of the same library. None of them
/// takes the place of a `<string.h>`, see `HIDES`.
pub const FINDS: &[&str] = &["-I", "."];

/// Headers of C, of POSIX and of the two systems that lie in no folder, without their ending, and the folders of all others. What
/// has such a name would be read by the headers of the system too. macOS does not tell capitals apart.
const HIDES: &[&str] = &[
    "assert", "complex", "ctype", "errno", "fenv", "float", "inttypes", "iso646", "limits", "locale", "math", "setjmp", "signal", "stdalign", "stdarg",
    "stdatomic", "stdbit", "stdbool", "stdckdint", "stddef", "stdint", "stdio", "stdlib", "stdnoreturn", "string", "tgmath", "threads", "time", "uchar",
    "wchar", "wctype", "aio", "cpio", "dirent", "dlfcn", "fcntl", "fmtmsg", "fnmatch", "ftw", "glob", "grp", "iconv", "ifaddrs", "langinfo", "libgen",
    "libintl", "monetary", "mqueue", "ndbm", "netdb", "nl_types", "poll", "pthread", "pwd", "regex", "sched", "search", "semaphore", "spawn", "strings",
    "stropts", "syslog", "tar", "termios", "trace", "ulimit", "unistd", "utime", "utmpx", "wordexp", "alloca", "byteswap", "elf", "endian", "err",
    "execinfo", "features", "getopt", "link", "malloc", "memory", "paths", "sysexits", "ucontext", "availability", "availabilityinternal",
    "availabilitymacros", "availabilityversions", "targetconditionals", "xlocale", "cdefs", "_ctype", "_locale", "_stdio", "_time", "_wctype", "runetype",
];
const FOLDERS: &[&str] = &[
    "arpa", "net", "netinet", "sys", "asm", "asm-generic", "bits", "gnu", "linux", "misc", "netpacket", "architecture", "arm", "arm64", "i386", "libkern",
    "mach", "mach-o", "mach_debug", "machine", "malloc", "netinet6", "os", "pthread", "secure", "x86_64", "xlocale", "_types",
];

/// A header in `folder` that would take the place of one of the system.
pub fn hides(folder: &Path) -> Option<String> {
    let names = |folder: &Path| std::fs::read_dir(folder).into_iter().flatten().flatten().filter_map(|f| f.file_name().into_string().ok()).collect::<Vec<_>>();
    let header = |name: &String| name.to_lowercase().ends_with(".h");
    let mut found = Vec::new();
    for name in names(folder) {
        let small = name.to_lowercase();
        if small.strip_suffix(".h").is_some_and(|n| HIDES.contains(&n)) {
            found.push(name);
        } else if FOLDERS.contains(&small.as_str()) {
            found.extend(names(&folder.join(&name)).into_iter().filter(header).map(|h| format!("{name}/{h}")));
        }
    }
    found.into_iter().min()
}

/// How a source ends, and what Clang calls it as it is written and once the preprocessor is through with it.
pub const KINDS: &[(&str, &str, &str)] = &[(".c", "c", "cpp-output"), (".S", "assembler-with-cpp", "assembler")];

/// Assembly that says nothing of the stack would else let code run on it, in the whole program.
const STACK: &str = "-Wa,--noexecstack";

/// The C of a package once it is compiled.
struct Made {
    /// One object that has all of it.
    object: String,
    traits: Traits,
}

/// What others have to know of an object without reading it.
#[derive(Default, Debug, PartialEq)]
pub struct Traits {
    /// What it has under a name that others can use, as C calls it.
    pub shows: Vec<String>,
    /// What it looks for, and the number of the first source that does.
    pub wants: Vec<(usize, String)>,
}

/// Compiles the C of every package in the empty folder `dir`, and gives an object of each.
pub fn all(c: &[&C], dir: &str, flags: &[&str], checks: &[&str]) -> std::io::Result<Result<Vec<String>, Refused>> {
    let mut objects: Vec<String> = Vec::new();
    let mut taken: HashMap<String, &C> = HashMap::new();
    for (i, c) in c.iter().enumerate().filter(|(_, c)| !c.sources.is_empty()) {
        let own = format!("{dir}/{i}");
        std::fs::create_dir(&own)?;
        // Sanitizers bring names of their own on some systems, the same into every object, so they are not looked at.
        let plain = match compile(c, &own, flags, "plain", true)? {
            Ok(made) => made,
            Err(refused) => return Ok(Err(refused)),
        };
        std::fs::write(format!("{own}/{WANTS}"), plain.traits.wants.iter().map(|(k, name)| format!("{k} {name}\n")).collect::<String>())?;
        for name in plain.traits.shows {
            // Twice in one package, the linker says it.
            if let Some(other) = taken.insert(name.clone(), c).filter(|other| !std::ptr::eq(*other, *c)) {
                return Ok(Err(c.refused(Diag::new("E0810", c.at, format!("the C of `{}` and that of `{}` both have something called `{name}`, and C has a single space of names", c.library, other.library)))));
            }
        }
        if checks.is_empty() {
            objects.push(plain.object);
            continue;
        }
        match compile(c, &own, &[flags, checks].concat(), "checked", false)? {
            Ok(made) => objects.push(made.object),
            Err(refused) => return Ok(Err(refused)),
        }
    }
    Ok(Ok(objects))
}

/// Compiles all sources into one object called `end`, or takes that of an earlier build. What sanitizers put into an object runs
/// early too, so only one without them is `searched`.
fn compile(c: &C, dir: &str, flags: &[&str], end: &str, searched: bool) -> std::io::Result<Result<Made, Refused>> {
    let dir = paths::canonical(Path::new(dir))?.display().to_string();
    let own = |language: &'static str| CLANG.iter().filter(|a| !["-", "-lm"].contains(a)).map(move |a| if *a == "c" { language } else { a }).chain(flags.iter().copied()).chain(FINDS.iter().copied()).chain([STACK]);
    let kinds: Vec<_> = c.sources.iter().map(|s| KINDS.iter().find(|k| s.0.ends_with(k.0)).expect("settings take no other")).collect();
    let mut used = kinds.clone();
    used.sort();
    used.dedup();
    let way = |language| own(language).chain(["-"]).map(String::from).collect();
    let asked = record::Asked { folder: &c.folder, sources: c.sources.iter().map(|s| s.0.as_str()).collect(), reads: used.iter().map(|k| way(k.1)).collect(), compiles: used.iter().map(|k| way(k.2)).collect() };
    let (place, object) = (asked.place(), format!("{dir}/{end}.o"));
    if let Some((known, traits)) = place.as_ref().and_then(|p| asked.holds(p)) {
        std::fs::write(&object, known)?;
        return Ok(Ok(Made { object, traits }));
    }
    let then = SystemTime::now();
    let refused = |i: usize, why: &str| c.refused(Diag::new("E0810", c.sources[i].1, format!("`{}` {why}", c.sources[i].0)));
    let (units, edges) = match included(c, &dir, end, &kinds, own)? {
        Ok(read) => read,
        Err((i, why)) => return Ok(Err(refused(i, &why))),
    };
    let objects = match cache::objects(&dir, &units)? {
        Ok(objects) => objects,
        Err(i) => return Ok(Err(refused(i, REFUSED))),
    };
    let mut traits = Traits::default();
    for (i, path) in objects.iter().enumerate() {
        let bytes = std::fs::read(path)?;
        if let Some(what) = unfit(&bytes).filter(|_| searched) {
            return Ok(Err(refused(i, what)));
        }
        traits.shows.extend(shown(&bytes).unwrap_or_default());
        traits.wants.extend(named(&bytes, Has::Wants).unwrap_or_default().into_iter().map(|n| (i, n)));
    }
    let mut met: HashSet<String> = traits.shows.iter().cloned().collect();
    traits.wants.retain(|(_, name)| met.insert(name.clone()));
    if library::joined(&objects, &object)?.is_some() {
        return Ok(Err(c.refused(Diag::new("E0810", c.at, format!("the files of `{}` do not go together, for what the linker says above", c.library)))));
    }
    if let (Some(place), Some(edges), false) = (place, edges, units.iter().any(Unit::reads)) {
        asked.keep(&place, then, &edges, &std::fs::read(&object)?, &traits);
    }
    Ok(Ok(Made { object, traits }))
}

/// What a compiler needs of all sources, and who includes whom, if that can be told. Or what is wrong with the first that Clang
/// refuses or that reads what it may not. All that a source includes is put in first. Then the text says everything that its
/// object depends on, also where a new header hides another one.
type Included = (Vec<Unit>, Option<HashSet<record::Edge>>);
fn included<'a, F: Iterator<Item = &'a str>>(c: &C, dir: &str, end: &str, kinds: &[&(&str, &'static str, &'static str)], own: impl Fn(&'static str) -> F + Sync) -> std::io::Result<Result<Included, (usize, String)>> {
    let rule = |i: usize| format!("{dir}/{i}.{end}.d");
    let read = crew::all(c.sources.len(), || (), |(), i| Command::new("clang").current_dir(&c.folder).args(own(kinds[i].1)).args(["-E", "-MMD", "-MF", &rule(i)]).arg(format!("./{}", c.sources[i].0)).output());
    let (mut units, mut edges) = (Vec::new(), Some(HashSet::new()));
    for (i, read) in read.into_iter().enumerate() {
        let read = read?;
        if !read.status.success() {
            std::io::stderr().write_all(&read.stderr)?;
            return Ok(Err((i, REFUSED.into())));
        }
        let text = String::from_utf8_lossy(&read.stdout);
        // Where a header begins, the text says `# 1 "lib/a.h" 1`. A `#line` of the source has no number behind the name.
        let entered = text.lines().filter_map(|l| l.strip_prefix("# 1 \"")?.split_once("\" 1")).map(|(name, _)| name);
        if let Some(file) = outside(&c.folder, &std::fs::read_to_string(rule(i))?, entered) {
            return Ok(Err((i, format!("includes `{file}`, which is outside of the folder of `wave.toml`"))));
        }
        edges = edges.zip(record::edges(&c.sources[i].0, &text)).map(|(mut all, more)| {
            all.extend(more);
            all
        });
        units.push(Unit { name: format!("{i}.{end}"), text: read.stdout, from: From::Folder(c.folder.clone()), flags: own(kinds[i].2).chain(["-"]).map(String::from).collect() });
    }
    Ok(Ok((units, edges)))
}

/// The file beside the object of a package that says what it looks for, for whoever has to explain what a linker missed.
const WANTS: &str = "wants";
const REFUSED: &str = "is refused by Clang, for what it says above";

/// What Clang from Apple reads by itself, and names with what the C asked for.
const SDK: &str = "/SDKSettings.json";

/// The first file outside of `folder` in what Clang says that an object was made of. The headers of the system are not in there,
/// and Clang counts among them whatever a header with `#pragma clang system_header` includes. So `entered` has all headers that it says it read, of which
/// those of the folder have no `/` in front, and what is no file has a `<`.
pub fn outside<'a>(folder: &Path, made_of: &str, entered: impl Iterator<Item = &'a str>) -> Option<String> {
    let files = made_of.split_once(": ")?.1.replace("\\\n", " ").replace("\\ ", "\0");
    let entered = entered.filter(|f| !f.starts_with(['/', '<'])).map(String::from);
    let mut files = files.split_whitespace().map(|f| f.replace('\0', " ")).chain(entered);
    files.find(|f| !f.ends_with(SDK) && !paths::canonical(&folder.join(f)).is_ok_and(|f| f.starts_with(folder)))
}

/// How the linkers of Apple, GNU and LLVM say that they miss a name, which stands between the two.
const MISSES: &[(&str, &str)] = &[("  \"_", "\", referenced from:"), ("undefined reference to `", "'"), ("undefined reference to '", "'"), ("undefined symbol: ", "")];

/// The names of C that a linker did not find, by what it said, each once.
pub fn missed(said: &str) -> Vec<String> {
    let mut all: Vec<String> = vec![];
    for line in said.lines() {
        let found = MISSES.iter().find_map(|(before, after)| line.split_once(before)?.1.strip_suffix(after));
        if let Some(name) = found.filter(|n| !all.iter().any(|a| a == n)) {
            all.push(name.into());
        }
    }
    all
}

const ELF: &[u8] = b"\x7fELF\x02\x01";
const MACH_O: &[u8] = &[0xcf, 0xfa, 0xed, 0xfe];
const RUNS: &str = "would run code before `main`, and nothing may do that by being linked";
const TELLS: &str = "tells the linker what to do, and only `library` and `frameworks` in `wave.toml` name what a program is linked with";
/// What no object may have: sections of ELF by their type, and by how their name starts.
const BARRED_TYPES: &[(u64, &str)] = &[(14, RUNS), (16, RUNS), (0x6fff_4c01, TELLS), (0x6fff_4c04, TELLS)];
const BARRED_NAMES: &[(&str, &str)] = &[(".init", RUNS), (".preinit_array", RUNS), (".ctors", RUNS), (".interp", TELLS)];
/// The same for sections of Mach-O whose content runs, by what the lowest byte of its flags says: pointers, those of a thread, and
/// offsets.
const EARLY_KINDS: &[u64] = &[0x9, 0x15, 0x16];
/// The command of Mach-O that has options for the linker.
const OPTIONS: u64 = 0x2d;
const SYMBOLS: u64 = 2;
/// A symbol whose value is found by running a function.
const FOUND_BY_CODE: u64 = 10;

/// The number of `bytes` bytes that begins at `at`.
fn number(object: &[u8], at: u64, bytes: u64) -> Option<u64> {
    let part = object.get(usize::try_from(at).ok()?..usize::try_from(at.checked_add(bytes)?).ok()?)?;
    Some(part.iter().rev().fold(0, |n, b| n << 8 | u64::from(*b)))
}

/// The source of `c` that uses `name` of C without having it, by what `all` left in `dir`.
pub fn user<'a>(c: &[&'a C], dir: &str, name: &str) -> Option<(&'a C, usize)> {
    c.iter().enumerate().find_map(|(i, c)| {
        let wants = std::fs::read_to_string(format!("{dir}/{i}/{WANTS}")).ok()?;
        let line = wants.lines().find_map(|l| l.split_once(' ').filter(|w| w.1 == name))?;
        Some((*c, line.0.parse().ok()?))
    })
}

/// What becomes of a name in an object.
#[derive(Clone, Copy, PartialEq)]
enum Has {
    /// It is there, for others too.
    Shows,
    /// Something else has to have it.
    Wants,
}

/// What an object has under a name that others can use, as C calls it.
pub fn shown(object: &[u8]) -> Option<Vec<String>> {
    named(object, Has::Shows)
}

fn named(object: &[u8], what: Has) -> Option<Vec<String>> {
    let number = |at, bytes| number(object, at, bytes);
    let name = |at: u64| Some(String::from_utf8_lossy(object.get(at as usize..)?.split(|b| *b == 0).next()?).into_owned());
    let mut found = Vec::new();
    if object.starts_with(ELF) {
        let (table, size, count) = (number(0x28, 8)?, number(0x3a, 2)?, number(0x3c, 2)?);
        for section in (0..count).map(|i| table + i * size) {
            if number(section + 4, 4)? != SYMBOLS {
                continue;
            }
            let (from, long, names) = (number(section + 24, 8)?, number(section + 32, 8)?, number(table + number(section + 40, 4)? * size + 24, 8)?);
            for symbol in (from..from + long).step_by(24) {
                // One of section 0 is only looked for.
                let has = if number(symbol + 6, 2)? != 0 { Has::Shows } else { Has::Wants };
                if number(symbol + 4, 1)? >> 4 != 0 && has == what {
                    found.push(name(names + number(symbol, 4)?)?);
                }
            }
        }
        return Some(found);
    }
    let mut command = 32;
    for _ in 0..number(16, 4)? {
        if number(command, 4)? == 2 {
            let (from, count, names) = (number(command + 8, 4)?, number(command + 12, 4)?, number(command + 16, 4)?);
            for symbol in (0..count).map(|i| from + 16 * i) {
                let kind = number(symbol + 4, 1)?;
                let has = if kind & 0xe != 0 { Has::Shows } else { Has::Wants };
                if kind & 1 != 0 && has == what {
                    let name = name(names + number(symbol, 4)?)?;
                    found.push(name.strip_prefix('_').unwrap_or(&name).into());
                }
            }
        }
        command += number(command + 4, 4)?;
    }
    Some(found)
}

/// Why an object may not be linked, if it may not. One that cannot be read is no better.
fn unfit(object: &[u8]) -> Option<&'static str> {
    const UNREAD: &str = "became an object that cannot be searched for code that runs before `main`";
    let found = if object.starts_with(ELF) { in_elf(object) } else if object.starts_with(MACH_O) { in_mach_o(object) } else { None };
    found.map_or(Some(UNREAD), |all| all.first().copied())
}

/// All that is wrong with an object of ELF, or nothing if it cannot be read.
fn in_elf(object: &[u8]) -> Option<Vec<&'static str>> {
    let number = |at, bytes| number(object, at, bytes);
    let (table, size, count, names) = (number(0x28, 8)?, number(0x3a, 2)?, number(0x3c, 2)?, number(0x3e, 2)?);
    let names = number(table + names * size + 24, 8)?;
    if count == 0 {
        return None;
    }
    let mut found = Vec::new();
    for section in (0..count).map(|i| table + i * size) {
        let (name, of, from, long) = (names + number(section, 4)?, number(section + 4, 4)?, number(section + 24, 8)?, number(section + 32, 8)?);
        found.extend(BARRED_TYPES.iter().filter(|t| t.0 == of).map(|t| t.1));
        found.extend(BARRED_NAMES.iter().filter(|n| object.get(name as usize..).is_some_and(|o| o.starts_with(n.0.as_bytes()))).map(|n| n.1));
        for symbol in (from..from + if of == SYMBOLS { long } else { 0 }).step_by(24) {
            found.extend((number(symbol + 4, 1)? & 0xf == FOUND_BY_CODE).then_some(RUNS));
        }
    }
    Some(found)
}

/// The same for Mach-O.
fn in_mach_o(object: &[u8]) -> Option<Vec<&'static str>> {
    let number = |at, bytes| number(object, at, bytes);
    let (mut found, mut command) = (Vec::new(), 32);
    for _ in 0..number(16, 4)? {
        let kind = number(command, 4)?;
        found.extend((kind == OPTIONS).then_some(TELLS));
        if kind == 0x19 {
            for section in (0..number(command + 64, 4)?).map(|i| command + 72 + 80 * i) {
                found.extend(EARLY_KINDS.contains(&(number(section + 64, 4)? & 0xff)).then_some(RUNS));
            }
        }
        command += number(command + 4, 4)?;
    }
    Some(found)
}
