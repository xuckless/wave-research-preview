//! The C files that `wave.toml` lists: compiled by the Clang that compiles the program, and looked at before they are linked.

use crate::CLANG;
use crate::diag::Diag;
use crate::driver;
use crate::settings::{C, Refused};
use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

/// Compiles the C of every package in the empty folder `dir`, and gives the objects.
pub fn all(c: &[&C], dir: &str, flags: &[&str], checks: &[&str]) -> std::io::Result<Result<Vec<String>, Refused>> {
    let mut objects: Vec<String> = Vec::new();
    let mut taken: HashMap<String, &C> = HashMap::new();
    for (i, c) in c.iter().enumerate().filter(|(_, c)| !c.sources.is_empty()) {
        let own = format!("{dir}/{i}");
        std::fs::create_dir(&own)?;
        let made = match compile(c, &own, flags, checks)? {
            Ok(made) => made,
            Err(refused) => return Ok(Err(refused)),
        };
        // Sanitizers bring names of their own on some systems, the same into every object.
        let plain = (0..c.sources.len()).map(|k| std::fs::read(format!("{own}/{k}.plain"))).collect::<std::io::Result<Vec<_>>>()?;
        for name in plain.iter().filter_map(|o| shown(o)).flatten() {
            // Twice in one package, the linker says it.
            if let Some(other) = taken.insert(name.clone(), c).filter(|other| !std::ptr::eq(*other, *c)) {
                return Ok(Err(c.refused(Diag::new("E0810", c.at, format!("the C of `{}` and that of `{}` both have something called `{name}`, and C has a single space of names", c.library, other.library)))));
            }
        }
        objects.extend(made);
    }
    Ok(Ok(objects))
}

/// Compiles them in the empty folder `dir`, and gives the objects.
fn compile(c: &C, dir: &str, flags: &[&str], checks: &[&str]) -> std::io::Result<Result<Vec<String>, Refused>> {
    let dir = Path::new(dir).canonicalize()?;
    let named = |i: usize, end: &str| dir.join(format!("{i}.{end}")).display().to_string();
    let one = |i: usize, checks: &[&str], end: &str| {
        let mut clang = Command::new("clang");
        // Text that `clang` reads from the input comes with `CLANG`, and here it reads a file.
        clang.current_dir(&c.folder).args(CLANG.iter().filter(|a| !["-", "-lm"].contains(a))).args(flags).args(checks);
        clang.args(["-iquote", ".", "-c", "-MMD", "-MF", &named(i, "d"), "-o", &named(i, end)]).arg(format!("./{}", c.sources[i].0));
        clang
    };
    let all = 0..c.sources.len();
    let refused = |i: usize, why: String| Ok(Err(c.refused(Diag::new("E0810", c.sources[i].1, format!("`{}` {why}", c.sources[i].0)))));
    // What sanitizers put into an object runs early too, so the one without them is looked at.
    if let Some(i) = driver::refused(all.clone().map(|i| one(i, &[], "plain")).collect())? {
        return refused(i, "is refused by Clang, for what it says above".into());
    }
    for i in all.clone() {
        if let Some(file) = outside(&c.folder, &std::fs::read_to_string(named(i, "d"))?) {
            return refused(i, format!("includes `{file}`, which is outside of the folder of `wave.toml`"));
        }
        if let Some(what) = early(&std::fs::read(named(i, "plain"))?) {
            return refused(i, what.into());
        }
    }
    let end = if checks.is_empty() { "plain" } else { "o" };
    if !checks.is_empty() && let Some(i) = driver::refused(all.clone().map(|i| one(i, checks, end)).collect())? {
        return refused(i, "is refused by Clang with its sanitizers, for what it says above".into());
    }
    Ok(Ok(all.map(|i| named(i, end)).collect()))
}

/// What Clang from Apple reads by itself, and names with what the C asked for.
const SDK: &str = "/SDKSettings.json";

/// The first file outside of `folder` in what Clang says that an object was made of. The headers of the system are not in there.
pub fn outside(folder: &Path, made_of: &str) -> Option<String> {
    let files = made_of.split_once(": ")?.1.replace("\\\n", " ").replace("\\ ", "\0");
    let mut files = files.split_whitespace().map(|f| f.replace('\0', " "));
    files.find(|f| !f.ends_with(SDK) && !folder.join(f).canonicalize().is_ok_and(|f| f.starts_with(folder)))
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
/// Sections of ELF by their type, and by how their name starts, whose content runs before `main`.
const EARLY_TYPES: &[u64] = &[14, 16];
const EARLY_NAMES: &[&str] = &[".init", ".preinit_array", ".ctors"];
/// The same for Mach-O, by what the lowest byte of its flags says: pointers, those of a thread, and offsets.
const EARLY_KINDS: &[u64] = &[0x9, 0x15, 0x16];
const SYMBOLS: u64 = 2;
/// A symbol whose value is found by running a function.
const FOUND_BY_CODE: u64 = 10;

/// The number of `bytes` bytes that begins at `at`.
fn number(object: &[u8], at: u64, bytes: u64) -> Option<u64> {
    let part = object.get(usize::try_from(at).ok()?..usize::try_from(at.checked_add(bytes)?).ok()?)?;
    Some(part.iter().rev().fold(0, |n, b| n << 8 | u64::from(*b)))
}

/// The source of `c` that uses `name` of C without having it, by the objects that `all` left in `dir`.
pub fn user<'a>(c: &[&'a C], dir: &str, name: &str) -> Option<(&'a C, usize)> {
    let uses = |i: usize, k: usize| std::fs::read(format!("{dir}/{i}/{k}.plain")).ok().and_then(|o| named(&o, Has::Wants)).is_some_and(|all| all.iter().any(|n| n == name));
    c.iter().enumerate().flat_map(|(i, c)| (0..c.sources.len()).map(move |k| (i, *c, k))).find(|&(i, _, k)| uses(i, k)).map(|(_, c, k)| (c, k))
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

/// What in an object would run before `main`, if something does. One that cannot be read is no better.
fn early(object: &[u8]) -> Option<&'static str> {
    const RUNS: &str = "would run code before `main`, and nothing may do that by being linked";
    let number = |at, bytes| number(object, at, bytes);
    let in_elf = || {
        let (table, size, count, names) = (number(0x28, 8)?, number(0x3a, 2)?, number(0x3c, 2)?, number(0x3e, 2)?);
        let names = number(table + names * size + 24, 8)?;
        let mut found = count == 0;
        for section in (0..count).map(|i| table + i * size) {
            let (name, of, from, long) = (names + number(section, 4)?, number(section + 4, 4)?, number(section + 24, 8)?, number(section + 32, 8)?);
            found |= EARLY_TYPES.contains(&of) || EARLY_NAMES.iter().any(|n| object.get(name as usize..).is_some_and(|o| o.starts_with(n.as_bytes())));
            for symbol in (from..from + if of == SYMBOLS { long } else { 0 }).step_by(24) {
                found |= number(symbol + 4, 1)? & 0xf == FOUND_BY_CODE;
            }
        }
        Some(found)
    };
    let in_mach_o = || {
        let (mut found, mut command) = (false, 32);
        for _ in 0..number(16, 4)? {
            if number(command, 4)? == 0x19 {
                for section in (0..number(command + 64, 4)?).map(|i| command + 72 + 80 * i) {
                    found |= EARLY_KINDS.contains(&(number(section + 64, 4)? & 0xff));
                }
            }
            command += number(command + 4, 4)?;
        }
        Some(found)
    };
    let found = if object.starts_with(ELF) { in_elf() } else if object.starts_with(MACH_O) { in_mach_o() } else { None };
    match found {
        Some(false) => None,
        Some(true) => Some(RUNS),
        None => Some("became an object that cannot be searched for code that runs before `main`"),
    }
}
