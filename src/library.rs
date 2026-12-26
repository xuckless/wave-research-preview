//! Makes a static and a shared library of the C that `emit` wrote for the exports of a program.
//!
//! All of it becomes one object first, in which only the exports are still seen, so that two libraries written in Wave can
//! be in one process, each with a runtime of its own.

use crate::driver;
use std::io::{Error, Result};
use std::path::Path;
use std::process::{Command, Stdio};

/// Code for any place, which shows nothing that does not ask for it. A variable that is `common` is seen in spite of it.
pub const HIDDEN: &[&str] = &["-fPIC", "-fvisibility=hidden", "-fno-common"];

/// The tools that can do each step, of which the first that is there does it.
const ARCHIVERS: &[&str] = if cfg!(target_os = "macos") { &["ar"] } else { &["llvm-ar", "ar"] };
/// Without the time of day and the user in it, an archive is the same every time. Apple's takes that from `ZERO_AR_DATE`.
const ARCHIVE: &str = if cfg!(target_os = "macos") { "rcs" } else { "rcsD" };
/// Apple's linker does it when it makes one object of several.
const LOCALIZERS: &[&str] = if cfg!(target_os = "macos") { &[] } else { &["llvm-objcopy", "objcopy"] };

/// How the shared library ends, and what its linker is told: what others call it, that it has to find all it calls, and that
/// it stays for good. It has threads, and has to be told when one of the program ends. The sanitizers of Linux are in the
/// program alone, so with them it cannot find all.
const SHARED: &str = if cfg!(target_os = "macos") { "dylib" } else { "so" };
fn linking(file: &str, sanitized: bool) -> Vec<String> {
    let args: &[&str] = if cfg!(target_os = "macos") { &["-dynamiclib", "-install_name", "@rpath/$"] } else { &["-shared", "-Wl,-soname,$", "-Wl,-z,nodelete", "-lm"] };
    let whole = (cfg!(target_os = "linux") && !sanitized).then_some("-Wl,-z,defs");
    args.iter().copied().chain(whole).map(|a| a.replace('$', file)).collect()
}

/// The name that `out` gives the library, if every name in C can begin with it.
pub fn name(out: &str) -> Option<&str> {
    let name = Path::new(out).file_name()?.to_str()?;
    let word = name.starts_with(|c: char| c.is_ascii_lowercase()) && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    word.then_some(name)
}

/// Runs the first of `tools` that this system has. Gives what it said if it failed.
fn first_of(tools: &[&str], args: &[&str]) -> Result<Option<String>> {
    for tool in tools {
        match Command::new(tool).args(args).env("ZERO_AR_DATE", "1").stderr(Stdio::piped()).spawn() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            started => return driver::failed(started?),
        }
    }
    Err(Error::other(format!("there is no {} on this system, which a library needs", tools.join(" and no "))))
}

const JOIN: &[&str] = &["-r", "-nostdlib"];
/// Apple's linker would else keep to itself what is hidden, from the program too.
const HIDDEN_STAY: &[&str] = if cfg!(target_os = "macos") { &["-Wl,-keep_private_externs"] } else { &[] };

/// Makes one object of several, with all their names. Gives what the linker said if it failed.
pub fn joined(objects: &[String], whole: &str) -> Result<Option<String>> {
    first_of(&["clang"], &[JOIN, HIDDEN_STAY, &["-o", whole], &objects.iter().map(String::as_str).collect::<Vec<_>>()].concat())
}

/// What goes into a library.
pub struct Parts<'a> {
    /// The object of the program's own C, and all others.
    pub objects: &'a [String],
    /// What C is to see of it. All else that has a name is only for the inside.
    pub seen: &'a [String],
    /// What the linker is told of a library of the system.
    pub system: &'a [&'a str],
}

/// Writes `libNAME.a` and the shared library beside each other, through the folder `dir`. `flags` are those for all code.
/// Gives what a tool said if one failed.
pub fn build(parts: &Parts, dir: &str, out: &str, name: &str, flags: &[&str], sanitized: bool) -> Result<Option<String>> {
    let (whole, list) = (format!("{dir}/{name}.o"), format!("{dir}/seen"));
    let mac = cfg!(target_os = "macos");
    std::fs::write(&list, parts.seen.iter().map(|n| format!("{}{n}\n", if mac { "_" } else { "" })).collect::<String>())?;
    let only = format!("-Wl,-exported_symbols_list,{list}");
    let all: Vec<&str> = parts.objects.iter().map(String::as_str).chain(mac.then_some(only.as_str())).collect();
    // Apple's linker leaves what helps to debug in the objects, which are gone soon, and notes only where they were.
    let without: &[&str] = if mac { &["-Wl,-S"] } else { &[] };
    // Without the flags, or Clang would put the sanitizers themselves inside.
    if let Some(said) = first_of(&["clang"], &[JOIN, &["-o", &whole], without, &all[..]].concat())? {
        return Ok(Some(said));
    }
    if !LOCALIZERS.is_empty() && let Some(said) = first_of(LOCALIZERS, &[&format!("--keep-global-symbols={list}"), &whole])? {
        return Ok(Some(said));
    }
    let (archive, file) = (format!("lib{name}.a"), format!("lib{name}.{SHARED}"));
    let (made, shared) = (format!("{dir}/{archive}"), format!("{dir}/{file}"));
    let mut link = linking(&file, sanitized);
    if cfg!(target_os = "linux") {
        // GNU's linker also shows where the sections of ours begin and end, although they are hidden.
        let versions = format!("{dir}/versions");
        std::fs::write(&versions, format!("{{ global: {} local: *; }};\n", parts.seen.iter().map(|n| format!("{n};")).collect::<String>()))?;
        link.push(format!("-Wl,--version-script={versions}"));
    }
    let link: Vec<&str> = link.iter().map(String::as_str).collect();
    for (tools, args) in [(ARCHIVERS, vec![ARCHIVE, &made, &whole]), (&["clang"], [flags, &["-o", &shared, &whole], parts.system, &link].concat())] {
        if let Some(said) = first_of(tools, &args)? {
            return Ok(Some(said));
        }
    }
    // Whoever has the old ones open keeps them.
    let beside = Path::new(out).with_file_name("");
    std::fs::rename(made, beside.join(archive))?;
    std::fs::rename(shared, beside.join(file))?;
    Ok(None)
}
