//! Makes a static and a shared library of the C that `emit` wrote for the exports of a program.
//!
//! All of it becomes one object first, in which only the exports are still seen, so that two libraries written in Wave can
//! be in one process, each with a runtime of its own.

use crate::driver;
use crate::emit::Emitted;
use std::io::{Error, Result};
use std::path::Path;
use std::process::Command;

/// Code for any place, which shows nothing that does not ask for it. A variable that is `common` is seen in spite of it.
const HIDDEN: &[&str] = &["-fPIC", "-fvisibility=hidden", "-fno-common"];

/// The tools that can do each step, of which the first that is there does it.
const ARCHIVERS: &[&str] = if cfg!(target_os = "macos") { &["ar"] } else { &["llvm-ar", "ar"] };
/// Apple's linker does it by itself when it makes one object of several.
const LOCALIZERS: &[&str] = if cfg!(target_os = "macos") { &[] } else { &["llvm-objcopy", "objcopy"] };

/// How the shared library ends, and what its linker is told: what others call it, that it may take from the program what
/// it does not have, and that it stays for good. It has threads, and has to be told when one of the program ends.
const SHARED: &str = if cfg!(target_os = "macos") { "dylib" } else { "so" };
fn linking(file: &str) -> Vec<String> {
    let args: &[&str] = if cfg!(target_os = "macos") { &["-dynamiclib", "-install_name", "@rpath/$", "-Wl,-undefined,dynamic_lookup"] } else { &["-shared", "-Wl,-soname,$", "-Wl,-z,nodelete", "-lm"] };
    args.iter().map(|a| a.replace('$', file)).collect()
}

/// The name that `out` gives the library, if every name in C can begin with it.
pub fn name(out: &str) -> Option<&str> {
    let name = Path::new(out).file_name()?.to_str()?;
    let word = name.starts_with(|c: char| c.is_ascii_lowercase()) && name.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    word.then_some(name)
}

/// Runs the first of `tools` that this system has. Clang has said by itself what it did not like.
fn first_of(tools: &[&str], args: &[&str]) -> Result<bool> {
    for tool in tools {
        // Without the time of day in it, an archive is the same every time.
        match Command::new(tool).args(args).env("ZERO_AR_DATE", "1").status() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            done => return Ok(done?.success()),
        }
    }
    Err(Error::other(format!("there is no {} on this system, which a library needs", tools.join(" and no "))))
}

/// Writes `libNAME.a` and the shared library beside each other. `compile` is given what Clang needs to make an object of
/// the program's own C, and `flags` are those for all code.
pub fn build(program: &Emitted, out: &str, name: &str, flags: &[&str], compile: impl Fn(&[&str]) -> Result<bool>) -> Result<bool> {
    let dir = format!("{out}.{}.lib", std::process::id());
    std::fs::create_dir(&dir)?;
    let done = in_folder(&dir, program, out, name, flags, compile);
    std::fs::remove_dir_all(&dir)?;
    done
}

fn in_folder(dir: &str, program: &Emitted, out: &str, name: &str, flags: &[&str], compile: impl Fn(&[&str]) -> Result<bool>) -> Result<bool> {
    let (own, whole) = (format!("{dir}/own.o"), format!("{dir}/{name}.o"));
    if !compile(&[HIDDEN, &["-c", "-o", &own]].concat())? {
        return Ok(false);
    }
    let parts = if program.driver { driver::compile(dir, &[flags, HIDDEN].concat())? } else { Some(vec![]) };
    let Some(parts) = parts else { return Ok(false) };
    let all: Vec<&str> = [own.as_str()].into_iter().chain(parts.iter().map(String::as_str)).collect();
    // Without the flags, or Clang would put the sanitizers themselves inside.
    if !first_of(&["clang"], &[&["-r", "-nostdlib", "-o", &whole], &all[..]].concat())? {
        return Ok(false);
    }
    if !LOCALIZERS.is_empty() && !first_of(LOCALIZERS, &["--localize-hidden", &whole])? {
        return Ok(false);
    }
    let (archive, file) = (format!("lib{name}.a"), format!("lib{name}.{SHARED}"));
    let (made, shared) = (format!("{dir}/{archive}"), format!("{dir}/{file}"));
    let link = linking(&file);
    let link: Vec<&str> = link.iter().map(String::as_str).collect();
    if !first_of(ARCHIVERS, &["rcs", &made, &whole])? || !first_of(&["clang"], &[flags, &["-o", &shared, &whole], &link].concat())? {
        return Ok(false);
    }
    // Whoever has the old ones open keeps them.
    let beside = Path::new(out).with_file_name("");
    std::fs::rename(made, beside.join(archive))?;
    std::fs::rename(shared, beside.join(file))?;
    Ok(true)
}
