//! What needs more of the system than Windows has here. Each is refused by name, with `E0001`, when it is asked for, so
//! nothing half works. All else is the same on every system.

use crate::types::covers;

/// Commands that compile, or that were never tried there.
const COMMANDS: &[&str] = &["build", "ci", "add", "remove", "update", "outdated", "vendor", "accept", "publish"];
/// What `run` would need of the system. A test has all of them in memory.
const EFFECTS: &[&str] = &["io.fs", "io.net", "io.proc"];

fn refusal(what: &str) -> Option<String> {
    cfg!(windows).then(|| format!("E0001 not in 0.3: {what} on Windows"))
}

pub fn command(word: &str) -> Option<String> {
    refusal(&format!("`wave {word}`")).filter(|_| COMMANDS.contains(&word))
}

/// Whether a program whose `main` needs these can be run. A wider effect, such as `io`, holds what is missing.
pub fn run(needs: &[String]) -> Option<String> {
    let need = needs.iter().find(|n| EFFECTS.iter().any(|e| covers(e, n) || covers(n, e)))?;
    refusal(&format!("`wave run` of a program that needs `{need}`"))
}

/// The part of `facts` that asks Clang.
pub fn measuring() -> Option<String> {
    refusal("the stack, the frames and the loops of a function")
}
