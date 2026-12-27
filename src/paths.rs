//! Paths as they are written and shown: the same on every system, with `/` between their parts.

use std::io::Result;
use std::path::{Path, PathBuf};

/// The text of `path`, with `/` where Windows writes `\`. Windows takes both.
pub fn slashed(path: &str) -> String {
    if cfg!(windows) { path.replace('\\', "/") } else { path.into() }
}

/// As `canonicalize`, without the `\\?\` that Windows puts in front, behind which neither `/` nor `..` means anything. That
/// of a share stays, as it cannot be written otherwise.
pub fn canonical(path: &Path) -> Result<PathBuf> {
    let found = path.canonicalize()?;
    let plain = found.to_str().filter(|_| cfg!(windows)).and_then(|f| f.strip_prefix(r"\\?\")).filter(|f| !f.starts_with("UNC\\"));
    Ok(plain.map(PathBuf::from).unwrap_or(found))
}
