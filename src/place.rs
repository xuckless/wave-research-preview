//! Where a user's own things are kept, which can all be fetched or made again.

use std::env::var_os;
use std::path::PathBuf;

/// The folder of `wave` for this user. Nobody has made it yet.
pub fn cache() -> Result<PathBuf, String> {
    let set = |name: &str| var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(own) = set("WAVE_CACHE") {
        return if own.is_absolute() { Ok(own) } else { Err(format!("`WAVE_CACHE` is `{}`, and has to be a whole path from `/` on", own.display())) };
    }
    let home = || set("HOME").filter(|h| h.is_absolute());
    let folder = if cfg!(target_os = "macos") {
        home().map(|h| h.join("Library/Caches"))
    } else if cfg!(windows) {
        set("LocalAppData")
    } else {
        // What is no whole path does not count, says the specification of these variables.
        set("XDG_CACHE_HOME").filter(|x| x.is_absolute()).or_else(|| home().map(|h| h.join(".cache")))
    };
    folder.map(|f| f.join("wave")).ok_or("nothing says where the folder of this user is; set `WAVE_CACHE` to one for `wave`".into())
}
