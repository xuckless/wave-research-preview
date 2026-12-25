//! The driver under sockets: libratev, which `vendor/libratev/ORIGIN` describes. Only a program that waits for something
//! outside of it has the driver. It stays apart from the program's own C, since both use short names.

use std::process::Command;

/// What a program sees of it.
pub const HEADER: &str = include_str!("../vendor/libratev/ratev.h");

const FILES: &[(&str, &str)] = &[
    ("ratev.h", HEADER),
    ("common.h", include_str!("../vendor/libratev/common.h")),
    ("closes.h", include_str!("../vendor/libratev/closes.h")),
    ("common.c", include_str!("../vendor/libratev/common.c")),
    ("socket.c", include_str!("../vendor/libratev/socket.c")),
    ("posix.c", include_str!("../vendor/libratev/posix.c")),
    ("version.c", include_str!("../vendor/libratev/version.c")),
    ("kqueue.c", include_str!("../vendor/libratev/kqueue.c")),
    ("epoll.c", include_str!("../vendor/libratev/epoll.c")),
    ("uring.c", include_str!("../vendor/libratev/uring.c")),
];

/// What this system needs of it. They do not fit into one file of C: two of them use the same names on Linux.
const PARTS: &[&str] = if cfg!(target_os = "linux") { &["common", "socket", "posix", "version", "epoll", "uring"] } else { &["common", "socket", "posix", "version", "kqueue"] };

/// Compiles it in the empty folder `dir`, and gives the objects, or nothing if Clang refused it.
pub fn compile(dir: &str, flags: &[&str]) -> std::io::Result<Option<Vec<String>>> {
    FILES.iter().try_for_each(|(name, text)| std::fs::write(format!("{dir}/{name}"), text))?;
    let sources = PARTS.iter().map(|p| format!("{p}.c"));
    let done = Command::new("clang").current_dir(dir).args(["-std=gnu11", "-O3", "-w", "-c"]).args(flags).args(sources).status()?;
    Ok(done.success().then(|| PARTS.iter().map(|p| format!("{dir}/{p}.o")).collect()))
}
