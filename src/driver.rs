//! The driver under sockets: libratev, which `vendor/libratev/ORIGIN` describes. Only a program that waits for something
//! outside of it has the driver. It stays apart from the program's own C, since both use short names.

use std::io::Write;
use std::process::{Command, Output, Stdio};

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

/// All of its C, for whoever must not use a name that it uses.
pub fn text() -> String {
    FILES.iter().map(|f| f.1).collect()
}

/// What this system needs of it. They do not fit into one file of C: two of them use the same names on Linux.
const PARTS: &[&str] = if cfg!(target_os = "linux") { &["common", "socket", "posix", "version", "epoll", "uring"] } else { &["common", "socket", "posix", "version", "kqueue"] };

/// Compiles it in the empty folder `dir`, and gives the objects, or nothing if Clang refused it. As many files as there are
/// cores are compiled at the same time. The first one in the list that Clang refuses is told, whichever ended first.
pub fn compile(dir: &str, flags: &[&str]) -> std::io::Result<Option<Vec<String>>> {
    FILES.iter().try_for_each(|(name, text)| std::fs::write(format!("{dir}/{name}"), text))?;
    let start = |part: &&str| Command::new("clang").current_dir(dir).args(["-std=gnu11", "-O3", "-w", "-c"]).args(flags).arg(format!("{part}.c")).stderr(Stdio::piped()).spawn();
    for some in PARTS.chunks(std::thread::available_parallelism().map_or(1, usize::from)) {
        let started: Vec<_> = some.iter().map(start).collect();
        // Every one is waited for, so that none still writes when the folder is removed.
        let ended: Vec<std::io::Result<Output>> = started.into_iter().map(|clang| clang?.wait_with_output()).collect();
        for clang in ended {
            let clang = clang?;
            std::io::stderr().write_all(&clang.stderr)?;
            if !clang.status.success() {
                return Ok(None);
            }
        }
    }
    Ok(Some(PARTS.iter().map(|p| format!("{dir}/{p}.o")).collect()))
}
