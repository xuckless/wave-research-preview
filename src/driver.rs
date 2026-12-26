//! The driver under sockets: libratev, which `vendor/libratev/ORIGIN` describes. Only a program that waits for something
//! outside of it has the driver. It stays apart from the program's own C, since both use short names.

use crate::cache::{self, From, Unit};
use crate::crew::Turn;
use std::io::Write;
use std::process::Child;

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

/// Compiles it in the empty folder `dir`, and gives the objects, or nothing if Clang refused it.
pub fn compile(dir: &str, flags: &[&str]) -> std::io::Result<Option<Vec<String>>> {
    FILES.iter().try_for_each(|(name, text)| std::fs::write(format!("{dir}/{name}"), text))?;
    let flags = [&["-x", "c", "-", "-std=gnu11", "-O3", "-w"], flags].concat();
    let beside: String = FILES.iter().filter(|f| f.0.ends_with(".h")).map(|f| f.1).collect();
    let unit = |part: &&str| {
        let (_, text) = FILES.iter().find(|f| f.0.strip_suffix(".c") == Some(part)).expect("a part has a file");
        Unit { name: part.to_string(), text: text.as_bytes().into(), from: From::Wave(beside.clone()), flags: flags.iter().map(|f| f.to_string()).collect() }
    };
    Ok(cache::objects(dir, &PARTS.iter().map(unit).collect::<Vec<_>>())?.ok())
}

/// Waits for a tool, tells what it said as it said it, and gives that if it failed.
pub fn failed(tool: Child) -> std::io::Result<Option<String>> {
    let done = tool.wait_with_output()?;
    if !done.stderr.is_empty() {
        Turn::to_print();
        std::io::stderr().write_all(&done.stderr)?;
    }
    Ok((!done.status.success()).then(|| String::from_utf8_lossy(&done.stderr).into_owned()))
}
