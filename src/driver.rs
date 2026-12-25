//! The driver under sockets: libratev, which `vendor/libratev/ORIGIN` describes. Only a program that waits for something
//! outside of it has the driver. It stays apart from the program's own C, since both use short names.

use crate::cache::{self, Unit};
use std::io::Write;
use std::process::{Child, Command, Output, Stdio};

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
        Unit { name: part.to_string(), text: text.to_string(), beside: beside.clone(), flags: flags.iter().map(|f| f.to_string()).collect() }
    };
    cache::objects(dir, &PARTS.iter().map(unit).collect::<Vec<_>>())
}

/// Waits for a tool, tells what it said as it said it, and gives that if it failed.
pub fn failed(tool: Child) -> std::io::Result<Option<String>> {
    let done = tool.wait_with_output()?;
    std::io::stderr().write_all(&done.stderr)?;
    Ok((!done.status.success()).then(|| String::from_utf8_lossy(&done.stderr).into_owned()))
}

/// Runs each `clang`, as many at the same time as there are cores. Gives the first in the list that ends badly, whichever
/// ended first, and what it said is told.
pub fn refused(mut clangs: Vec<Command>) -> std::io::Result<Option<usize>> {
    let (mut before, cores) = (0, std::thread::available_parallelism().map_or(1, usize::from));
    for some in clangs.chunks_mut(cores) {
        let started: Vec<_> = some.iter_mut().map(|clang| clang.stderr(Stdio::piped()).spawn()).collect();
        // Every one is waited for, so that none still writes when the folder is removed.
        let ended: Vec<std::io::Result<Output>> = started.into_iter().map(|clang| clang?.wait_with_output()).collect();
        for (i, clang) in ended.into_iter().enumerate() {
            let clang = clang?;
            std::io::stderr().write_all(&clang.stderr)?;
            if !clang.status.success() {
                return Ok(Some(before + i));
            }
        }
        before += cores;
    }
    Ok(None)
}
