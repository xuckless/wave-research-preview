//! Opens files as `runtime.h` does, which says why it is done in this way: at a path, and below a folder. Rust's own
//! library opens by whole paths only, so the C functions that open inside an open folder are declared here.

use super::net::{POLLIN, Polled, poll};
use super::proc::{F_SETFL, fcntl};
use std::ffi::{CString, OsString, c_char, c_int};
use std::fs::{File, OpenOptions};
use std::io::{Error, ErrorKind, Result, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

unsafe extern "C" {
    fn openat(dir: c_int, name: *const c_char, flags: c_int, ...) -> c_int;
    fn readlinkat(dir: c_int, name: *const c_char, to: *mut c_char, size: usize) -> isize;
}

/// The numbers of `fcntl.h` and `errno.h` that differ between systems.
struct System {
    nonblock: c_int,
    noctty: c_int,
    cloexec: c_int,
    directory: c_int,
    nofollow: c_int,
    eloop: c_int,
    eopnotsupp: c_int,
}

#[cfg(target_os = "macos")]
const SYSTEM: System = System { nonblock: 0x4, noctty: 0x2_0000, cloexec: 0x100_0000, directory: 0x10_0000, nofollow: 0x100, eloop: 62, eopnotsupp: 102 };
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const SYSTEM: System = System { nonblock: 0o4000, noctty: 0o400, cloexec: 0o200_0000, directory: 0o4_0000, nofollow: 0o10_0000, eloop: 40, eopnotsupp: 95 };
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SYSTEM: System = System { nonblock: 0o4000, noctty: 0o400, cloexec: 0o200_0000, directory: 0o20_0000, nofollow: 0o40_0000, eloop: 40, eopnotsupp: 95 };

const ENXIO: c_int = 6;
const F_GETFL: c_int = 3;

/// Whether each part of `name` names something directly inside the folder it is looked up in.
pub fn goes_down(name: &[u8]) -> bool {
    !name.split(|b| *b == b'/').any(|part| [&b""[..], b".", b".."].contains(&part))
}

/// The name that a program sees, as `name_shown` in `runtime.h` writes it.
pub fn shown(bytes: &[u8]) -> String {
    bytes.utf8_chunks().map(|c| c.valid().to_string() + &c.invalid().iter().map(|b| format!("\0{b:02x}")).collect::<String>()).collect()
}

/// The bytes of a path that a program gives, if `shown` writes them in the same way.
pub fn bytes(path: &str) -> Option<Vec<u8>> {
    let mut parts = path.split('\0');
    let mut out = parts.next()?.as_bytes().to_vec();
    for part in parts {
        out.push(u8::from_str_radix(part.get(..2)?, 16).ok()?);
        out.extend_from_slice(&part.as_bytes()[2..]);
    }
    (shown(&out) == path).then_some(out)
}

pub fn path(path: &str) -> Result<PathBuf> {
    Ok(PathBuf::from(OsString::from_vec(bytes(path).ok_or(ErrorKind::InvalidInput)?)))
}

/// Without the slashes at the end, or systems disagree whether a link there is followed.
pub fn unslashed(path: &str) -> &str {
    let bare = path.trim_end_matches('/');
    if bare.is_empty() { &path[..path.len().min(1)] } else { bare }
}

/// Why nothing but a folder can be at a path that ends in `/`, `.` or `..`. Systems have different numbers for it.
fn nowhere(path: &Path) -> Error {
    match path.symlink_metadata() {
        Ok(own) => if own.is_dir() { ErrorKind::IsADirectory } else { ErrorKind::NotADirectory }.into(),
        Err(why) => why,
    }
}

/// Opens a new file in the folder of `path`, under a name that nobody else has.
fn beside(path: &Path) -> Result<(File, PathBuf)> {
    static MADE: AtomicU32 = AtomicU32::new(0);
    loop {
        let own = path.with_file_name(format!(".wave-{}-{}", std::process::id(), MADE.fetch_add(1, Ordering::Relaxed)));
        match OpenOptions::new().write(true).create_new(true).open(&own) {
            // Another program may have had this number, and left it there when it was killed.
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            opened => return opened.map(|file| (file, own)),
        }
    }
}

/// Written beside the target and renamed, so nobody ever sees half a file.
pub fn write(path: &Path, bytes: &[u8]) -> Result<()> {
    let last = path.as_os_str().as_encoded_bytes().rsplit(|b| *b == b'/').next().unwrap();
    if !goes_down(last) {
        return Err(nowhere(path));
    }
    let (mut file, own) = beside(path)?;
    let done = file.write_all(bytes).and_then(|()| std::fs::rename(&own, path));
    if done.is_err() {
        let _ = std::fs::remove_file(&own);
    }
    done
}

/// Opens without waiting for a pipe's writer, but until a lease on a file is given back, as `file_at` in `runtime.h` does.
fn patiently(open: impl Fn() -> Result<File>) -> Result<File> {
    loop {
        match open() {
            Err(e) if e.kind() == ErrorKind::WouldBlock => std::thread::sleep(Duration::from_millis(1)),
            done => return done,
        }
    }
}

/// The file at `path`. A pipe is waited for only when it is open, as `file_until_ready` in `runtime.h` does and says why.
pub fn open_whole(path: PathBuf) -> Result<File> {
    let file = patiently(|| OpenOptions::new().read(true).custom_flags(SYSTEM.nonblock).open(&path))?;
    if !file.metadata()?.is_file() {
        let mut one = Polled { fd: file.as_raw_fd(), events: POLLIN, revents: 0 };
        // SAFETY: the descriptor is open, and `poll` gets the one row that is named.
        unsafe {
            let flags = fcntl(one.fd, F_GETFL);
            if flags & SYSTEM.nonblock != 0 {
                fcntl(one.fd, F_SETFL, flags & !SYSTEM.nonblock);
            }
            while poll(&mut one, 1, -1) < 0 && Error::last_os_error().kind() == ErrorKind::Interrupted {}
        }
    }
    Ok(file)
}

/// The file `name`, which `goes_down`, below `root`.
pub fn open(root: &Path, name: &[u8]) -> Result<File> {
    let flags = SYSTEM.nonblock | SYSTEM.noctty | SYSTEM.cloexec;
    let mut at = OpenOptions::new().read(true).custom_flags(flags | SYSTEM.directory).open(root)?;
    let mut parts = name.split(|b| *b == b'/').peekable();
    while let Some(part) = parts.next() {
        let directory = if parts.peek().is_some() { SYSTEM.directory } else { 0 };
        at = patiently(|| inside(&at, part, flags | SYSTEM.nofollow | directory))?;
    }
    if !at.metadata()?.is_file() {
        return Err(ErrorKind::PermissionDenied.into());
    }
    Ok(at)
}

fn inside(dir: &File, part: &[u8], flags: c_int) -> Result<File> {
    let part = CString::new(part)?;
    // SAFETY: `dir` is open, `part` ends in a zero, and nobody else has the new descriptor. Only O_CREAT takes a mode.
    let fd = unsafe { openat(dir.as_raw_fd(), part.as_ptr(), flags) };
    if fd >= 0 {
        return Ok(unsafe { File::from_raw_fd(fd) });
    }
    let why = Error::last_os_error();
    let mut to: c_char = 0;
    // SAFETY: at most one byte is written, and there is room for one.
    let link = unsafe { readlinkat(dir.as_raw_fd(), part.as_ptr(), &mut to, 1) } >= 0;
    let refused = link || why.raw_os_error().is_some_and(|n| [SYSTEM.eloop, SYSTEM.eopnotsupp, ENXIO].contains(&n));
    Err(if refused { ErrorKind::PermissionDenied.into() } else { why })
}
