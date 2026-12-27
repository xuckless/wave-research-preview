//! All that the interpreter asks of Linux and macOS that Rust's own library does not give: waiting on descriptors, pipes,
//! signals, children and files. `os_windows.rs` is the same for Windows.

use super::files::{EEXIST, EISDIR, no};
use std::ffi::{CString, OsStr, c_char, c_int, c_short, c_ulong, c_void};
use std::fs::{File, Metadata, OpenOptions, Permissions};
use std::io::{Error, ErrorKind, Result, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt, fchown};
use std::os::unix::net::UnixStream;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

unsafe extern "C" {
    fn poll(all: *mut Polled, count: Count, milliseconds: c_int) -> c_int;
    fn kill(pid: c_int, signal: c_int) -> c_int;
    pub fn signal(which: c_int, how: usize) -> usize;
    fn waitid(kind: c_int, id: c_int, info: *mut [u64; 32], options: c_int) -> c_int;
    fn fcntl(fd: c_int, what: c_int, ...) -> c_int;
    fn ioctl(fd: c_int, what: c_ulong, ...) -> c_int;
    fn access(path: *const c_char, how: c_int) -> c_int;
    fn write(fd: c_int, from: *const c_void, count: usize) -> isize;
    fn openat(dir: c_int, name: *const c_char, flags: c_int, ...) -> c_int;
    fn readlinkat(dir: c_int, name: *const c_char, to: *mut c_char, size: usize) -> isize;
}

// ---- waiting

pub type Fd = c_int;

#[repr(C)]
pub struct Polled {
    pub fd: Fd,
    pub events: c_short,
    pub revents: c_short,
}
pub const POLLIN: c_short = 1;
pub const POLLOUT: c_short = 4;

#[cfg(target_os = "macos")]
type Count = std::ffi::c_uint;
#[cfg(not(target_os = "macos"))]
type Count = std::ffi::c_ulong;

pub fn fd(of: &impl AsRawFd) -> Fd {
    of.as_raw_fd()
}

/// Until one of `all` has what it is asked for, or for as long as `patience` says.
pub fn wait(all: &mut [Polled], patience: Option<Duration>) {
    // Rounded up, so that a timer is due afterwards.
    let time = patience.map_or(-1, |p| p.as_nanos().div_ceil(1_000_000).min(i32::MAX as u128) as c_int);
    // SAFETY: `all` has as many rows as are named, and whoever made them holds what they name open.
    unsafe { poll(all.as_mut_ptr(), all.len() as Count, time) };
}

// ---- pipes and signals

const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = if cfg!(target_os = "macos") { 4 } else { 0o4000 };

/// The end of a pair that is waited on, and the one whose closing it hears.
pub type Ear = UnixStream;
pub type Mouth = UnixStream;

/// A pair whose ear never blocks.
pub fn pair() -> Result<(Ear, Mouth)> {
    let (ear, mouth) = UnixStream::pair()?;
    ear.set_nonblocking(true)?;
    Ok((ear, mouth))
}

pub fn nonblocking(of: &impl AsRawFd) {
    // SAFETY: it is open, and this only sets a flag of it.
    unsafe { fcntl(of.as_raw_fd(), F_SETFL, O_NONBLOCK) };
}

pub fn kept_from_children(fd: Fd) {
    // SAFETY: a descriptor that was closed since only gives an error.
    unsafe { fcntl(fd, F_SETFD, FD_CLOEXEC) };
}

/// Writes one byte. A handler of a signal may call it.
pub fn tell(fd: Fd) {
    // SAFETY: one byte is there.
    unsafe { write(fd, c"".as_ptr().cast(), 1) };
}

pub fn raise_own(which: c_int) {
    // SAFETY: this is our own process.
    unsafe { kill(std::process::id() as c_int, which) };
}

// ---- children

const SIGKILL: c_int = 9;
const SIGCHLD: c_int = if cfg!(target_os = "macos") { 20 } else { 17 };
const SIG_DFL: usize = 0;
const P_PID: c_int = 1;
/// To wait for the end of a child, and to leave it uncollected.
const WEXITED: c_int = 4;
const WNOWAIT: c_int = if cfg!(target_os = "macos") { 0x20 } else { 0x0100_0000 };
/// How many bytes are in a pipe.
const FIONREAD: c_ulong = if cfg!(target_os = "macos") { 0x4004_667f } else { 0x541b };

/// Ends a child that nobody has collected, so that its number is still its own.
pub fn end_now(pid: c_int) {
    // SAFETY: as said above.
    unsafe { kill(pid, SIGKILL) };
}

/// Returns once the child has ended, and leaves it to be collected.
pub fn until_ended(pid: c_int) {
    // SAFETY: there is room for more than any system's `siginfo_t`. Nobody else collects this child before.
    while unsafe { waitid(P_PID, pid, &mut [0; 32], WEXITED | WNOWAIT) } < 0 && Error::last_os_error().kind() == ErrorKind::Interrupted {}
}

/// One end of a child's pipes, which never blocks.
pub fn piped(end: impl Into<OwnedFd>) -> File {
    let end = File::from(end.into());
    nonblocking(&end);
    end
}

/// How many bytes wait in a pipe.
pub fn waiting(pipe: &File) -> usize {
    let mut left: c_int = 0;
    // SAFETY: it writes one `int`.
    unsafe { ioctl(pipe.as_raw_fd(), FIONREAD, &mut left) };
    left as usize
}

/// The name that the child is given as its own.
pub fn named(command: &mut Command, name: &str) {
    command.arg0(name);
}

/// The signal that ended it.
pub fn signalled(status: ExitStatus) -> Option<i32> {
    status.signal()
}

pub fn may_run(path: &Path) -> bool {
    let path = CString::new(path.as_os_str().as_bytes()).expect("a name with a zero byte is refused before");
    // SAFETY: it ends with a zero byte. 1 asks whether it may be run.
    unsafe { access(path.as_ptr(), 1) == 0 }
}

/// What whoever started `wave` left open for it is not for its children, and how a child ends must not be ignored.
pub fn only_ours() {
    let open: Vec<std::ffi::OsString> = std::fs::read_dir("/dev/fd").map(|all| all.flatten().map(|e| e.file_name()).collect()).unwrap_or_default();
    // Rust sets this flag on all of its own.
    open.iter().filter_map(|n| n.to_str()?.parse().ok()).filter(|fd| *fd > 2).for_each(kept_from_children);
    // SAFETY: nothing in here handles that signal.
    unsafe { signal(SIGCHLD, SIG_DFL) };
}

// ---- files

/// The error that the system would give with this number of `errno.h`.
pub fn error(number: i32) -> Error {
    Error::from_raw_os_error(number)
}

pub fn number(e: &Error) -> Option<i32> {
    e.raw_os_error()
}

/// The path that these bytes name.
pub fn path(bytes: &[u8]) -> Result<PathBuf> {
    Ok(PathBuf::from(OsStr::from_bytes(bytes)))
}

pub fn read_at(file: &File, to: &mut [u8], at: u64) -> Result<usize> {
    file.read_at(to, at)
}

/// When it was changed, in nanoseconds since 1970.
pub fn changed(of: &Metadata) -> i128 {
    i128::from(of.mtime()) * 1_000_000_000 + i128::from(of.mtime_nsec())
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

/// Opens without waiting for a pipe's writer, but until a lease on a file is given back, as `file_at` in `runtime.h` does.
fn patiently(open: impl Fn() -> Result<File>) -> Result<File> {
    loop {
        match open() {
            Err(e) if e.kind() == ErrorKind::WouldBlock => std::thread::sleep(Duration::from_millis(1)),
            done => return done,
        }
    }
}

/// Opens what a path leads to without waiting for anything, also where that became a pipe since somebody looked.
pub fn open_at_once(path: &Path) -> Result<File> {
    patiently(|| OpenOptions::new().read(true).custom_flags(SYSTEM.nonblock).open(path))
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

/// The file `name`, which `under::goes_down`, below `root`.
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

/// Written beside the target and renamed, so nobody ever sees half a file. Until then only its owner may read it.
pub fn put(path: PathBuf, bytes: &[u8]) -> Result<()> {
    let old = std::fs::symlink_metadata(&path).ok();
    if old.as_ref().is_some_and(|old| old.is_dir()) {
        return no(EISDIR);
    }
    let (mut file, own) = beside(&path, 0o600)?;
    let done = file
        .write_all(bytes)
        .and_then(|()| mode(&path, &file, old))
        .and_then(|mode| file.set_permissions(Permissions::from_mode(mode)))
        .and_then(|()| std::fs::rename(&own, &path));
    if done.is_err() {
        let _ = std::fs::remove_file(&own);
    }
    done
}

/// Who may do what with the new file: as with the old one, or as with any new file of this program if there was none. The
/// system tells the latter only by making one, since asking for the mask changes it for all threads.
fn mode(path: &Path, file: &File, old: Option<Metadata>) -> Result<u32> {
    let Some(old) = old else {
        let (any, own) = beside(path, 0o666)?;
        let made = any.metadata();
        std::fs::remove_file(own)?;
        return Ok(made?.mode() & 0o777);
    };
    // Whoever may do so keeps the owner, and otherwise perhaps the group.
    let _ = fchown(file, Some(old.uid()), Some(old.gid())).or_else(|_| fchown(file, None, Some(old.gid())));
    let (own, mode) = (file.metadata()?, old.mode() & 0o777);
    if (own.uid(), own.gid()) == (old.uid(), old.gid()) {
        return Ok(mode);
    }
    // The rights of a group are for its members, who now count among all others, and the other way round.
    let both = mode & mode >> 3 & 7;
    Ok(mode & 0o700 | both << 3 | both)
}

/// Opens a new file in the folder of `path`, under a name that nobody else has.
fn beside(path: &Path, mode: u32) -> Result<(File, PathBuf)> {
    static MADE: AtomicU32 = AtomicU32::new(0);
    loop {
        let own = path.with_file_name(format!(".wave-{}-{}", std::process::id(), MADE.fetch_add(1, Ordering::Relaxed)));
        match OpenOptions::new().write(true).create_new(true).mode(mode).open(&own) {
            // Another program may have had this number, and left it there when it was killed.
            Err(e) if e.raw_os_error() == Some(EEXIST) => {}
            opened => return opened.map(|file| (file, own)),
        }
    }
}
