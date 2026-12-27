//! What `os_unix.rs` is for Linux and macOS. On Windows a program that needs `io.net`, `io.proc` or `io.fs` is not run
//! (`system.rs`), and tests have their network, children and files in memory. So only waiting for a time and the errors of
//! the disk in memory ever happen here; nothing else can be reached.

use std::ffi::{c_int, c_short};
use std::fs::{File, Metadata};
use std::io::{Error, ErrorKind, PipeReader, PipeWriter, Result};
use std::os::windows::io::OwnedHandle;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::time::Duration;

fn never() -> ! {
    unreachable!("`run` refuses a program that needs this on Windows")
}

pub type Fd = c_int;

/// Only a system reads what is asked for.
#[allow(dead_code)]
pub struct Polled {
    pub fd: Fd,
    pub events: c_short,
    pub revents: c_short,
}
pub const POLLIN: c_short = 1;
pub const POLLOUT: c_short = 4;

pub fn fd<T>(_: &T) -> Fd {
    never()
}

/// There is nothing but time to wait for.
pub fn wait(all: &mut [Polled], patience: Option<Duration>) {
    match patience {
        Some(patience) if all.is_empty() => std::thread::sleep(patience),
        Some(_) | None => never(),
    }
}

pub type Ear = PipeReader;
pub type Mouth = PipeWriter;

pub fn pair() -> Result<(Ear, Mouth)> {
    never()
}

pub fn nonblocking<T>(_: &T) {
    never()
}

pub fn kept_from_children(_: Fd) {
    never()
}

pub unsafe fn signal(_: c_int, _: usize) -> usize {
    never()
}

pub fn tell(_: Fd) {
    never()
}

pub fn raise_own(_: c_int) {
    never()
}

pub fn end_now(_: c_int) {
    never()
}

pub fn until_ended(_: c_int) {
    never()
}

pub fn piped(end: impl Into<OwnedHandle>) -> File {
    File::from(end.into())
}

pub fn waiting(_: &File) -> usize {
    never()
}

pub fn named(_: &mut Command, _: &str) {
    never()
}

pub fn signalled(_: ExitStatus) -> Option<i32> {
    never()
}

pub fn may_run(_: &Path) -> bool {
    never()
}

pub fn only_ours() {
    never()
}

/// An error that keeps its number of `errno.h`, which is not what Windows means by it.
#[derive(Debug)]
struct Errno(i32);

impl std::fmt::Display for Errno {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "error {}", self.0)
    }
}

impl std::error::Error for Errno {}

/// The kind that Linux gives each number of `files.rs`, by which `fs_err` is chosen.
const KINDS: &[(i32, ErrorKind)] = &[
    (1, ErrorKind::PermissionDenied),
    (2, ErrorKind::NotFound),
    (17, ErrorKind::AlreadyExists),
    (20, ErrorKind::NotADirectory),
    (21, ErrorKind::IsADirectory),
    (22, ErrorKind::InvalidInput),
    (39, ErrorKind::DirectoryNotEmpty),
];

pub fn error(number: i32) -> Error {
    let kind = KINDS.iter().find(|k| k.0 == number).map_or(ErrorKind::Other, |k| k.1);
    Error::new(kind, Errno(number))
}

pub fn number(e: &Error) -> Option<i32> {
    e.get_ref().and_then(|e| e.downcast_ref::<Errno>()).map(|e| e.0).or(e.raw_os_error())
}

pub fn path(_: &[u8]) -> Result<PathBuf> {
    never()
}

pub fn read_at(_: &File, _: &mut [u8], _: u64) -> Result<usize> {
    never()
}

pub fn changed(_: &Metadata) -> i128 {
    never()
}

pub fn open_whole(_: PathBuf) -> Result<File> {
    never()
}

/// Has no pipes or devices among its files.
pub fn open_at_once(path: &Path) -> Result<File> {
    File::open(path)
}

pub fn open(_: &Path, _: &[u8]) -> Result<File> {
    never()
}

pub fn put(_: PathBuf, _: &[u8]) -> Result<()> {
    never()
}
