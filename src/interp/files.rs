//! What `fs` does with a path: the same on real files and on those of a test, and so on every system. What systems see
//! differently is settled here before one is asked. `runtime.h` has the same.

use super::disk::{self, Disk};
use super::under;
use std::fs::{File, Metadata, OpenOptions, Permissions};
use std::io::{Error, Read, Result, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt, fchown};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

// These are the same on every system that Wave compiles for.
pub const ENOENT: i32 = 2;
const EPERM: i32 = 1;
pub const EEXIST: i32 = 17;
pub const ENOTDIR: i32 = 20;
pub const EISDIR: i32 = 21;
pub const EINVAL: i32 = 22;
/// And this is not.
pub const ENOTEMPTY: i32 = if cfg!(target_os = "macos") { 66 } else { 39 };

const ELOOP: i32 = if cfg!(target_os = "macos") { 62 } else { 40 };
/// As many links as Linux follows.
const LINKS: usize = 40;

pub fn no<T>(why: i32) -> Result<T> {
    Err(Error::from_raw_os_error(why))
}

fn is<T>(done: &Result<T>, why: i32) -> bool {
    done.as_ref().is_err_and(|e| e.raw_os_error() == Some(why))
}

/// `fs.entry_kind`, in its order.
#[derive(Clone, Copy, PartialEq, PartialOrd, Eq, Ord)]
pub enum Kind {
    Regular,
    Directory,
    Symlink,
    Special,
}

impl From<std::fs::FileType> for Kind {
    fn from(t: std::fs::FileType) -> Kind {
        if t.is_file() {
            Kind::Regular
        } else if t.is_dir() {
            Kind::Directory
        } else if t.is_symlink() {
            Kind::Symlink
        } else {
            Kind::Special
        }
    }
}

/// `fs.facts`. `changed` is in nanoseconds since 1970, and `size` is 0 for whatever is no regular file.
pub struct Facts {
    pub kind: Kind,
    pub size: u64,
    pub changed: i128,
}

pub enum Files {
    Real,
    Memory(Disk),
}

/// A file that is read. What is left of it goes on where the last read ended, its first bytes being read already. `whole` is
/// there in a program that calls `read_at`.
pub struct Source {
    pub left: Box<dyn Read + Send>,
    whole: Option<Whole>,
}

#[derive(Clone)]
enum Whole {
    Real(Arc<File>),
    Memory(disk::Reader),
}

impl Read for Whole {
    fn read(&mut self, to: &mut [u8]) -> Result<usize> {
        match self {
            Whole::Real(file) => file.read(to),
            Whole::Memory(file) => file.read(to),
        }
    }
}

impl Source {
    /// Reads the first bytes, so that a folder fails here. A short file does not stay open, unless it is `kept`.
    fn begin(mut file: Whole, kept: bool) -> Result<Source> {
        const FIRST: u64 = 1 << 16;
        let whole = kept.then(|| file.clone());
        let mut first = Vec::new();
        let n = (&mut file).take(FIRST).read_to_end(&mut first)? as u64;
        let first = std::io::Cursor::new(first);
        Ok(Source { left: if n < FIRST { Box::new(first) } else { Box::new(first.chain(file)) }, whole })
    }

    /// `most` bytes from the place `from` on, or fewer where the file ends.
    pub fn read_at(&self, from: u64, most: u64) -> Result<Vec<u8>> {
        let whole = self.whole.as_ref().expect("a program that reads at a place keeps its files open");
        let mut bytes = Vec::new();
        if let Whole::Real(file) = whole {
            let own = file.metadata()?;
            // Systems disagree about places far behind the end.
            if own.is_file() && from >= own.len() {
                return Ok(bytes);
            }
        }
        let mut part = vec![0; most.min(1 << 16) as usize];
        while (bytes.len() as u64) < most {
            let (wants, at) = (part.len().min(most as usize - bytes.len()), from + bytes.len() as u64);
            match match whole {
                Whole::Real(file) => file.read_at(&mut part[..wants], at),
                Whole::Memory(file) => file.read_at(&mut part[..wants], at),
            } {
                Ok(0) => break,
                Ok(n) => bytes.extend_from_slice(&part[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
        Ok(bytes)
    }
}

/// A file that is written at its end.
pub enum Appended {
    Real(File),
    /// Its number on the disk.
    Memory(usize),
}

fn bytes(path: &Path) -> &[u8] {
    path.as_os_str().as_encoded_bytes()
}

/// Whether a path ends in what names something, and not in `/`, `.` or `..`.
fn names(path: &Path) -> bool {
    under::goes_down(bytes(path).rsplit(|b| *b == b'/').next().unwrap())
}

/// The path without the slashes at its end, and whether it had some. Systems disagree whether a link before them is followed.
fn unslashed(path: &str) -> Result<(PathBuf, bool)> {
    let bare = path.trim_end_matches('/');
    let bare = if bare.is_empty() { &path[..path.len().min(1)] } else { bare };
    Ok((under::path(bare)?, bare.len() < path.len()))
}

impl Files {
    pub fn in_memory() -> Files {
        Files::Memory(Disk::new())
    }

    pub fn open(&self, path: &str, kept: bool) -> Result<Source> {
        let path = under::path(path)?;
        Source::begin(match self {
            Files::Real => Whole::Real(under::open_whole(path)?.into()),
            Files::Memory(disk) => Whole::Memory(disk.open(bytes(&path))?),
        }, kept)
    }

    pub fn open_under(&self, root: &str, name: &str, kept: bool) -> Result<Source> {
        let Some(name) = under::bytes(name).filter(|name| under::goes_down(name)) else { return no(EPERM) };
        let root = under::path(root)?;
        Source::begin(match self {
            Files::Real => Whole::Real(under::open(&root, &name)?.into()),
            Files::Memory(disk) => {
                disk.list(bytes(&root))?;
                let file = disk.open(&[bytes(&root), b"/", &name].concat());
                Whole::Memory(if is(&file, EISDIR) { no(EPERM) } else { file }?)
            }
        }, kept)
    }

    /// The names in a folder, sorted, and each once: a folder that changes while it is read may give one twice.
    pub fn list(&self, path: &str) -> Result<Vec<(String, Kind)>> {
        let path = under::path(path)?;
        let mut found = Vec::new();
        match self {
            Files::Real => for one in std::fs::read_dir(path)? {
                let one = one?;
                // Some file systems keep no kinds, and then the entry may be gone before it is asked for its own.
                let kind = match one.file_type() {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    kind => kind?,
                };
                found.push((under::shown(one.file_name().as_encoded_bytes()), kind.into()));
            },
            Files::Memory(disk) => found.extend(disk.list(bytes(&path))?.into_iter().map(|(name, kind)| (under::shown(name), kind))),
        }
        found.sort();
        found.dedup_by(|a, b| a.0 == b.0);
        Ok(found)
    }

    fn look(&self, path: &Path, follow: bool) -> Result<Facts> {
        match self {
            Files::Real => {
                let own = if follow { path.metadata() } else { path.symlink_metadata() }?;
                let kind = own.file_type().into();
                Ok(Facts { kind, size: if kind == Kind::Regular { own.len() } else { 0 }, changed: i128::from(own.mtime()) * 1_000_000_000 + i128::from(own.mtime_nsec()) })
            }
            Files::Memory(disk) => disk.look(bytes(path)),
        }
    }

    pub fn facts(&self, path: &str, follow: bool) -> Result<Facts> {
        self.look(&under::path(path)?, follow)
    }

    pub fn size(&self, path: &str) -> Result<u64> {
        let own = self.facts(path, true)?;
        match own.kind {
            Kind::Regular => Ok(own.size),
            Kind::Directory => no(EISDIR),
            Kind::Symlink | Kind::Special => no(EINVAL),
        }
    }

    /// Fails unless a folder is there, and no link to one.
    fn is_folder(&self, path: &Path) -> Result<()> {
        if self.look(path, false)?.kind == Kind::Directory { Ok(()) } else { no(ENOTDIR) }
    }

    /// Why nothing but a folder can be at a path that names nothing, or had a slash at its end.
    fn no_file(&self, path: &Path) -> Result<()> {
        self.is_folder(path).and(no(EISDIR))
    }

    pub fn make_directory(&mut self, path: &str, now: i128) -> Result<()> {
        let (path, _) = unslashed(path)?;
        match self {
            Files::Real => std::fs::create_dir(path),
            Files::Memory(disk) => disk.make_directory(bytes(&path), now),
        }
    }

    pub fn remove(&mut self, path: &str, now: i128) -> Result<()> {
        let (path, slashed) = unslashed(path)?;
        if slashed {
            self.is_folder(&path)?;
        }
        let done = match self {
            Files::Real => std::fs::remove_file(&path),
            Files::Memory(disk) => disk.remove(bytes(&path), now),
        };
        // macOS says of a folder that it is not permitted.
        if is(&done, EPERM) && self.is_folder(&path).is_ok() { no(EISDIR) } else { done }
    }

    pub fn remove_directory(&mut self, path: &str, now: i128) -> Result<()> {
        let (path, slashed) = unslashed(path)?;
        if !path.as_os_str().is_empty() && !names(&path) {
            return no(EINVAL);
        }
        if slashed {
            self.is_folder(&path)?;
        }
        let done = match self {
            Files::Real => std::fs::remove_dir(&path),
            Files::Memory(disk) => disk.remove_directory(bytes(&path), now),
        };
        // A system may say either of the two.
        if is(&done, EEXIST) { no(ENOTEMPTY) } else { done }
    }

    pub fn rename(&mut self, from: &str, to: &str, now: i128) -> Result<()> {
        let ((from, from_slashed), (to, to_slashed)) = (unslashed(from)?, unslashed(to)?);
        if [&from, &to].into_iter().any(|path| !path.as_os_str().is_empty() && !names(path)) {
            return no(EINVAL);
        }
        if from_slashed || to_slashed {
            match self.is_folder(&from) {
                file if is(&file, ENOTDIR) && !from_slashed => return self.no_file(&to),
                folder => folder?,
            }
        }
        let done = match self {
            Files::Real => std::fs::rename(&from, &to),
            Files::Memory(disk) => disk.rename(bytes(&from), bytes(&to), now),
        };
        if !is(&done, EEXIST) && !is(&done, ENOTEMPTY) {
            return done;
        }
        // Linux says the same of a file that is to replace the folder it is in.
        no(if self.is_folder(&from).is_ok() { ENOTEMPTY } else { EISDIR })
    }

    pub fn persist(&mut self, path: &str, bytes: Vec<u8>, now: i128) -> Result<()> {
        let path = under::path(path)?;
        if !names(&path) {
            return self.no_file(&path);
        }
        match self {
            Files::Real => put(followed(path)?, &bytes),
            Files::Memory(disk) => disk.put(self::bytes(&path), bytes, now),
        }
    }

    pub fn open_append(&mut self, path: &str, now: i128) -> Result<Appended> {
        let path = under::path(path)?;
        if !names(&path) {
            self.no_file(&path)?;
        }
        match self {
            Files::Real => OpenOptions::new().append(true).create(true).open(path).map(Appended::Real),
            Files::Memory(disk) => disk.open_append(bytes(&path), now).map(Appended::Memory),
        }
    }

    pub fn append(&mut self, to: &mut Appended, more: &[u8], now: i128) -> Result<()> {
        match (self, to) {
            (Files::Memory(disk), Appended::Memory(node)) => Ok(disk.append(*node, more, now)),
            (_, Appended::Real(file)) => file.write_all(more),
            (Files::Real, Appended::Memory(_)) => unreachable!("a file of a test in a real run"),
        }
    }
}

/// Written beside the target and renamed, so nobody ever sees half a file. Until then only its owner may read it.
fn put(path: PathBuf, bytes: &[u8]) -> Result<()> {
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

/// Where the links end that begin at `path`, also if nothing is there yet.
fn followed(mut path: PathBuf) -> Result<PathBuf> {
    for _ in 0..LINKS {
        match std::fs::read_link(&path) {
            Ok(to) => path = path.parent().unwrap_or(Path::new("")).join(to),
            // No link, or nothing there, or a folder that is shut: whoever goes on hears of it.
            Err(_) => return Ok(path),
        }
    }
    no(ELOOP)
}

/// Opens a new file in the folder of `path`, under a name that nobody else has.
fn beside(path: &Path, mode: u32) -> Result<(File, PathBuf)> {
    static MADE: AtomicU32 = AtomicU32::new(0);
    loop {
        let own = path.with_file_name(format!(".wave-{}-{}", std::process::id(), MADE.fetch_add(1, Ordering::Relaxed)));
        match OpenOptions::new().write(true).create_new(true).mode(mode).open(&own) {
            // Another program may have had this number, and left it there when it was killed.
            opened if is(&opened, EEXIST) => {}
            opened => return opened.map(|file| (file, own)),
        }
    }
}
