//! The files that a test has: in memory, and refused where a system refuses them. `runtime.h` has the same.

use super::files::{EINVAL, EISDIR, ENOENT, ENOTDIR, ENOTEMPTY, EEXIST, Facts, Kind, no};
use std::collections::BTreeMap;
use std::io::{Read, Result};
use std::sync::{Arc, Mutex};

type Bytes = Arc<Mutex<Vec<u8>>>;

enum Holds {
    /// Whoever has the file open shares its bytes.
    File(Bytes),
    Folder(BTreeMap<Vec<u8>, usize>),
}

struct Node {
    holds: Holds,
    /// The folder that it is in, which is none once it was removed.
    folder: Option<usize>,
    changed: i128,
}

/// All that there ever were.
pub struct Disk(Vec<Node>);

const ROOT: usize = 0;
/// Where the program stands.
const HOME: usize = 2;

/// A folder, and a name in there.
type Place<'p> = (usize, &'p [u8]);

impl Disk {
    pub fn new() -> Disk {
        let folder = |inside| Node { holds: Holds::Folder(BTreeMap::from_iter(inside)), folder: Some(ROOT), changed: 0 };
        Disk(vec![folder(vec![(b"tmp".to_vec(), 1), (b"home".to_vec(), HOME)]), folder(vec![]), folder(vec![])])
    }

    fn inside(&mut self, folder: usize) -> &mut BTreeMap<Vec<u8>, usize> {
        let Holds::Folder(inside) = &mut self.0[folder].holds else { unreachable!("a folder") };
        inside
    }

    /// Puts a node at a place where nothing is.
    fn hang(&mut self, node: usize, (folder, name): Place, now: i128) {
        self.0[node].folder = Some(folder);
        self.0[folder].changed = now;
        self.inside(folder).insert(name.to_vec(), node);
    }

    /// Takes one out of its folder.
    fn take(&mut self, node: usize, now: i128) {
        let folder = self.0[node].folder.take().expect("what a path leads to is in a folder");
        self.0[folder].changed = now;
        self.inside(folder).retain(|_, n| *n != node);
    }

    fn add(&mut self, holds: Holds, place: Place, now: i128) -> usize {
        self.0.push(Node { holds, folder: None, changed: now });
        self.hang(self.0.len() - 1, place, now);
        self.0.len() - 1
    }

    /// What a path leads to, or why to nothing. A last part that names something has its place, also where nothing is.
    fn find<'p>(&self, path: &'p [u8]) -> (Result<usize>, Option<Place<'p>>) {
        let mut found = if path.is_empty() { no(ENOENT) } else { Ok(if path[0] == b'/' { ROOT } else { HOME }) };
        let mut place = None;
        for part in path.split(|b| *b == b'/') {
            place = None;
            let Ok(at) = found else { break };
            let (Holds::Folder(inside), above) = (&self.0[at].holds, self.0[at].folder) else { return (no(ENOTDIR), None) };
            let Some(above) = above else { return (no(ENOENT), None) };
            match part {
                b"" | b"." => {}
                b".." => found = Ok(above),
                name => {
                    found = inside.get(name).map_or(no(ENOENT), |node| Ok(*node));
                    place = Some((at, name));
                }
            }
        }
        (found, place)
    }

    /// The file at `path`, to be read.
    pub fn open(&self, path: &[u8]) -> Result<Reader> {
        match &self.0[self.find(path).0?].holds {
            Holds::File(bytes) => Ok(Reader { bytes: bytes.clone(), at: 0 }),
            Holds::Folder(_) => no(EISDIR),
        }
    }

    /// The names in a folder.
    pub fn list(&self, path: &[u8]) -> Result<Vec<(&[u8], Kind)>> {
        match &self.0[self.find(path).0?].holds {
            Holds::Folder(inside) => Ok(inside.iter().map(|(name, node)| (&name[..], self.facts(*node).kind)).collect()),
            Holds::File(_) => no(ENOTDIR),
        }
    }

    fn facts(&self, node: usize) -> Facts {
        let changed = self.0[node].changed;
        match &self.0[node].holds {
            Holds::File(bytes) => Facts { kind: Kind::Regular, size: bytes.lock().unwrap().len() as u64, changed },
            Holds::Folder(_) => Facts { kind: Kind::Directory, size: 0, changed },
        }
    }

    /// The names on the way from the root to what a path leads to. A test has no links.
    pub fn real_path(&self, path: &[u8]) -> Result<Vec<u8>> {
        let mut at = self.find(path).0?;
        let mut names = Vec::new();
        while at != ROOT {
            let above = self.0[at].folder.expect("what a path leads to is in a folder");
            let Holds::Folder(inside) = &self.0[above].holds else { unreachable!("a folder") };
            names.push(&inside.iter().find(|(_, node)| **node == at).expect("its folder has it").0[..]);
            at = above;
        }
        names.reverse();
        Ok([b"/", &names.join(&b'/')[..]].concat())
    }

    pub fn look(&self, path: &[u8]) -> Result<Facts> {
        self.find(path).0.map(|node| self.facts(node))
    }

    /// Puts a new file with `bytes` at `path`, also where another one is.
    pub fn put(&mut self, path: &[u8], bytes: Vec<u8>, now: i128) -> Result<()> {
        let file = Holds::File(Arc::new(Mutex::new(bytes)));
        match self.find(path) {
            (Ok(node), Some(_)) if matches!(self.0[node].holds, Holds::Folder(_)) => no(EISDIR),
            (found, Some(place)) => {
                if let Ok(old) = found {
                    self.take(old, now);
                }
                self.add(file, place, now);
                Ok(())
            }
            (found, None) => found.and(no(EISDIR)),
        }
    }

    pub fn make_directory(&mut self, path: &[u8], now: i128) -> Result<()> {
        match self.find(path) {
            (Ok(_), _) => no(EEXIST),
            (Err(_), Some(place)) => {
                self.add(Holds::Folder(BTreeMap::new()), place, now);
                Ok(())
            }
            (Err(why), None) => Err(why),
        }
    }

    pub fn remove(&mut self, path: &[u8], now: i128) -> Result<()> {
        let node = self.find(path).0?;
        match self.0[node].holds {
            Holds::File(_) => Ok(self.take(node, now)),
            Holds::Folder(_) => no(EISDIR),
        }
    }

    pub fn remove_directory(&mut self, path: &[u8], now: i128) -> Result<()> {
        let node = self.find(path).0?;
        match &self.0[node].holds {
            Holds::File(_) => no(ENOTDIR),
            Holds::Folder(inside) if !inside.is_empty() => no(ENOTEMPTY),
            Holds::Folder(_) => Ok(self.take(node, now)),
        }
    }

    /// Both paths end in what names something.
    pub fn rename(&mut self, from: &[u8], to: &[u8], now: i128) -> Result<()> {
        let node = self.find(from).0?;
        let (old, place) = self.find(to);
        let Some(place) = place else { return old.map(drop) };
        if old.as_ref().is_ok_and(|old| *old == node) {
            return Ok(());
        }
        if std::iter::successors(Some(place.0), |at| self.0[*at].folder.filter(|_| *at != ROOT)).any(|at| at == node) {
            return no(EINVAL);
        }
        if let Ok(old) = old {
            match (&self.0[node].holds, &self.0[old].holds) {
                (Holds::File(_), Holds::Folder(_)) => return no(EISDIR),
                (Holds::Folder(_), Holds::File(_)) => return no(ENOTDIR),
                (Holds::Folder(_), Holds::Folder(inside)) if !inside.is_empty() => return no(ENOTEMPTY),
                _ => self.take(old, now),
            }
        }
        self.take(node, now);
        self.hang(node, place, now);
        Ok(())
    }

    /// The file at `path`, to be written at its end, or a new one.
    pub fn open_append(&mut self, path: &[u8], now: i128) -> Result<usize> {
        match self.find(path) {
            (Ok(node), _) if matches!(self.0[node].holds, Holds::Folder(_)) => no(EISDIR),
            (Err(_), Some(place)) => Ok(self.add(Holds::File(Arc::default()), place, now)),
            (found, _) => found,
        }
    }

    pub fn append(&mut self, node: usize, more: &[u8], now: i128) {
        let Holds::File(bytes) = &self.0[node].holds else { unreachable!("a file") };
        bytes.lock().unwrap().extend(more);
        if !more.is_empty() {
            self.0[node].changed = now;
        }
    }
}

/// Reads a file, and finds what was put behind its end meanwhile, as in a system.
#[derive(Clone)]
pub struct Reader {
    bytes: Bytes,
    at: usize,
}

impl Reader {
    pub fn read_at(&self, to: &mut [u8], from: u64) -> Result<usize> {
        self.bytes.lock().unwrap().get(from as usize..).unwrap_or(&[]).read(to)
    }
}

impl Read for Reader {
    fn read(&mut self, to: &mut [u8]) -> Result<usize> {
        let n = self.read_at(to, self.at as u64)?;
        self.at += n;
        Ok(n)
    }
}
