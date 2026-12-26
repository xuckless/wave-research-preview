//! The files that a test has: in memory, and refused where a system refuses them. `runtime.h` has the same.

use std::collections::BTreeMap;
use std::io::{Error, Read, Result};
use std::sync::{Arc, Mutex};

const NOT_FOUND: i32 = 2;
const EXISTS: i32 = 17;
const NOT_A_DIRECTORY: i32 = 20;
const IS_A_DIRECTORY: i32 = 21;

pub enum Node {
    /// The bytes, which whoever has the file open shares.
    File(Arc<Mutex<Vec<u8>>>),
    Folder(BTreeMap<Vec<u8>, usize>),
}

/// Every node and the folder that it is in, which is none once it was removed.
pub struct Disk(Vec<(Node, Option<usize>)>);

const ROOT: usize = 0;
/// Where the program stands.
const HOME: usize = 2;

/// What a path leads to, or why to nothing. A last part that is missing has its place: a folder, and the name in there.
struct Found<'p> {
    node: Result<usize>,
    place: Option<(usize, &'p [u8])>,
}

fn no<T>(why: i32) -> Result<T> {
    Err(Error::from_raw_os_error(why))
}

impl Disk {
    pub fn new() -> Disk {
        let mut disk = Disk(vec![(Node::Folder(BTreeMap::new()), Some(ROOT))]);
        for name in ["tmp", "home"] {
            disk.put(Node::Folder(BTreeMap::new()), (ROOT, name.as_bytes()));
        }
        disk
    }

    fn put(&mut self, node: Node, (folder, name): (usize, &[u8])) {
        self.0.push((node, Some(folder)));
        let new = self.0.len() - 1;
        if let Node::Folder(inside) = &mut self.0[folder].0 {
            inside.insert(name.to_vec(), new);
        }
    }

    fn find<'p>(&self, path: &'p [u8]) -> Found<'p> {
        let mut found = Found { node: if path.is_empty() { no(NOT_FOUND) } else { Ok(if path[0] == b'/' { ROOT } else { HOME }) }, place: None };
        for part in path.split(|b| *b == b'/') {
            found.place = None;
            let Ok(at) = found.node else { break };
            let (Node::Folder(inside), Some(above)) = &self.0[at] else {
                found.node = no(NOT_A_DIRECTORY);
                break;
            };
            match part {
                b"" | b"." => {}
                b".." => found.node = Ok(*above),
                name => {
                    found.node = inside.get(name).copied().ok_or_else(|| Error::from_raw_os_error(NOT_FOUND));
                    found.place = Some((at, name));
                }
            }
        }
        found
    }

    /// The file at `path`, to be read.
    pub fn open(&self, path: &[u8]) -> Result<Reader> {
        match &self.0[self.find(path).node?].0 {
            Node::File(bytes) => Ok(Reader { bytes: bytes.clone(), at: 0 }),
            Node::Folder(_) => no(IS_A_DIRECTORY),
        }
    }

    /// The names in a folder, and whether each is one.
    pub fn list(&self, path: &[u8]) -> Result<Vec<(&[u8], bool)>> {
        match &self.0[self.find(path).node?].0 {
            Node::Folder(inside) => Ok(inside.iter().map(|(name, node)| (&name[..], matches!(self.0[*node].0, Node::Folder(_)))).collect()),
            Node::File(_) => no(NOT_A_DIRECTORY),
        }
    }

    pub fn size(&self, path: &[u8]) -> Result<usize> {
        self.open(path).map(|file| file.bytes.lock().unwrap().len())
    }

    /// Puts a new file with `bytes` at `path`, also where another one is.
    pub fn write(&mut self, path: &[u8], bytes: Vec<u8>) -> Result<()> {
        let found = self.find(path);
        match (&found.node, found.place) {
            (Ok(node), _) if matches!(self.0[*node].0, Node::Folder(_)) => no(IS_A_DIRECTORY),
            (_, Some(place)) => Ok(self.put(Node::File(Arc::new(Mutex::new(bytes))), place)),
            (_, None) => found.node.map(drop),
        }
    }

    pub fn make_directory(&mut self, path: &[u8]) -> Result<()> {
        let found = self.find(path);
        match (found.node, found.place) {
            (Ok(_), _) => no(EXISTS),
            (Err(_), Some(place)) => Ok(self.put(Node::Folder(BTreeMap::new()), place)),
            (Err(why), None) => Err(why),
        }
    }
}

/// Reads a file, and finds what was put behind its end meanwhile, as in a system.
pub struct Reader {
    bytes: Arc<Mutex<Vec<u8>>>,
    at: usize,
}

impl Read for Reader {
    fn read(&mut self, to: &mut [u8]) -> Result<usize> {
        let n = self.bytes.lock().unwrap().get(self.at..).unwrap_or(&[]).read(to)?;
        self.at += n;
        Ok(n)
    }
}
