//! The files that constants hold. They are read when a program is checked, inside of their package by the rules that hold for
//! an import, and byte for byte.

use crate::content;
use crate::interp;
use crate::paths;
use std::io::{ErrorKind, Read};
use std::path::Path;
use std::sync::Arc;

/// The bytes of one, as the function of `embed` that names it gives them.
#[derive(Debug, Clone, PartialEq)]
pub enum Embedded {
    Text(Arc<str>),
    Bytes(Arc<[u8]>),
}

impl Embedded {
    pub fn bytes(&self) -> &[u8] {
        match self {
            Embedded::Text(text) => text.as_bytes(),
            Embedded::Bytes(bytes) => bytes,
        }
    }
}

/// The file that `name` leads to from `folder`, which the system calls `real`, or why a constant cannot hold it.
pub fn read(folder: &Path, real: &Path, name: &str) -> Result<Vec<u8>, String> {
    if content::sound(name).is_err() {
        return Err(format!("`{}` is no path to a file of the package: it goes from its folder, with `/` between the parts and none of them empty, `.` or `..`, in printable ASCII that every system takes for a name", content::harmless(name)));
    }
    let file = folder.join(name);
    let path = paths::slashed(&file.display().to_string());
    let failed = |e: std::io::Error| if e.kind() == ErrorKind::NotFound { format!("there is no file `{path}`") } else { format!("cannot read `{path}`: {e}") };
    let found = paths::canonical(&file).map_err(failed)?;
    let Ok(inside) = found.strip_prefix(real) else {
        return Err(format!("`{path}` is a link that leads out of the folder of the package"));
    };
    let inside = paths::slashed(&inside.to_string_lossy());
    if inside != name && inside.eq_ignore_ascii_case(name) {
        return Err(format!("the file is called `{inside}`, and not every system finds it by another spelling"));
    }
    // Asked before it is opened, since to open a pipe or a device may wait for ever, and again of what was opened.
    let regular = |of: std::fs::Metadata| match (of.is_file(), of.is_dir()) {
        (true, _) => Ok(of.len()),
        (false, true) => Err(format!("`{path}` is a folder, and a constant holds one file")),
        (false, false) => Err(format!("`{path}` is no regular file")),
    };
    regular(std::fs::metadata(&found).map_err(failed)?)?;
    let opened = interp::open_at_once(&found).map_err(failed)?;
    let size = regular(opened.metadata().map_err(failed)?)?;
    let mut bytes = Vec::new();
    // It may grow while it is read.
    opened.take(content::FILE + 1).read_to_end(&mut bytes).map_err(failed)?;
    if size.max(bytes.len() as u64) > content::FILE {
        return Err(format!("`{path}` has {} bytes, and a constant holds a file of at most {}, as a package may have", size.max(bytes.len() as u64), content::FILE));
    }
    Ok(bytes)
}
