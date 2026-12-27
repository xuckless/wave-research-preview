//! The names of `fs`: which may stand below a folder, and how one that is no text is written. Opening them is for
//! `os_unix.rs`, as `runtime.h` does it, which says why it is done in this way: at a path, and below a folder.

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
