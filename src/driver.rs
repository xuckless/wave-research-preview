//! The driver under sockets: libratev, which `vendor/libratev/ORIGIN` describes. Only a program that waits for something
//! outside of it has the driver. It stays apart from the program's own C, since both use short names.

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

/// The parts that this system needs, as one file of C.
pub const ALL: &str = if cfg!(target_os = "linux") {
    "#include \"common.c\"\n#include \"socket.c\"\n#include \"posix.c\"\n#include \"version.c\"\n#include \"epoll.c\"\n#include \"uring.c\"\n"
} else {
    "#include \"common.c\"\n#include \"socket.c\"\n#include \"posix.c\"\n#include \"version.c\"\n#include \"kqueue.c\"\n"
};

/// Writes the sources into the new folder `dir`, where Clang finds them.
pub fn unpack(dir: &str) -> std::io::Result<()> {
    std::fs::create_dir(dir)?;
    FILES.iter().try_for_each(|(name, text)| std::fs::write(format!("{dir}/{name}"), text))
}
