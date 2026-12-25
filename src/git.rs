//! Gets packages out of repositories of git, which may belong to anybody.
//!
//! Nothing is ever checked out. `git` fetches one tag into an empty repository of ours, and the files are read from there one
//! by one and written by us. So no hook, filter, submodule or LFS has a place to run, and what git would make of a name does
//! not matter.

use crate::content::{Counted, Files, harmless};
use crate::package::Version;
use crate::project::real;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// How long one command of git may take, and how much it may fetch and say.
const TIME: Duration = Duration::from_secs(300);
const FETCHED: u64 = 256 << 20;
const SAID: u64 = 16 << 20;

/// What git is told each time, whatever the settings of this machine say: only these ways to a repository, no program of
/// ours or theirs, and no question to anybody.
const ALWAYS: &[&str] = &[
    "protocol.allow=never", "protocol.https.allow=always", "protocol.ssh.allow=always", "protocol.file.allow=always",
    "core.hooksPath=/dev/null", "core.fsmonitor=false", "credential.helper=", "credential.interactive=false", "submodule.recurse=false",
    "fetch.recurseSubmodules=false", "fetch.fsckObjects=true", "gc.auto=0", "maintenance.auto=false", "advice.detachedHead=false",
];
const SURROUNDED: &[(&str, &str)] = &[
    ("GIT_CONFIG_NOSYSTEM", "1"), ("GIT_CONFIG_GLOBAL", "/dev/null"), ("GIT_TERMINAL_PROMPT", "0"), ("GIT_ASKPASS", ""), ("SSH_ASKPASS", ""), ("SSH_ASKPASS_REQUIRE", "never"),
    ("GIT_SSH_COMMAND", "ssh -oBatchMode=yes -oPermitLocalCommand=no -oClearAllForwardings=yes -oForwardAgent=no"), ("GIT_NO_LAZY_FETCH", "1"), ("GIT_NO_REPLACE_OBJECTS", "1"), ("LC_ALL", "C"),
];

/// Where a repository is.
#[derive(Clone, Debug)]
pub struct Address {
    written: String,
    /// The one spelling of all those that mean the same.
    same: String,
}

impl PartialEq for Address {
    fn eq(&self, other: &Address) -> bool {
        self.same == other.same
    }
}

impl Address {
    /// Takes `https://…`, `ssh://…` or a whole path on this machine. Large letters in the host, and `.git` or `/` at the end, make no other address.
    pub fn read(text: &str) -> Result<Address, String> {
        let bad = |why: &str| Err(format!("`{}` {why}", harmless(text)));
        if !text.chars().all(|c| c.is_ascii_alphanumeric() || "/.-_~:@+".contains(c)) {
            return bad("is no address of a package: it has only letters, digits and `/ . - _ ~ : @ +`");
        }
        let (scheme, rest) = if text.starts_with('/') { ("", &text[1..]) } else {
            match text.split_once("://") {
                Some((scheme @ ("https" | "ssh"), rest)) => (scheme, rest),
                _ => return bad("is no address of a package: that is `https://…`, `ssh://…`, or a path that begins with `/`"),
            }
        };
        let rest = rest.trim_end_matches('/');
        let rest = rest.strip_suffix(".git").unwrap_or(rest).trim_end_matches('/');
        let mut parts = rest.split('/');
        // What begins like an option could be taken for one.
        if rest.is_empty() || parts.clone().any(|p| ["", ".", ".."].contains(&p) || p.starts_with('-')) {
            return bad("is no address of a package: a part of it is empty, is `.` or `..`, or begins with `-`");
        }
        if scheme.is_empty() {
            return Ok(Address { written: text.into(), same: format!("/{rest}") });
        }
        let host = parts.next().unwrap();
        let (user, host) = host.rsplit_once('@').map_or((None, host), |(user, host)| (Some(user), host));
        if user.is_some_and(|u| scheme == "https" || u.contains([':', '@'])) {
            return bad("names a user or a password, and settings are no place for either");
        }
        if host.is_empty() || host.starts_with(['-', ':', '.']) || parts.next().is_none() {
            return bad("is no address of a package: it needs a host and a path");
        }
        let (host, path) = (host.to_ascii_lowercase(), rest.split_once('/').unwrap().1);
        let user = user.map_or(String::new(), |u| format!("{u}@"));
        Ok(Address { written: text.into(), same: format!("{scheme}://{user}{host}/{path}") })
    }

    pub fn local(&self) -> bool {
        self.written.starts_with('/')
    }

    pub fn text(&self) -> &str {
        &self.written
    }
}

fn git(repository: Option<&Path>) -> Command {
    let mut git = Command::new("git");
    // Whatever git reads from around us could change what it does.
    for (name, _) in std::env::vars_os().filter(|(name, _)| name.to_string_lossy().starts_with("GIT_")) {
        git.env_remove(name);
    }
    git.envs(SURROUNDED.iter().copied()).args(ALWAYS.iter().flat_map(|setting| ["-c", setting]));
    if let Some(repository) = repository {
        git.arg("--git-dir").arg(repository);
    }
    git
}

fn missing(e: std::io::Error) -> String {
    if e.kind() == std::io::ErrorKind::NotFound { "this needs the program `git`, which is not there".into() } else { format!("git: {e}") }
}

/// How much lies below `folder`.
fn size(folder: &Path) -> u64 {
    let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
    entries.map(|e| e.metadata().map_or(0, |m| if m.is_dir() { size(&e.path()) } else { m.len() })).sum()
}

/// Reads all that comes, but no more than `SAID`.
fn reads(from: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut out = Vec::new();
        let _ = from.take(SAID).read_to_end(&mut out);
        out
    })
}

/// Runs it to its end, and gives what it printed. `grows` is a folder that may not become too large.
fn run(command: &mut Command, grows: &Path) -> Result<Vec<u8>, String> {
    let mut child = command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(missing)?;
    let (out, err) = (reads(child.stdout.take().unwrap()), reads(child.stderr.take().unwrap()));
    let started = Instant::now();
    let mut pause = Duration::from_millis(2);
    let status = loop {
        if let Some(status) = child.try_wait().map_err(missing)? {
            break status;
        }
        let why = if started.elapsed() > TIME { Some(format!("took longer than {} seconds", TIME.as_secs())) } else {
            (pause > Duration::from_millis(100) && size(grows) > FETCHED).then(|| format!("fetched more than {FETCHED} bytes"))
        };
        if let Some(why) = why {
            stop(&mut child);
            return Err(format!("git {why}, and was stopped"));
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(200));
    };
    let (out, err) = (out.join().unwrap(), err.join().unwrap());
    if status.success() {
        return if out.len() as u64 == SAID { Err("git said more than any package needs".into()) } else { Ok(out) };
    }
    // What the other side sent is no message of ours.
    let err = String::from_utf8_lossy(&err);
    let said = err.lines().find(|l| l.starts_with("fatal:") || l.starts_with("error:")).map_or(String::new(), |l| format!("; git says: {}", harmless(l)));
    Err(format!("git did not get it{said}"))
}

fn stop(child: &mut Child) {
    let _ = child.kill();
    let _ = child.wait();
}

/// The versions that have a tag, such as `v1.4.2`, in order.
pub fn versions(address: &Address) -> Result<Vec<Version>, String> {
    // The settings of the repository that `wave` was started in are for that one, and this way there is none.
    let said = run(git(None).env("GIT_DIR", "/dev/null").args(["ls-remote", "--tags", "--refs", "--"]).arg(address.text()), Path::new(""))?;
    let mut all: Vec<Version> = String::from_utf8_lossy(&said).lines().filter_map(|l| of_tag(l.split_once('\t')?.1.strip_prefix("refs/tags/")?)).collect();
    all.sort();
    Ok(all)
}

/// The tag of a version.
pub fn tag(version: Version) -> String {
    format!("v{version}")
}

pub fn of_tag(tag: &str) -> Option<Version> {
    Version::read(tag.strip_prefix('v')?).filter(|v| self::tag(*v) == tag)
}

/// The files of that version. `scratch` is a new folder that this may fill.
pub fn fetch(address: &Address, version: Version, scratch: &Path) -> Result<Files, String> {
    let repository = scratch.join("git");
    // No template, so nothing of this machine is in it.
    run(git(None).args(["init", "-q", "--bare", "--template="]).arg(&repository), scratch)?;
    let wanted = format!("+refs/tags/{}:refs/wanted", tag(version));
    run(git(Some(&repository)).args(["fetch", "-q", "--depth=1", "--no-tags", "--no-write-fetch-head", "--no-recurse-submodules", "--"]).arg(address.text()).arg(wanted), &repository)
        .map_err(|why| format!("there is no version {version} at {}: {why}", address.text()))?;
    files(&repository, "refs/wanted")
}

/// The files of a commit in a repository on this machine.
fn files(repository: &Path, commit: &str) -> Result<Files, String> {
    let mut list = git(Some(repository)).args(["ls-tree", "-r", "-l", "-z", "--full-tree"]).arg(format!("{commit}^{{commit}}"))
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().map_err(missing)?;
    let rows = listed(BufReader::new(list.stdout.take().unwrap()));
    // One that lists more than anybody reads is not waited for.
    if rows.is_err() {
        stop(&mut list);
    }
    let rows = rows?;
    if !list.wait().map_err(missing)?.success() {
        return Err("git cannot list the files of this version".into());
    }
    let mut child = git(Some(repository)).args(["cat-file", "--batch"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().map_err(missing)?;
    let (mut ask, mut answer) = (child.stdin.take().unwrap(), BufReader::new(child.stdout.take().unwrap()));
    let mut one = |(path, object, size): (String, String, u64)| {
        let failed = |e: std::io::Error| format!("git cannot read `{path}`: {e}");
        writeln!(ask, "{object}").and_then(|()| ask.flush()).map_err(failed)?;
        let mut head = String::new();
        answer.by_ref().take(200).read_line(&mut head).map_err(failed)?;
        if head != format!("{object} blob {size}\n") {
            return Err(format!("git cannot read `{path}`"));
        }
        let mut bytes = vec![0; size as usize + 1];
        answer.read_exact(&mut bytes).map_err(failed)?;
        bytes.pop();
        Ok((path, bytes))
    };
    let all: Result<Files, String> = rows.into_iter().map(&mut one).collect();
    stop(&mut child);
    all
}

/// Path, object and size of each file, as `ls-tree` prints them.
fn listed(mut from: impl BufRead) -> Result<Vec<(String, String, u64)>, String> {
    let (mut counted, mut rows) = (Counted::default(), Vec::new());
    loop {
        let mut row = Vec::new();
        // `take` keeps a name without an end from filling the memory.
        from.by_ref().take(64 << 10).read_until(0, &mut row).map_err(|e| format!("git: {e}"))?;
        if row.is_empty() {
            return Ok(rows);
        }
        let row = String::from_utf8(row).map_err(|e| format!("a package cannot have a file `{}`", harmless(&String::from_utf8_lossy(e.as_bytes()))))?;
        let read = || {
            let (facts, path) = row.strip_suffix('\0')?.split_once('\t')?;
            let [mode, kind, object, size] = facts.split_whitespace().collect::<Vec<_>>()[..] else { return None };
            Some((mode, kind, object, size, path))
        };
        let (mode, kind, object, size, path) = read().ok_or("git lists a file in a way that nobody knows, or its name is too long")?;
        match (mode, kind) {
            ("100644" | "100755" | "100664", "blob") => {}
            ("120000", _) => return Err(format!("`{}` is a link, and a package has only files and folders", harmless(path))),
            ("160000", _) => return Err(format!("`{}` is another repository, and a package has only files and folders", harmless(path))),
            _ => return Err(format!("`{}` is neither a file nor a folder", harmless(path))),
        }
        let size = size.parse().map_err(|_| format!("git does not know the size of `{}`", harmless(path)))?;
        counted.add(path, size)?;
        rows.push((path.into(), object.into(), size));
    }
}

/// The repository that `folder` is the top of, the commit that is checked out there, and the files of that.
pub fn committed(folder: &Path) -> Result<(PathBuf, String, Files), String> {
    let asked = |words: &[&str]| {
        run(git(None).arg("-C").arg(if folder.as_os_str().is_empty() { Path::new(".") } else { folder }).args(words), Path::new("")).map(|said| String::from_utf8_lossy(&said).trim_end().to_string())
    };
    let top = PathBuf::from(asked(&["rev-parse", "--show-toplevel"])?);
    if real(&top) != real(folder) {
        return Err(format!("the package has to be the whole repository, and that begins at `{}`", top.display()));
    }
    if !asked(&["status", "--porcelain", "--untracked-files=normal"])?.is_empty() {
        return Err("some files are not committed, and nobody would get them; commit or ignore them first".into());
    }
    let (repository, commit) = (PathBuf::from(asked(&["rev-parse", "--absolute-git-dir"])?), asked(&["rev-parse", "HEAD^{commit}"])?);
    let files = files(&repository, &commit)?;
    Ok((repository, commit, files))
}

/// Gives a commit the tag of a version. One that is there stays.
pub fn mark(repository: &Path, version: Version, commit: &str) -> Result<(), String> {
    run(git(Some(repository)).args(["tag", "--no-sign", &tag(version), commit]), Path::new("")).map(drop)
}

#[cfg(test)]
mod tests {
    use super::{Address, of_tag};

    #[test]
    fn only_plain_addresses_are_taken() {
        for (text, same) in [
            ("https://example.com/bytes", "https://example.com/bytes"), ("https://Example.COM/a/Bytes.git/", "https://example.com/a/Bytes"), ("https://example.com:8443/x", "https://example.com:8443/x"),
            ("ssh://git@example.com/a/b.git", "ssh://git@example.com/a/b"), ("/srv/git/bytes.git", "/srv/git/bytes"), ("/srv/a@b", "/srv/a@b"),
        ] {
            assert_eq!(Address::read(text).unwrap().same, same);
        }
        for bad in [
            "", "/", "bytes", "../bytes", "http://example.com/x", "git://example.com/x", "file:///srv/x", "ext::sh -c touch% x", "ext::x", "git@example.com:a/b", "--upload-pack=x",
            "-x", "https://", "https://example.com", "https://example.com/", "https://example.com//x", "https://example.com/../x", "https://example.com/-x", "https://-x/y", "ssh://-oProxyCommand=x/y",
            "ssh://git@-x/y", "ssh://a:b@example.com/x", "https://user@example.com/x", "https://user:word@example.com/x", "https://example.com/x?y", "https://example.com/x#y", "https://example.com/a b",
            "https://example.com/x\nfoo", "/srv/../x", "/srv/-x", "https://example.com/x\u{1b}[2J", "HTTPS://example.com/x",
        ] {
            assert!(Address::read(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn only_plain_tags_are_versions() {
        assert_eq!(of_tag("v1.4.2").map(|v| v.to_string()), Some("1.4.2".into()));
        for bad in ["1.4.2", "v1.4", "v1.4.2-rc1", "v01.4.2", "v1.4.2.0", "v", "v1.4.x", "v1.4.99999999999"] {
            assert!(of_tag(bad).is_none(), "{bad}");
        }
    }
}
