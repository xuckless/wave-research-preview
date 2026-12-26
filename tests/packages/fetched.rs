//! Dependencies from repositories of git, all of them on this machine: no test needs a network.

use super::*;
use std::io::Write;

/// A folder with a shared folder and a home of its own, and nothing of whoever runs the tests.
pub struct World(pub PathBuf);

impl World {
    pub fn new(name: &str) -> World {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fetched").join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("home")).unwrap();
        World(dir.canonicalize().unwrap())
    }

    pub fn around(&self, program: &str) -> Command {
        let mut command = Command::new(program);
        command.env("HOME", self.0.join("home")).env("XDG_CONFIG_HOME", self.0.join("home")).env("WAVE_CACHE", self.0.join("cache"));
        command.env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", self.0.join("home/.gitconfig")).env("GIT_CEILING_DIRECTORIES", &self.0);
        for who in ["GIT_AUTHOR", "GIT_COMMITTER"] {
            command.env(format!("{who}_NAME"), "test").env(format!("{who}_EMAIL"), "test@example.com");
        }
        command
    }

    pub fn wave(&self, folder: &str, words: &[&str]) -> (bool, String) {
        output(self.around(env!("CARGO_BIN_EXE_wave")).args(words).current_dir(self.0.join(folder)))
    }

    pub fn git(&self, folder: &str, words: &[&str]) -> String {
        let out = self.around("git").args(words).current_dir(self.0.join(folder)).output().unwrap();
        assert!(out.status.success(), "git {words:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim_end().into()
    }

    pub fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    /// The text of a file, or nothing where there is none.
    pub fn read(&self, path: &str) -> String {
        std::fs::read_to_string(self.0.join(path)).unwrap_or_default()
    }

    pub fn address(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().into()
    }

    /// Settings of a package, with dependencies written `name version` and what each may do.
    pub fn settings(&self, name: &str, version: &str, needs: &str, deps: &[(&str, &str)]) -> String {
        let rows: String = deps.iter().map(|(dep, may)| {
            let (dep, version) = dep.split_once(' ').unwrap();
            format!("{dep} = {{ git = \"{}\", version = \"{version}\", needs = [{may}] }}\n", self.address(dep))
        }).collect();
        format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\ntoolchain = \"0.3\"\nneeds = [{needs}]\n\n[deps]\n{rows}")
    }

    /// Commits what is in the folder of a package, with the tag of a version.
    pub fn tag(&self, name: &str, version: &str) {
        self.git(name, &["init", "-q"]);
        self.git(name, &["add", "-A"]);
        self.git(name, &["commit", "-q", "--allow-empty", "-m", version]);
        self.git(name, &["tag", &format!("v{version}")]);
    }

    /// A package whose one function gives a number, in this version.
    pub fn release(&self, name: &str, version: &str, deps: &[(&str, &str)]) {
        let which = version.replace('.', "");
        self.write(&format!("{name}/wave.toml"), &self.settings(name, version, "", deps));
        let imports: String = deps.iter().map(|(dep, _)| format!("import {}\n", dep.split_once(' ').unwrap().0)).collect();
        let calls: String = deps.iter().map(|(dep, _)| format!(" + {}.which()", dep.split_once(' ').unwrap().0)).collect();
        self.write(&format!("{name}/{name}.wave"), &format!("{imports}\npub fn which() -> i64 needs {{}} {{\n    return {which}{calls}\n}}\n"));
        self.tag(name, version);
    }

    /// A program that prints the numbers of these packages.
    pub fn program(&self, deps: &[&str]) {
        let deps: Vec<(&str, &str)> = deps.iter().map(|d| (*d, "")).collect();
        self.write("app/wave.toml", &self.settings("app", "1.0.0", "\"alloc\", \"io.term\"", &deps));
        let imports: String = deps.iter().map(|(dep, _)| format!("import {}\n", dep.split_once(' ').unwrap().0)).collect();
        let prints: String = deps.iter().map(|(dep, _)| format!("    term.print(\"{{{}.which()}}\")\n", dep.split_once(' ').unwrap().0)).collect();
        self.write("app/main.wave", &format!("import term\n{imports}\nfn main() needs {{ alloc, io.term }} {{\n{prints}}}\n"));
    }

    /// The names and versions in `wave.lock`.
    pub fn locked(&self) -> Vec<String> {
        let text = self.read("app/wave.lock");
        let of = |start: &str| text.lines().filter_map(|l| l.strip_prefix(start)?.split('"').next().map(String::from)).collect::<Vec<_>>();
        of("[\"").into_iter().zip(of("version = \"")).map(|(name, version)| format!("{name} {version}")).collect()
    }
}

pub fn holds((ok, text): &(bool, String), wants: bool, parts: &[&str]) {
    assert!(*ok == wants && parts.iter().all(|p| text.contains(p)), "wanted {wants} with {parts:?}, got {ok}: {text}");
}

/// Of each line it is the lowest version that will do for everybody, and a newer one changes nothing.
#[test]
fn the_lowest_version_that_will_do_is_taken() {
    // The versions of `low`, what `one` and `two` want of it, what the program wants, and what is locked.
    const ROWS: &[(&[&str], &str, &str, &[&str], &[&str])] = &[
        (&["1.0.0", "1.3.0", "1.9.0"], "1.0", "1.3", &["one 1.0", "two 1.0"], &["low@1 1.3.0", "one@1 1.0.0", "two@1 1.0.0"]),
        (&["1.0.0", "1.3.0", "1.9.0"], "1.0", "1.3", &["one 1.0"], &["low@1 1.0.0", "one@1 1.0.0"]),
        (&["1.0.0", "1.3.0", "1.9.0"], "1.0", "1.3", &["one 1.0", "two 1.0", "low 1.9"], &["low@1 1.9.0", "one@1 1.0.0", "two@1 1.0.0"]),
        (&["1.0.0", "2.0.0"], "1.0", "2", &["one 1.0", "two 1.0"], &["low@1 1.0.0", "low@2 2.0.0", "one@1 1.0.0", "two@1 1.0.0"]),
        (&["0.3.0", "0.3.1", "0.4.0"], "0.3.1", "0.4", &["one 1.0", "two 1.0"], &["low@0.3 0.3.1", "low@0.4 0.4.0", "one@1 1.0.0", "two@1 1.0.0"]),
    ];
    for (i, (versions, one, two, wants, locked)) in ROWS.iter().enumerate() {
        let world = World::new(&format!("lowest{i}"));
        versions.iter().for_each(|v| world.release("low", v, &[]));
        world.release("one", "1.0.0", &[(&format!("low {one}"), "")]);
        world.release("two", "1.0.0", &[(&format!("low {two}"), "")]);
        world.program(wants);
        holds(&world.wave("app", &["check"]), false, &["E0810 `wave.lock` has no version", "`wave update`"]);
        holds(&world.wave("app", &["update"]), true, &["Nothing was changed", "wave update --accept"]);
        assert_eq!(world.locked(), Vec::<String>::new());
        holds(&world.wave("app", &["update", "--accept"]), true, &["`wave.lock` was written"]);
        assert_eq!(world.locked(), *locked, "row {i}");
        let sum = |v: &str| v.split_once(' ').unwrap().1.replace('.', "").parse::<i64>().unwrap();
        let low = |line: &str| locked.iter().filter(|l| l.starts_with(&format!("low@{line} "))).map(|l| sum(l)).next().unwrap();
        let line = |v: &str| if v.starts_with("0.") { v[..3].to_string() } else { v[..1].to_string() };
        let prints: String = wants.iter().map(|w| match &w[..3] { "one" => 100 + low(&line(one)), "two" => 100 + low(&line(two)), _ => low("1") }).map(|n| format!("{n}\n")).collect();
        assert_eq!(world.wave("app", &["run"]), (true, prints), "row {i}");
    }
}

/// What was fetched once is there for good. No command but those that say so changes a file of the project.
#[test]
fn what_is_locked_stays_and_needs_no_network() {
    let world = World::new("stays");
    world.release("low", "1.0.0", &[]);
    world.release("one", "1.0.0", &[("low 1.0", "")]);
    world.program(&["one 1.0"]);
    holds(&world.wave("app", &["update", "--accept"]), true, &["+ low@1 1.0.0", "+ one@1 1.0.0"]);
    let files = || (world.read("app/wave.toml"), world.read("app/wave.lock"));
    let before = files();
    world.release("low", "1.0.1", &[]);
    holds(&world.wave("app", &["update"]), true, &["`wave.lock` fits `wave.toml`"]);

    // The repositories are gone.
    for name in ["low", "one"] {
        std::fs::rename(world.0.join(name), world.0.join(format!("{name}_away"))).unwrap();
    }
    let runs = |world: &World| assert_eq!(world.wave("app", &["run"]), (true, "200\n".into()));
    runs(&world);
    holds(&world.wave("app", &["check"]), true, &[]);

    // What lies in the shared folder is for reading, and one that was changed is fetched again, which is not possible now.
    let content = before.1.lines().find_map(|l| l.strip_prefix("content = \"")).unwrap().trim_end_matches('"').to_string();
    let kept = world.0.join("cache/packages").join(&content).join("low.wave");
    let mut may = std::fs::metadata(&kept).unwrap().permissions();
    assert!(may.readonly());
    #[allow(clippy::permissions_set_readonly_false)]
    may.set_readonly(false);
    holds(&world.wave("app", &["vendor"]), true, &["2 packages are in `vendor/`"]);
    std::fs::set_permissions(&kept, may).unwrap();
    std::fs::write(&kept, "pub fn which() -> i64 needs {} {\n    return 666\n}\n").unwrap();
    runs(&world);
    std::fs::rename(world.0.join("app/vendor"), world.0.join("vendor_away")).unwrap();
    holds(&world.wave("app", &["check"]), false, &["E0810 there is no version 1.0.0"]);
    std::fs::rename(world.0.join("low_away"), world.0.join("low")).unwrap();
    runs(&world);

    // A tag that moved is not taken, whoever moved it.
    std::fs::remove_dir_all(world.0.join("cache")).unwrap();
    std::fs::rename(world.0.join("one_away"), world.0.join("one")).unwrap();
    world.git("low", &["tag", "-f", "v1.0.0", "v1.0.1"]);
    holds(&world.wave("app", &["check"]), false, &["E0810 version 1.0.0", "is not what `wave.lock` names", "moved the tag"]);

    // Nor is a copy that somebody changed.
    std::fs::rename(world.0.join("vendor_away"), world.0.join("app/vendor")).unwrap();
    runs(&world);
    world.write("app/vendor/low@1/more.wave", "");
    holds(&world.wave("app", &["check"]), false, &["is not what `wave.lock` names: somebody changed it", "`wave vendor`"]);
    assert_eq!(files(), before);
    // No part of a download is left.
    assert!(std::fs::read_dir(world.0.join("cache/packages")).unwrap().all(|e| !e.unwrap().file_name().to_str().unwrap().starts_with('.')));
}

/// Several builds at once fetch the same. All have it whole, and nothing else stays behind.
#[test]
fn several_may_fetch_at_once() {
    let world = World::new("at_once");
    world.release("low", "1.0.0", &[]);
    world.program(&["low 1.0"]);
    holds(&world.wave("app", &["update", "--accept"]), true, &[]);
    for _ in 0..20 {
        std::fs::remove_dir_all(world.0.join("cache")).unwrap();
        std::thread::scope(|s| {
            let all = [(); 8].map(|()| s.spawn(|| world.wave("app", &["run"])));
            for one in all {
                assert_eq!(one.join().unwrap(), (true, "100\n".into()));
            }
        });
        assert_eq!(std::fs::read_dir(world.0.join("cache/packages")).unwrap().count(), 1);
    }
}

/// A dependency is added once its owner names what it may do, and before that nothing changes.
#[test]
fn dependencies_are_added_and_removed() {
    let world = World::new("added");
    world.write("low/wave.toml", &world.settings("low", "1.2.0", "\"alloc\", \"suspend\", \"io.fs.read\"", &[]));
    world.write("low/low.wave", "import fs\n\npub fn load(path: str) -> string fails fs_err needs { suspend, io.fs.read, alloc } {\n    var f = try await fs.open(path)\n    try await fs.read_all(mut f)\n}\n");
    world.tag("low", "1.2.0");
    world.write("one/wave.toml", &world.settings("one", "1.0.0", "\"alloc\"", &[("low 1.2", "\"alloc\", \"suspend\", \"io.fs.read\"")]));
    world.write("one/one.wave", "import low\n\npub fn twice(n: i64) -> i64 needs {} {\n    return 2 * n\n}\n");
    world.tag("one", "1.0.0");
    world.write("app/wave.toml", "[package]\nname = \"app\"\nversion = \"1.0.0\"\ntoolchain = \"0.3\"\nneeds = [\"io.term\", \"alloc\"] # mine\n\n# and this\n");
    world.write("app/main.wave", "import term\n\nfn main() needs { alloc, io.term } {\n    term.print(\"hi\")\n}\n");
    let (before, one) = (world.read("app/wave.toml"), world.address("one"));

    let asks = "one 1.0.0 --accept --allow alloc,io.fs.read,suspend";
    holds(&world.wave("app", &["add", &one]), true, &["low@1 1.2.0, brought along\n", "one@1 1.0.0\n", "may need   alloc, suspend, io.fs.read\n", "Nothing was changed", asks]);
    holds(&world.wave("app", &["add", &one, "1.0.0", "--accept"]), false, &["Nobody has allowed alloc, io.fs.read, suspend. Nothing was changed", asks]);
    holds(&world.wave("app", &["add", &one, "1.0.0", "--accept", "--allow", "alloc"]), false, &["Nobody has allowed io.fs.read, suspend. Nothing was changed"]);
    assert_eq!((world.read("app/wave.toml"), world.read("app/wave.lock")), (before.clone(), String::new()));

    holds(&world.wave("app", &["add", &one, "--accept", "--allow", "alloc,suspend,io"]), true, &["`one` was added"]);
    let row = format!("one = {{ git = \"{one}\", version = \"1.0.0\", needs = [\"alloc\", \"io.fs.read\", \"suspend\"] }}\n");
    assert_eq!(world.read("app/wave.toml"), format!("{before}\n[deps]\n{row}"));
    assert_eq!(world.locked(), ["low@1 1.2.0", "one@1 1.0.0"]);
    assert!(world.read("app/wave.lock").contains("effects = [\"alloc\", \"io.fs.read\", \"suspend\"]"));
    holds(&world.wave("app", &["check"]), true, &[]);
    holds(&world.wave("app", &["add", &one]), false, &["`one` is a dependency already"]);

    holds(&world.wave("app", &["add", &world.address("low"), "1.2.0", "--accept", "--allow", "alloc,io.fs.read,suspend"]), true, &["`low` was added"]);
    holds(&world.wave("app", &["check"]), true, &[]);
    holds(&world.wave("app", &["remove", "one"]), true, &["`one` was removed"]);
    assert_eq!(world.locked(), ["low@1 1.2.0"]);
    holds(&world.wave("app", &["remove", "one"]), false, &["there is no `one`"]);
    holds(&world.wave("app", &["remove", "low"]), true, &[]);
    assert_eq!(world.read("app/wave.toml"), format!("{before}\n[deps]\n"));
    assert!(!world.0.join("app/wave.lock").exists());
}

/// A `path` beside the address is for whoever works on both.
#[test]
fn a_path_counts_for_the_package_itself_only() {
    let world = World::new("path");
    world.release("low", "1.0.0", &[]);
    world.release("one", "1.0.0", &[("low 1.0", "")]);
    // The copy of the owner gives another number.
    copy_all(&world.0.join("low"), &world.0.join("mine"));
    world.write("mine/low.wave", "pub fn which() -> i64 needs {} {\n    return 7\n}\n");
    world.program(&["one 1.0", "low 1.0"]);
    let with_path = |folder: &str, dep: &str| {
        let settings = format!("{folder}/wave.toml");
        world.write(&settings, &world.read(&settings).replace(&format!("{dep} = {{"), &format!("{dep} = {{ path = \"../mine\",")));
    };
    with_path("app", "low");
    holds(&world.wave("app", &["update", "--accept"]), true, &["+ one@1 1.0.0"]);
    assert_eq!(world.locked(), ["one@1 1.0.0"]);
    assert_eq!(world.wave("app", &["run"]), (true, "107\n7\n".into()));

    // In a package that was fetched it means nothing, and alone it leads nowhere.
    with_path("one", "low");
    world.write("one/wave.toml", &world.read("one/wave.toml").replace("\"1.0.0\"", "\"1.1.0\""));
    world.tag("one", "1.1.0");
    world.program(&["one 1.1"]);
    holds(&world.wave("app", &["update", "--accept"]), true, &[]);
    assert_eq!(world.wave("app", &["run"]), (true, "200\n".into()));
    world.write("one/wave.toml", "[package]\nname = \"one\"\nversion = \"1.2.0\"\ntoolchain = \"0.3\"\nneeds = []\n\n[deps]\nlow = { path = \"../low\", needs = [] }\n");
    world.tag("one", "1.2.0");
    world.program(&["one 1.2"]);
    holds(&world.wave("app", &["update"]), false, &["E0810 `low` has only a `path`, which leads nowhere for a package that was fetched"]);
}

/// Repositories that nobody should trust. Each is a package but for one file, which may be written with a mode of its own.
#[test]
fn hostile_repositories_are_refused() {
    let large = "x".repeat((16 << 20) + 1);
    let rows: &[(&str, &str, &str, &str, &str)] = &[
        ("link", "120000", "more.wave", "/etc/passwd", "is a link"),
        ("link_out", "120000", "more", "..", "is a link"),
        ("submodule", "160000", "more", "", "is another repository"),
        ("letters", "100644", "ODD.wave", "", "which are one name on some systems"),
        ("letters_folder", "100644", "ODD.WAVE/more", "", "which are one name on some systems"),
        ("reserved", "100644", "nul.wave", "", "a package cannot have a file"),
        ("backslash", "100644", "..\\more", "", "a package cannot have a file"),
        ("drive", "100644", "c:more", "", "a package cannot have a file"),
        ("escape", "100644", "\u{1b}[2Jmore", "", "a package cannot have a file `\u{fffd}[2Jmore`"),
        ("large", "100644", "more", &large, "and a file of a package may have 16777216"),
        ("other_name", "100644", "wave.toml", "[package]\nname = \"even\"\nversion = \"1.0.0\"\ntoolchain = \"0.3\"\nneeds = []\n", "there is neither `even.wave`"),
        ("other_version", "100644", "wave.toml", "[package]\nname = \"odd\"\nversion = \"1.4.0\"\ntoolchain = \"0.3\"\nneeds = []\n", "it is version 1.4.0"),
        ("no_package", "100644", "wave.toml", "[c]\nlibrary = \"m\"\nsystem = true\nheaders = [\"math.h\"]\n", "has no `[package]`"),
        ("runs", "100755", "wave.toml", "[package]\nname = \"odd\"\nversion = \"1.0.0\"\ntoolchain = \"0.3\"\nneeds = []\n[scripts]\ninstall = \"touch ran\"\n", "E0810"),
    ];
    for (name, mode, path, text, says) in rows {
        let world = World::new(&format!("hostile_{name}"));
        world.release("odd", "1.0.0", &[]);
        world.git("odd", &["config", "core.ignorecase", "false"]);
        let object = if *mode == "160000" { world.git("odd", &["rev-parse", "HEAD"]) } else {
            let mut hash = world.around("git").args(["hash-object", "-w", "--stdin"]).current_dir(world.0.join("odd")).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().unwrap();
            hash.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
            String::from_utf8(hash.wait_with_output().unwrap().stdout).unwrap().trim_end().into()
        };
        world.git("odd", &["update-index", "--add", "--cacheinfo", mode, &object, path]);
        world.git("odd", &["commit", "-q", "-m", "odd"]);
        world.git("odd", &["tag", "-f", "v1.0.0"]);
        world.program(&["odd 1.0"]);
        let got = world.wave("app", &["update", "--accept"]);
        assert!(!got.0 && got.1.contains(says) && !got.1.contains('\u{1b}'), "{name}: {}", got.1);
        assert!(world.read("app/wave.lock").is_empty(), "{name}");
        // None of it is left, unless its files were fine and only its settings were not.
        let left = std::fs::read_dir(world.0.join("cache/packages")).unwrap().count();
        assert_eq!(left, usize::from(path == &"wave.toml"), "{name}");
    }
}

/// What a repository or this machine sets for git has no say: files come as they are, and nothing is run.
#[test]
fn nothing_of_a_repository_is_run() {
    let world = World::new("quiet");
    let ran = world.address("ran");
    let touch = format!("touch {ran}");
    world.write("odd/.gitattributes", "* text=auto eol=crlf filter=odd\nleft_out export-ignore\n* ident\n");
    world.write("odd/left_out", "$Id$\n");
    world.write("odd/.lfsconfig", "[lfs]\n\turl = https://example.com\n");
    world.write("odd/.gitmodules", "[submodule \"x\"]\n\tpath = x\n\turl = ext::sh -c touch% ran\n");
    world.release("odd", "1.0.0", &[]);
    for hook in ["post-checkout", "post-merge", "reference-transaction", "pre-receive", "post-index-change"] {
        world.write(&format!("odd/.git/hooks/{hook}"), &format!("#!/bin/sh\n{touch}\n"));
        std::process::Command::new("chmod").arg("+x").arg(world.0.join(format!("odd/.git/hooks/{hook}"))).status().unwrap();
    }
    world.program(&["odd 1.0"]);
    // The program lies in a repository too, whose settings are for that one.
    world.git("app", &["init", "-q"]);
    world.git("app", &["config", "url./nowhere/.insteadOf", "/"]);
    // Settings of whoever runs `wave`, which could lead elsewhere.
    world.write("home/.gitconfig", &format!("[filter \"odd\"]\n\tsmudge = {touch}\n\tclean = {touch}\n[core]\n\tfsmonitor = {touch}\n\thooksPath = {}\n[url \"/nowhere/\"]\n\tinsteadOf = /\n", world.address("odd/.git/hooks")));
    holds(&world.wave("app", &["update", "--accept"]), true, &["+ odd@1 1.0.0"]);
    holds(&world.wave("app", &["update", "odd"]), true, &["`odd` 1.0.0 is the newest version"]);
    holds(&world.wave("app", &["vendor"]), true, &[]);
    assert_eq!(world.wave("app", &["run"]), (true, "100\n".into()));
    assert_eq!(world.read("app/vendor/odd@1/left_out"), "$Id$\n");
    assert!(!Path::new(&ran).exists());
}

/// What is no address or no version never reaches git.
#[test]
fn only_addresses_and_versions_reach_git() {
    let world = World::new("addresses");
    world.program(&[]);
    // One that would leave a trace, if anybody ran it.
    let trace = format!("ext::sh -c touch% {}", world.address("ran"));
    for (address, version, says) in [
        ("--upload-pack=touch", "1.0.0", "usage"), (&*trace, "1.0.0", "is no address of a package"), ("git@example.com:a/b", "1.0.0", "is no address of a package"),
        ("http://example.com/a", "1.0.0", "is no address of a package"), ("https://me:word@example.com/a", "1.0.0", "names a user or a password"),
        ("ssh://-oProxyCommand=touch/a", "1.0.0", "is no address of a package"), ("/nowhere/at/all", "1.0", "is no version"), ("/nowhere/at/all", "1.0.0:refs/x", "is no version"),
        ("/nowhere/at/all", "1.0.0", "there is no version 1.0.0"),
    ] {
        holds(&world.wave("app", &["add", address, version]), false, &[says]);
    }
    assert!(!world.0.join("ran").exists());
}
