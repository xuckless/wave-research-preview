//! What `wave build` does with C that is not ours: `wave.toml`, headers and libraries.

use super::*;
use std::io::Write;

/// The files of `dir` with that ending.
pub fn listed(dir: &str, end: &str) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(dir)).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == end)).collect();
    found.sort();
    found
}

/// The second word of a file, which need not be a text.
fn code(path: &Path) -> String {
    String::from_utf8_lossy(&std::fs::read(path).unwrap()).split_whitespace().nth(1).unwrap().to_string()
}

/// The codes that a program shows only when it is built.
pub fn codes() -> Vec<String> {
    [listed("tests/settings", "toml"), programs("tests/headers")].concat().iter().map(|p| code(p)).collect()
}

/// Builds a program that does nothing beside `toml`, with an extern so that its headers are read, and beside `lib` with C files that are fine and others that are not.
fn beside(toml: &Path) -> (bool, String) {
    let around = Path::new(env!("CARGO_TARGET_TMPDIR")).join("settings").join(toml.file_stem().unwrap());
    let _ = std::fs::remove_dir_all(&around);
    let folder = around.join("folder");
    std::fs::create_dir_all(folder.join("lib")).unwrap();
    for file in listed("tests/settings/lib", "c").into_iter().chain(listed("tests/settings/lib", "h")) {
        std::fs::copy(&file, folder.join("lib").join(file.file_name().unwrap())).unwrap();
    }
    std::fs::write(around.join("outside.h"), "int outside(void);\n").unwrap();
    std::fs::write(around.join("outside.c"), "int outside(void) { return 1; }\n").unwrap();
    std::os::unix::fs::symlink("../../outside.c", folder.join("lib/linked.c")).unwrap();
    std::fs::copy(toml, folder.join("wave.toml")).unwrap();
    std::fs::write(folder.join("main.wave"), "extern \"c\" fn abs(n: c_int) -> c_int needs { ffi }\nfn main() needs {} { }\n").unwrap();
    let done = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(folder.join("main.wave")).arg("-o").arg(folder.join("main")));
    let left: Vec<_> = std::fs::read_dir(&folder).unwrap().map(|f| f.unwrap().file_name().into_string().unwrap()).filter(|f| f.contains(".parts")).collect();
    assert!(left.is_empty(), "{left:?} stayed behind");
    done
}

#[test]
fn wrong_settings_are_refused_with_their_code() {
    all_of(&listed("tests/settings", "toml"), |p| {
        let want = code(p);
        let (ok, text) = beside(p);
        let right = if want == "nothing" { ok && text.is_empty() } else { !ok && text.lines().next().is_some_and(|l| l.contains("wave.toml:") && l.contains(&format!(": {want} "))) };
        (!right).then(|| format!("{}: wanted {want}, got: {text}", p.display()))
    });
    let (ok, text) = beside(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/explain/E0810.toml"));
    assert!(ok, "{text}");
}

/// The code is that of the first thing said, or `nothing`. Only what C knows is asked for here, so nothing is linked.
#[test]
fn every_extern_is_compared_with_its_header() {
    all_of(&programs("tests/headers"), |p| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("header-{}.c", p.file_stem().unwrap().to_str().unwrap()));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(p).arg("-o").arg(out));
        let want = code(p);
        // In a program of several files it is the imported one that is wrong.
        let file = if several(p) { "geo/points.wave:" } else { "" };
        // Where the name is wrong, nothing else is said of the function.
        let of_name = p.file_stem().unwrap().to_str().unwrap().starts_with("name_");
        let findings = text.lines().filter(|l| !l.starts_with(' ')).collect::<Vec<_>>();
        let right = if want == "nothing" { ok && text.is_empty() } else { !ok && findings[0].contains(&format!(": {want} ")) && findings[0].contains(file) && (findings.len() == 1 || !of_name) };
        (!right).then(|| format!("{}: wanted {want}, got: {text}", p.display()))
    });
    for fine in ["E0811", "E0812", "E0813/E0813"] {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("header-{}.c", &fine[..5]));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["build"]).arg(wave(&format!("tests/explain/{fine}"))).arg("--tests").arg("-o").arg(out));
        assert!(ok, "{fine}: {text}");
    }
}

/// `check` and `run` read it too, and a record for agents says which file is meant.
#[test]
fn settings_are_read_by_every_command() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("settings-read");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.wave"), "fn main() needs {} { }\n").unwrap();
    std::fs::write(folder.join("wave.toml"), "[target.board]\n").unwrap();
    for words in [&["check"][..], &["check", "--json"], &["run"]] {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(words).arg(folder.join("main.wave")));
        assert!(!ok && text.contains("E0001") && text.contains("wave.toml") && text.contains("not in 0.3: `[target.board]`"), "{words:?}: {text}");
    }
}

/// Most have C of their own beside them, which `wave.toml` lists. That of `layout` compares each field with what the program
/// passed.
#[test]
fn real_c_finds_what_it_expects() {
    all_of(&["absent", "layout", "modules", "owned", "pointers", "stack"].iter().flat_map(|n| [(n, &["--sanitize"][..]), (n, &[])]).collect::<Vec<_>>(), |(name, how)| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", how.len()));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave(&format!("tests/c/{name}/{name}"))).arg("-o").arg(&out).args(*how));
        if !ok {
            return Some(text);
        }
        let done = Command::new(&out).output().unwrap();
        (done.status.code() != Some(0)).then(|| format!("{name} {how:?}: {done:?}"))
    });
}

/// The example finds in the system all that it calls, and has no C of its own.
#[test]
fn sqlite_counts_words() {
    let tried = Command::new("sh").args(["-c", "echo '#include <sqlite3.h>\nint main(void) { return !sqlite3_libversion_number(); }' | clang -x c - -lsqlite3 -o \"$0\""]).arg(Path::new(env!("CARGO_TARGET_TMPDIR")).join("has-sqlite")).output().unwrap();
    if !tried.status.success() {
        // Past what the test harness keeps to itself.
        return writeln!(std::io::stderr(), "skipped: examples/sqlite, because there is no SQLite to compile with").unwrap();
    }
    all_of(&[&["--sanitize"][..], &[]], |how| {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("sqlite-{}", how.len()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("examples/sqlite/sqlite")).arg("-o").arg(folder.join("sqlite")).args(*how));
        if !ok {
            return Some(text);
        }
        let run = |file: &str| {
            let done = Command::new(folder.join("sqlite")).arg(folder.join(file)).stdin(std::fs::File::open(HELLO).unwrap()).output().unwrap();
            (done.status.code(), String::from_utf8(done.stdout).unwrap() + &String::from_utf8_lossy(&done.stderr))
        };
        let (first, second, nowhere) = (run("words.db"), run("words.db"), run("no/such/words.db"));
        let right = first == (Some(0), "the: 2\nand: 1\ncat: 1\ndog: 1\n".into()) && second == (Some(0), "the: 4\nand: 2\ncat: 2\ndog: 2\n".into())
            && nowhere.0 == Some(1) && nowhere.1.starts_with("no_file(");
        (!right).then(|| format!("{how:?}: {first:?} {second:?} {nowhere:?}"))
    });
}
