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
    [listed("tests/settings", "toml"), programs("tests/headers"), listed("tests/c/missed", "toml")].concat().iter().map(|p| code(p)).collect()
}

/// Builds a program that does nothing beside `toml`, with an extern so that its headers are read, and beside `lib` with C files that are fine and others that are not.
#[cfg(unix)]
fn beside(toml: &Path) -> (bool, String) {
    let around = Path::new(env!("CARGO_TARGET_TMPDIR")).join("settings").join(toml.file_stem().unwrap());
    let _ = std::fs::remove_dir_all(&around);
    let folder = around.join("folder");
    std::fs::create_dir_all(folder.join("lib")).unwrap();
    for file in listed("tests/settings/lib", "c").into_iter().chain(listed("tests/settings/lib", "h")).chain(listed("tests/settings/lib", "S")) {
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

#[cfg(unix)]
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
    all_of(&["absent", "hook", "layout", "modules", "owned", "pointers", "shared", "stack"].iter().flat_map(|n| [(n, &["--sanitize"][..]), (n, &[]), (n, &["--sanitize", "--pieces"])]).collect::<Vec<_>>(), |(name, how)| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", how.len()));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave(&format!("tests/c/{name}/{name}"))).arg("-o").arg(&out).args(*how));
        if !ok {
            return Some(text);
        }
        let done = Command::new(&out).output().unwrap();
        (done.status.code() != Some(0)).then(|| format!("{name} {how:?}: {done:?}"))
    });
}

/// What the C beside a program is made of, and around it: what is changed, and what the program prints from then on. Clang
/// names a header, but not one that hides it, nor what assembly reads, nor what it is told by its surroundings.
const MADE_OF: &[(&str, &str, &str, &str)] = &[
    ("nothing", "wave.toml", TOML, "1 1 0 0 1 0 0\n"),
    ("a source", "c/part.c", "#include \"part.h\"\nint part(void) { return PART + 1; }\n", "2 1 0 0 1 0 0\n"),
    ("a header", "c/part.h", "#include \"inner.h\"\n#define PART (INNER * 10)\n", "11 1 0 0 1 0 0\n"),
    ("a header of a header", "c/inner.h", "#define INNER 2\n", "21 1 0 0 1 0 0\n"),
    ("a header of the package that the system has too, in quotes and in angles", "system.h", "#define SYSTEM 5\n", "21 5 0 0 5 0 0\n"),
    ("a header that is asked for", "maybe.h", "", "21 5 1 0 5 0 0\n"),
    ("what assembly reads", "data.bin", "\x07", "21 5 1 7 5 0 0\n"),
    ("a header in angles", "c/own.h", "#define OWN 9\n", "21 5 1 7 95 0 0\n"),
    ("a header of assembly", "c/asm.h", "#define KEPT 4\n", "21 5 1 7 95 4 0\n"),
    ("what a file of assembly reads", "read.bin", "\x06", "21 5 1 7 95 4 6\n"),
];
const DECLARED: &str = "int part(void);\nint of_system(void);\nint maybe(void);\nint of_data(void);\nint angled(void);\nint kept(void);\nint reads(void);\n";
const TOML: &str = "[c]\nlibrary = \"part\"\nheaders = [\"c/part.h\"]\nsources = [\"c/part.c\", \"c/system.c\", \"c/maybe.c\", \"c/data.c\", \"c/angled.c\", \"c/kept.S\", \"c/reads.S\"]\n";

/// Whatever a change is in, the next build has it. What Clang reads from the system and is told by it counts as well.
#[test]
fn changed_c_is_compiled_again() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("made-of-{}", std::process::id()));
    let (folder, system) = (dir.join("folder"), dir.join("system"));
    let write = |path: PathBuf, text: &str| {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write(folder.join("wave.toml"), TOML);
    write(folder.join("c/inner.h"), "#define INNER 1\n");
    write(folder.join("c/part.h"), &("#include \"inner.h\"\n#define PART INNER\n".to_string() + DECLARED));
    write(folder.join("c/part.c"), "#include \"part.h\"\nint part(void) { return PART; }\n");
    write(folder.join("c/system.c"), "#include <stdint.h>\n#include \"system.h\"\n#ifdef MORE\nint of_system(void) { return MORE; }\n#else\nint of_system(void) { return SYSTEM; }\n#endif\n");
    write(folder.join("c/maybe.c"), "#if __has_include(\"maybe.h\")\nint maybe(void) { return 1; }\n#else\nint maybe(void) { return 0; }\n#endif\n");
    write(folder.join("c/data.c"), "__asm__(\".data\\n.globl \" NAME \"\\n\" NAME \":\\n.incbin \\\"data.bin\\\"\\n.text\\n\");\nextern const unsigned char data[];\nint of_data(void) { return data[0]; }\nextern const unsigned char kept_byte[], read_byte[];\nint kept(void) { return kept_byte[0]; }\nint reads(void) { return read_byte[0]; }\n".replace("NAME", if cfg!(target_os = "macos") { "\"_data\"" } else { "\"data\"" }).as_str());
    write(folder.join("c/angled.c"), "#include <c/own.h>\n#include <system.h>\nint angled(void) { return OWN * 10 + SYSTEM; }\n");
    write(folder.join("c/own.h"), "#define OWN 0\n");
    write(folder.join("data.bin"), "\0");
    let bytes = |name: &str, says: &str| format!("#include \"asm.h\"\n#ifdef __APPLE__\n#define NAME _{name}\n#else\n#define NAME {name}\n#endif\n.data\n.globl NAME\nNAME:\n{says}\n");
    write(folder.join("c/asm.h"), "#define KEPT 0\n");
    write(folder.join("c/kept.S"), &bytes("kept_byte", ".byte KEPT"));
    // Clang takes the names of directives in capitals too.
    write(folder.join("c/reads.S"), &bytes("read_byte", ".INCBIN \"read.bin\""));
    write(folder.join("read.bin"), "\0");
    write(system.join("system.h"), "#define SYSTEM 1\n");
    let names = ["part", "of_system", "maybe", "of_data", "angled", "kept", "reads"];
    let externs: String = names.iter().map(|n| format!("extern \"c\" fn {n}() -> c_int needs {{ ffi }}\n")).collect();
    let calls: Vec<String> = names.iter().map(|n| format!("{{{n}()}}")).collect();
    write(folder.join("main.wave"), &format!("import term\n{externs}fn main() needs {{ ffi, io.term, alloc }} {{ term.print(\"{}\") }}\n", calls.join(" ")));
    let prints = |more: &[(&str, &str)], how: &[&str]| {
        let mut build = Command::new(env!("CARGO_BIN_EXE_wave"));
        let (ok, text) = output(build.env("WAVE_CACHE", dir.join("cache")).env("C_INCLUDE_PATH", &system).envs(more.iter().copied()).arg("build").arg(folder.join("main.wave")).args(how).arg("-o").arg(folder.join("main")));
        if ok { output(&mut Command::new(folder.join("main"))).1 } else { text }
    };
    // The program and five of the sources, each with and without the sanitizers. Nobody knows what the assembly of the other two reads,
    // so there is no record of the whole either.
    prints(&[], &["--sanitize"]);
    prints(&[], &[]);
    assert_eq!(kept(&dir.join("cache")), 12);
    for (what, file, text, wanted) in MADE_OF {
        write(folder.join(file), &if *file == "c/part.h" { text.to_string() + DECLARED } else { text.to_string() });
        for how in [&[][..], &["--sanitize"]] {
            assert_eq!(prints(&[], how), *wanted, "after a change of {what}, {how:?}");
        }
    }
    std::fs::remove_file(folder.join("system.h")).unwrap();
    assert_eq!(prints(&[], &[]), "21 1 1 7 91 4 6\n", "after the header that hid another one is gone");
    write(system.join("system.h"), "#define SYSTEM 3\n");
    assert_eq!(prints(&[], &[]), "21 3 1 7 93 4 6\n", "after a change of a header of the system");
    assert_eq!(prints(&[("CCC_OVERRIDE_OPTIONS", "#+-DMORE=8")], &[]), "21 8 1 7 93 4 6\n", "after an option from around Clang");
    assert_eq!(prints(&[], &[]), "21 3 1 7 93 4 6\n", "without that option");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Changes to what the C below is made of, one after the other: which file, and its new text, where it leads if it is to be a link,
/// or nothing if it is to go. The folder `early` is searched before `late`, and both have a folder `deep` from the beginning, so
/// that neither of the two is newer after a change.
#[cfg(unix)]
const CHANGES: &[(&str, &str, Change)] = &[
    ("a header", "folder/own.h", Change::Text("#include <deep/found.h>\n#define OWN 2\n")),
    ("as many bytes", "folder/own.h", Change::Text("#include <deep/found.h>\n#define OWN 3\n")),
    ("only the time", "folder/own.h", Change::Text("#include <deep/found.h>\n#define OWN 3\n")),
    ("a header of the system", "late/deep/found.h", Change::Text("#define FOUND 2\n")),
    ("a new one that hides it", "early/deep/found.h", Change::Text("#define FOUND 3\n")),
    ("one of the package that hides both", "folder/deep/found.h", Change::Text("#define FOUND 4\n")),
    ("that one gone", "folder/deep/found.h", Change::Gone),
    ("the other one gone", "early/deep/found.h", Change::Gone),
    ("one that is only asked for", "late/deep/asked.h", Change::Text("")),
    ("one behind a macro that is hidden", "folder/c/computed.h", Change::Text("#define COMPUTED 2\n")),
    ("where a link leads", "folder/linked.h", Change::Link("two.h")),
    ("a link to a file with the same text", "folder/linked.h", Change::Link("three.h")),
    ("a link to the same text, outside", "folder/linked.h", Change::Link("../outside.h")),
    ("a link back", "folder/linked.h", Change::Link("one.h")),
    ("a source", "folder/c/one.c", Change::Text("int one(void) { return 7; }\n")),
];

#[cfg(unix)]
enum Change {
    Text(&'static str),
    Link(&'static str),
    Gone,
}

/// Whoever builds again gets the bytes that a build from nothing gives, whatever has changed. If nothing has, Clang reads no source.
#[cfg(unix)]
#[test]
fn c_that_is_kept_is_what_would_be_made() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("kept-c-{}", std::process::id()));
    let change = |file: &str, to: &Change| {
        let path = dir.join(file);
        let _ = std::fs::remove_file(&path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        match to {
            Change::Text(text) => std::fs::write(path, text).unwrap(),
            Change::Link(to) => symlink(to, path).unwrap(),
            Change::Gone => {}
        }
    };
    for (file, text) in [
        ("folder/wave.toml", "[c]\nlibrary = \"part\"\nheaders = [\"all.h\"]\nsources = [\"c/*.c\"]\n"),
        ("folder/all.h", "int whole(void);\nint one(void);\n"),
        ("folder/own.h", "#include <deep/found.h>\n#define OWN 1\n"),
        ("folder/computed.h", "#define COMPUTED 1\n"),
        ("folder/one.h", "#define LINKED 1\n"),
        ("folder/two.h", "#define LINKED 2\n"),
        ("folder/three.h", "#define LINKED 2\n"),
        ("outside.h", "#define LINKED 2\n"),
        ("folder/deep/other.h", ""),
        ("early/deep/other.h", ""),
        ("late/deep/found.h", "#define FOUND 1\n"),
        ("folder/c/one.c", "int one(void) { return 1; }\n"),
        ("folder/c/all.c", "#include \"own.h\"\n#define NAMED \"computed.h\"\n#include NAMED\n#include \"linked.h\"\n#if __has_include(<deep/asked.h>)\n#define ASKED 1\n#else\n#define ASKED 0\n#endif\n#ifndef MORE\n#define MORE 0\n#endif\nint whole(void) { return OWN * 10000 + FOUND * 1000 + COMPUTED * 100 + LINKED * 10 + ASKED + MORE; }\n"),
        ("folder/main.wave", "import term\nextern \"c\" fn whole() -> c_int needs { ffi }\nextern \"c\" fn one() -> c_int needs { ffi }\nfn main() needs { ffi, io.term, alloc } { term.print(\"{whole()} {one()}\") }\n"),
    ] {
        change(file, &Change::Text(text));
    }
    change("folder/linked.h", &Change::Link("one.h"));
    // A Clang that writes down what it is asked, and may add something.
    let (path, log) = (std::env::var_os("PATH").unwrap(), dir.join("log"));
    let real = std::env::split_paths(&path).map(|p| p.join("clang")).find(|p| p.is_file()).unwrap();
    let compiler = |more: &str| {
        change("bin/clang", &Change::Text(""));
        std::fs::write(dir.join("bin/clang"), format!("#!/bin/sh\nprintf '%s\\n' \"$*\" >> '{}'\nexec '{}' \"$@\" {more}\n", log.display(), real.display())).unwrap();
        std::fs::set_permissions(dir.join("bin/clang"), std::fs::Permissions::from_mode(0o755)).unwrap();
    };
    compiler("");
    let paths = std::env::join_paths([dir.join("bin")].into_iter().chain(std::env::split_paths(&path))).unwrap();
    let builds = |cache: &str, out: &str| {
        let out = dir.join(out);
        let _ = std::fs::remove_file(&out);
        let include = std::env::join_paths([dir.join("early"), dir.join("late")]).unwrap();
        let mut build = Command::new(env!("CARGO_BIN_EXE_wave"));
        build.env("WAVE_CACHE", dir.join(cache)).env("C_INCLUDE_PATH", include).env("PATH", &paths).arg("build").arg(dir.join("folder/main.wave")).arg("-o").arg(&out);
        (build, out)
    };
    // What it says, and the program if there is one. All are built under one name, since the linker of Apple signs it.
    let made = |cache: &str| {
        let (mut build, out) = builds(cache, "main");
        let said = output(&mut build);
        (said, std::fs::read(out).ok())
    };
    let _ = std::fs::remove_file(&log);
    let reads = || std::fs::read_to_string(&log).unwrap_or_default().lines().filter(|l| l.contains(".plain.d ")).count();
    let same = |what: &str| {
        // A file that is younger than a build is read again by the next one.
        std::thread::sleep(std::time::Duration::from_millis(50));
        let again = made("cache");
        let _ = std::fs::remove_dir_all(dir.join("fresh"));
        assert!(again == made("fresh"), "after a change of {what}: {:?}", again.0);
        if again.0.0 {
            let before = reads();
            assert!(made("cache") == again, "{what}, a second time");
            assert_eq!(reads(), before, "nothing has changed since {what}, and Clang reads the sources again");
        }
        again
    };
    let first = same("nothing");
    assert!(first.0.0, "{}", first.0.1);
    let mut last = first.1;
    for (what, file, to) in CHANGES {
        change(file, to);
        let now = same(what).1;
        let alike = ["only the time", "a link to a file with the same text"].contains(what);
        assert_eq!(now == last, alike, "{what}");
        last = now;
    }
    compiler("-DMORE=5");
    assert!(same("the compiler").1 != last);
    // Two at once, with something new for both.
    change("folder/one.h", &Change::Text("#define LINKED 9\n"));
    let both = [builds("cache", "a"), builds("cache", "b")].map(|(mut build, out)| (build.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).spawn().unwrap(), out));
    let printed = both.map(|(mut build, out)| {
        assert!(build.wait().unwrap().success());
        output(&mut Command::new(out)).1
    });
    assert_eq!(printed, ["32296 7\n", "32296 7\n"]);
    same("a header, seen by two builds");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// What `tests/c/hook/wrong.wave` prints for each word, and how it traps.
const HANDLERS: &[(&str, &str, &str)] = &[
    ("after", "", "24:11: trap: C called this while its context was in use, or after the call was over that lent it"),
    ("again", "", "29:11: trap: C called this while its context was in use, or after the call was over that lent it"),
    ("there", "", "24:11: trap: C called this on another thread than that of the call that lent its context"),
    ("mixed", "", "36:11: trap: C called this with the number of a hook that has another state"),
    ("works", "so far 4950\n5\n", ""),
    ("traps", "so far 4950\n", "55:5: trap: this assertion is false: the sides are 7 and 7"),
    ("deep", "so far 4950\n", "43:4: trap: the stack is full, in `deeper`"),
    // What is left of -1 in a child, which is what C gets there from a hook of the parent.
    ("forks", "255255\n", ""),
    ("ends", "2016\n", ""),
    ("jumps", "", "106:15: trap: C came back, and is still inside a function that it was lent a context for"),
    ("stuck", "", "waits in `recv` at 101:15; senders are held by the main task"),
    ("never", "", " trap: the program has ended, and C is still inside a handler of a closed `hook` after 5 seconds"),
];

/// Threads of C call handlers that print, start a loop on every core, trap and fill their stack, and C does what it may not.
#[test]
fn c_calls_back_as_it_may() {
    let program = |how: &[&str]| {
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("called-back-{}", how.len()));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/c/hook/wrong")).args(how).arg("-o").arg(&out));
        assert!(ok, "{text}");
        out
    };
    let made = [program(&[]), program(&["--pieces"])];
    all_of(&made.iter().flat_map(|program| HANDLERS.iter().map(move |h| (program, h))).collect::<Vec<_>>(), |(program, (word, prints, says))| {
        let done = Command::new(program).arg(word).output().unwrap();
        let (out, said) = (String::from_utf8_lossy(&done.stdout), String::from_utf8_lossy(&done.stderr));
        let right = done.status.code() == Some(if says.is_empty() { 0 } else { 101 }) && out == *prints && said.trim_end().ends_with(says) && says.is_empty() == said.is_empty();
        (!right).then(|| format!("{word}: {done:?}"))
    });
}

/// Two timers on threads of C, whose ticks come in any order. The window is only built, since it would come up on the screen.
#[test]
fn examples_hear_of_c() {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("timers");
    let made = |name: &str| output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave(&format!("examples/{name}/{name}"))).args(["--sanitize", "-o"]).arg(&out));
    if cfg!(target_os = "macos") {
        let (ok, text) = made("window");
        assert!(ok, "{text}");
    }
    let (ok, text) = made("timers");
    assert!(ok, "{text}");
    let (ok, text) = output(&mut Command::new(&out));
    let of = |name: &str| text.lines().filter_map(|l| l.strip_prefix(name)?.strip_prefix(' ')?.parse::<usize>().ok()).collect::<Vec<_>>();
    let (quick, slow) = (of("quick"), of("slow"));
    assert!(ok && quick.len() + slow.len() == 10 && [&quick, &slow].iter().all(|all| all.iter().copied().eq(0..all.len())), "{text}");
}

/// What the linker says comes first and whole, and then where the name comes from: an `extern`, or a file of C.
#[test]
fn what_the_linker_misses_has_a_place() {
    all_of(&[&[][..], &["--sanitize"]], |how| {
        // Both run at once, and what is built for one processor lies beside the program.
        let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("missed{}", how.len()));
        let done = Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/c/missed/missed")).arg("-o").arg(&out).args(*how).output().unwrap();
        let (said, ours) = (String::from_utf8_lossy(&done.stderr), String::from_utf8_lossy(&done.stdout));
        let places: Vec<&str> = ours.lines().filter(|l| l.contains(": E0814 ")).collect();
        let right = done.status.code() == Some(1) && ["missed_one", "elsewhere", "clang"].iter().all(|word| said.contains(word)) && !said.contains("E0814")
            && matches!(places[..], [first, second] if first.contains("missed.wave:1:15: ") && first.contains("`missed_one`") && second.contains("wave.toml:5:12: ") && second.contains("`missed.c` uses `elsewhere`"));
        (!right).then(|| format!("{how:?}: {said}\n{ours}"))
    });
}

/// What a program says when C crashes it, and mistakes in saying it that must be noticed.
#[test]
fn crashes_name_the_c_that_was_called() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/crash.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")));
    assert!(ok, "{text}");
}

/// What a library says of a crash below C, Python, Rust and Go, and what they say themselves.
#[test]
fn a_library_tells_of_a_crash_if_it_is_asked_to() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/tells.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")));
    assert!(ok, "{text}");
}

/// `src/hook.h` alone, with threads that call hooks while others close them, and mistakes that must be noticed.
#[test]
fn hooks_are_safe_whatever_c_does() {
    let (ok, text) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c/hooks.py")).env("WAVE", env!("CARGO_BIN_EXE_wave")));
    assert!(ok, "{text}");
}

/// The lowering that gives all tasks one thread at a time has none for what C wakes from another.
#[test]
fn threads_of_c_need_tasks_of_their_own() {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hook-threads");
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(wave("tests/c/hook/hook")).arg("--threads").arg("-o").arg(out));
    assert!(!ok && text.contains("not yet in the C backend: a `hook` with a `channel.sender` in its state"), "{text}");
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
