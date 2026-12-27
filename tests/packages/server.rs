//! `wave ci`, as SPEC.md has it under "On a build server".

use super::fetched::{World, holds};
use std::collections::BTreeMap;
use std::path::PathBuf;

const STEPS: [&str; 6] = ["lock", "layout", "check", "compiled", "build", "promise"];

const APP: &str = "import low\n\nextern \"c\" fn three() -> c_int needs { ffi }\n\nextern \"c\" fn four() -> c_int needs { ffi }\n\npub fn twice(n: i64) -> i64 needs {} {\n    return n * 2\n}\n\npub fn of_c() -> i64 needs { ffi } { i64(four()) + low.which() }\n\npub extern fn shown() -> i64 needs {} { 1 }\n\ntest \"twice\" { assert twice(2) == 4 }\n\ntest \"of C\" { assert three() == 3 }\n\ntest \"last\" { assert twice(3) == 6 }\n";
const MAIN: &str = "import app\nimport term\n\nfn main() needs { alloc, io.term, ffi } { term.print(\"{app.of_c()}\") }\n";
const C: &str = "#include <stdio.h>\n#include <stdlib.h>\n#include <signal.h>\n#include <unistd.h>\n#include \"own.h\"\nint three(void) { return 3; }\nint four(void) { return 4; }\n";

/// A package with a dependency, C of its own, a program, a library, an example and a `spec.lock`: all that `wave ci` looks at.
fn full(name: &str) -> World {
    let world = World::new(name);
    world.release("low", "1.0.0", &[]);
    world.release("low", "1.1.0", &[]);
    let settings = world.settings("app", "1.0.0", "\"alloc\", \"io.term\", \"ffi\"", &[("low 1.0.0", "")]);
    world.write("app/wave.toml", &(settings + "\n[c]\nlibrary = \"own\"\nheaders = [\"own.h\"]\nsources = [\"own.c\"]\n"));
    world.write("app/own.h", "int three(void);\nint four(void);\n");
    for (path, text) in [("own.c", C), ("app.wave", APP), ("main.wave", MAIN), ("examples/one.wave", "import app\n\ntest \"one\" { assert app.twice(1) == 2 }\n")] {
        world.write(&format!("app/{path}"), text);
    }
    holds(&world.wave("app", &["update", "--accept"]), true, &["was written"]);
    holds(&world.wave("app", &["accept"]), true, &["`spec.lock` has what"]);
    world
}

/// Every file of the package.
fn bytes(world: &World) -> BTreeMap<PathBuf, Vec<u8>> {
    let (mut folders, mut found) = (vec![world.0.join("app")], BTreeMap::new());
    while let Some(folder) = folders.pop() {
        for path in std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()) {
            if path.is_dir() { folders.push(path) } else { found.insert(path.clone(), std::fs::read(path).unwrap()); }
        }
    }
    found
}

/// What the end says of each step.
fn end(text: &str) -> Vec<&str> {
    text.lines().rev().skip_while(|l| !l.starts_with("promise ")).take(STEPS.len()).collect::<Vec<_>>().into_iter().rev().collect()
}

/// Changes of the full package: the file, what goes, what comes, the steps that fail for it, and what is told. A step
/// that did not run counts as one of them.
const WRONG: &[(&str, &str, &str, &str, &[&str])] = &[
    ("wave.toml", "version = \"1.0.0\", needs", "version = \"1.1.0\", needs", "lock check compiled build promise", &["`wave.lock` does not fit `wave.toml`", "+ low@1 1.1.0"]),
    ("wave.lock", "content = \"", "content = \"0", "lock check compiled build promise", &["wave.lock:"]),
    ("app.wave", "return n * 2", "return n*2", "layout", &["app.wave:8: `wave fmt` would change this file"]),
    ("app.wave", "return n * 2", "return n * ", "layout check compiled build promise", &["app.wave:"]),
    // A program whose test fails can be built all the same, and the test fails there as well.
    ("examples/one.wave", "== 2", "== 3", "check", &["examples/one.wave:3:1: E0613", "examples and tests: 4, with 1 that failed in `check` already"]),
    ("app.wave", "three() == 3", "three() == 4", "compiled", &["trap: this assertion is false", "app.wave:17: test of C goes wrong when it is compiled: exit 101"]),
    // An array of 4 has no fifth, which only a sanitizer sees.
    ("own.c", "return 3;", "volatile int i = 4; char *a = malloc(4); a[i] = 3; int n = a[i]; free(a); return n;", "compiled", &["heap-buffer-overflow", "test of C goes wrong when it is compiled"]),
    // Each test has a process of its own, so those around this one run.
    ("own.c", "return 3;", "exit(0);", "compiled", &["app.wave:17: test of C ended the program with exit code 0 before it was through"]),
    // One that ends the runner, too, has not passed, nor has the one behind it.
    ("own.c", "return 3;", "kill(getppid(), 9); for (;;) sleep(1);", "compiled", &["app.wave:17: test of C was running when the program with the examples and tests ended with signal: 9", "not run, since", ": test last"]),
    // Only the program calls it.
    ("own.c", "int four(void) { return 4; }", "", "build", &["has the C function `four`"]),
    ("app.wave", "needs {} {\n    return n * 2", "needs { alloc } {\n    return n * 2", "promise", &["weakened app.twice needs `alloc` is new", "wave accept"]),
];

#[test]
fn each_step_of_ci_fails_for_its_reason_and_changes_nothing() {
    let world = full("server");
    let right = world.wave("app", &["ci"]);
    holds(&right, true, &["`wave.lock` has 1 package", "layout    fine: 3 files", "check     fine: examples and tests: 4", "compiled  fine: examples and tests: 4\n", "the program and the library"]);
    assert!(end(&right.1).iter().zip(STEPS).all(|(line, step)| line.starts_with(&format!("{step:<8}  fine: "))), "{}", right.1);
    // It starts no C, and says so once for all programs.
    assert_eq!(world.wave("app", &["check"]), (true, "1 test calls C, `wave ci` runs it\n".into()));
    let mut wrong = Vec::new();
    for (path, from, to, failed, says) in WRONG {
        let (path, before) = (format!("app/{path}"), world.read(&format!("app/{path}")));
        assert_eq!(before.matches(from).count(), 1, "{from}");
        world.write(&path, &before.replace(from, to));
        let files = bytes(&world);
        let (ok, got) = world.wave("app", &["ci"]);
        let not: Vec<&str> = end(&got).into_iter().filter(|l| !l.contains(" fine: ")).map(|l| l.split(' ').next().unwrap()).collect();
        if ok || not.join(" ") != *failed || !says.iter().all(|s| got.contains(s)) || bytes(&world) != files {
            wrong.push(format!("{from:?} -> {to:?} in {path}: {got}"));
        }
        world.write(&path, &before);
    }
    super::report(wrong);
    holds(&world.wave("app", &["vendor"]), true, &[]);
    holds(&world.wave("app", &["ci"]), true, &[]);
    let copy = bytes(&world).into_keys().find(|p| p.ends_with("low.wave")).unwrap();
    // It is there to be read only.
    std::fs::remove_file(&copy).unwrap();
    std::fs::write(copy, "pub fn which() -> i64 needs {} {\n    return 0\n}\n").unwrap();
    holds(&world.wave("app", &["ci"]), false, &["is not what `wave.lock` names", "lock      failed: 1 finding"]);
}

#[test]
fn ci_has_a_plain_answer_where_there_is_little() {
    let world = World::new("server_little");
    world.write("app/wave.toml", &world.settings("app", "1.0.0", "", &[]));
    world.write("app/main.wave", "fn main() needs {} { }\n");
    holds(&world.wave("app", &["ci"]), true, &["compiled  fine: there are no examples and no tests", "build     fine: the program\n", "there is no `spec.lock`"]);
    std::fs::rename(world.0.join("app/main.wave"), world.0.join("app/app.wave")).unwrap();
    world.write("app/app.wave", "pub fn one() -> i64 needs {} { 1 }\n");
    holds(&world.wave("app", &["ci"]), true, &["build     fine: there is nothing to build"]);
    // Broken settings are a finding, and what needs none of them runs.
    world.write("app/wave.toml", "[package\n");
    holds(&world.wave("app", &["ci"]), false, &["wave.toml:1:", "lock      failed: 1 finding", "layout    fine: 1 file", "check     not run, since `lock` failed"]);
    holds(&world.wave("home", &["ci"]), false, &["in no package"]);
    holds(&world.wave("app", &["ci", "app.wave"]), false, &["usage: "]);
}

#[cfg(unix)]
#[test]
fn what_a_test_has_started_ends_with_it() {
    let world = full("server_forks");
    let file = world.0.join("forked");
    let forks = |then: &str| {
        let _ = std::fs::remove_file(&file);
        let writes = format!("if (!fork()) {{ FILE *f = fopen(\"{0}~\", \"w\"); fprintf(f, \"%d\", getpid()); fclose(f); rename(\"{0}~\", \"{0}\"); for (;;) sleep(1); }} while (access(\"{0}\", 0)) usleep(1000); {then}", file.display());
        world.write("app/own.c", &C.replace("return 3;", &writes));
    };
    let is_gone = || {
        let pid = std::fs::read_to_string(&file).unwrap();
        // Whoever adopts it needs a moment to notice.
        (0..3000).any(|_| {
            std::thread::sleep(std::time::Duration::from_millis(10));
            !super::output(std::process::Command::new("ps").args(["-p", &pid])).0
        })
    };
    for (then, right) in [("return 3;", true), ("abort();", false)] {
        forks(then);
        holds(&world.wave("app", &["ci"]), right, &[]);
        assert!(is_gone(), "{then}");
    }
    forks("for (;;) sleep(1);");
    // As `nohup` starts it, so that only the second signal ends it.
    let mut ci = world.around("sh").args(["-c", "trap '' HUP; exec \"$0\" ci", env!("CARGO_BIN_EXE_wave")]).env("TMPDIR", &world.0).current_dir(world.0.join("app")).stdout(std::process::Stdio::null()).spawn().unwrap();
    while !file.exists() {
        assert!(ci.try_wait().unwrap().is_none());
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    for signal in ["-HUP", "-TERM"] {
        assert!(super::output(std::process::Command::new("kill").args([signal, &ci.id().to_string()])).0);
        std::thread::sleep(std::time::Duration::from_millis(100));
    }
    assert_eq!(std::os::unix::process::ExitStatusExt::signal(&ci.wait().unwrap()), Some(15));
    assert!(is_gone());
}

#[test]
fn a_test_that_c_ends_has_not_passed() {
    let world = full("server_by_hand");
    world.write("app/own.c", &C.replace("return 3;", "exit(0);"));
    holds(&world.wave("app", &["build", "app.wave", "--tests", "-o", "tests"]), true, &[]);
    holds(&super::output(world.around(world.0.join("app/tests").to_str().unwrap()).env_remove("WAVE_CASES")), false, &["app.wave:17: test of C ended the program with exit code 0 before it was through"]);
}

/// The word, what is printed while commands are off, and the commands after it.
fn on_github(world: &World) -> (String, String, Vec<String>) {
    let out = world.around(env!("CARGO_BIN_EXE_wave")).arg("ci").env("GITHUB_ACTIONS", "true").env("GITHUB_WORKSPACE", &world.0).current_dir(world.0.join("app")).output().unwrap();
    // GitHub reads both, so what a second stream brings could come before the first command.
    assert!(!out.status.success() && out.stderr.is_empty());
    let text = String::from_utf8(out.stdout).unwrap();
    let (first, rest) = text.split_once('\n').unwrap();
    let word = first.strip_prefix("::stop-commands::").unwrap().to_string();
    let (off, on) = rest.split_once(&format!("\n::{word}::\n")).unwrap();
    assert!(word.len() == 32 && !off.contains(&word) && !on.contains(&word), "{text}");
    (word, off.into(), on.lines().map(String::from).collect())
}

#[test]
fn nothing_in_a_package_is_a_command_for_github() {
    let world = full("server_hostile");
    // A line of its own, a legacy command, results like that of a test, and no end of the line.
    let prints = "puts(\"::set-output name=a::b\\r\\n##[error]no\\napp.wave:15: ::error::no went wrong: exit 9\\nelse.wave:1: x went wrong: exit 1\"); printf(\"::error::last\"); fflush(stdout); return 4;";
    world.write("app/own.c", &C.replace("return 3;", prints));
    let (word, off, on) = on_github(&world);
    assert!(off.starts_with("::set-output name=a::b") && off.contains("::error::last"), "{off}");
    let c_fails = "::error file=app/app.wave,line=17,col=1::test of C goes wrong when it is compiled: exit 101";
    assert_eq!(on, [c_fails]);
    // Names of files and what an assertion shows.
    let name = "examples/a,b:c%0A::d.wave";
    world.write(&format!("app/{name}"), "test \"words\" {\n    let a = \"100%\\n::set-output name=a::b\"\n    assert a == \"b\"\n}\n");
    let (other, off, on) = on_github(&world);
    assert!(word != other && off.contains("\n::set-output name=a::b"), "{off}");
    assert_eq!(on, ["::error file=app/examples/a%2Cb%3Ac%250A%3A%3Ad.wave,line=1,col=1::E0613 this test failed: line 3: this assertion is false: the sides are 100%25%0A::set-output name=a::b and b", c_fails]);
}
