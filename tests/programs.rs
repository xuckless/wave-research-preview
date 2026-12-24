//! Every program under `tests/` and `examples/`, through the built `wave` command.

use std::path::{Path, PathBuf};
use std::process::Command;

fn programs(dir: &str) -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut found: Vec<PathBuf> = std::fs::read_dir(root).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "wave")).collect();
    found.sort();
    assert!(!found.is_empty(), "no programs in {dir}");
    found
}

fn output(command: &mut Command) -> (bool, String) {
    let out = command.output().unwrap();
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
}

fn check(path: &Path) -> (bool, String) {
    output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("check").arg(path))
}

fn report(wrong: Vec<String>) {
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// Examples that use what the spec lists under "Later". They must be refused by name.
const LATER: &[&str] = &["blink", "client", "echo"];

fn is_later(p: &Path) -> bool {
    p.parent().unwrap().ends_with("examples") && LATER.contains(&p.file_stem().unwrap().to_str().unwrap())
}

#[test]
fn later_examples_are_refused_as_later() {
    let wrong = programs("examples").into_iter().filter(|p| is_later(p)).map(|p| (check(&p), p)).filter(|((ok, text), _)| *ok || text.lines().any(|l| !l.contains(": E0001 ")));
    report(wrong.map(|((_, text), p)| format!("{}: {text}", p.display())).collect());
}

#[test]
fn good_programs_are_accepted() {
    let all = ["tests/run", "examples"].into_iter().flat_map(programs).filter(|p| !is_later(p));
    report(all.filter_map(|p| Some(check(&p)).filter(|(ok, _)| !ok).map(|(_, text)| format!("{}: {text}", p.display()))).collect());
}

/// The first line of a rejected program is `// CODE why`.
#[test]
fn bad_programs_are_rejected_with_their_code() {
    let wrong = programs("tests/reject").into_iter().filter_map(|p| {
        let src = std::fs::read_to_string(&p).unwrap();
        let code = src.split_whitespace().nth(1).unwrap().to_string();
        let (ok, text) = check(&p);
        (ok || !text.contains(&format!(": {code} "))).then(|| format!("{}: wanted {code}, got: {text}", p.display()))
    });
    report(wrong.collect());
}

/// The first line is `// WORD why`: the only kind of remark that `check` makes, or `nothing`.
#[test]
fn remarks_are_made_where_due() {
    let wrong = programs("tests/remark").into_iter().filter_map(|p| {
        let src = std::fs::read_to_string(&p).unwrap();
        let word = src.split_whitespace().nth(1).unwrap().to_string();
        let (ok, text) = check(&p);
        let right = if word == "nothing" { text.is_empty() } else { !text.is_empty() && text.lines().all(|l| l.contains(&format!(": {word} "))) };
        (!ok || !right).then(|| format!("{}: wanted {word}, got: {text}", p.display()))
    });
    report(wrong.collect());
}

/// `tools/parse.py` was written separately from the same grammar.
#[test]
fn both_parsers_agree() {
    let wrong = ["tests/run", "tests/reject", "examples"].into_iter().flat_map(programs).filter_map(|p| {
        let (python, said) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tools/parse.py")).arg(&p));
        let (_, text) = check(&p);
        (python == text.contains(": E0002 ")).then(|| format!("{}: python: {said} rust: {text}", p.display()))
    });
    report(wrong.collect());
}

/// An error code nobody can trigger is either untested or dead.
#[test]
fn every_code_has_a_bad_program() {
    let read = |p: PathBuf| std::fs::read_to_string(p).unwrap();
    let tested: String = programs("tests/reject").into_iter().map(|p| read(p).lines().next().unwrap().to_string() + "\n").collect();
    let files = ["src", "src/interp"].into_iter().flat_map(|d| std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(d)).unwrap());
    let source: String = files.map(|f| f.unwrap().path()).filter(|p| p.is_file()).map(read).collect();
    let codes = source.split("\"E").skip(1).filter_map(|s| s.split('"').next()).filter(|c| c.len() == 4 && c.bytes().all(|b| b.is_ascii_digit()));
    report(codes.filter(|c| !tested.contains(&format!("E{c}"))).map(|c| format!("E{c} has no program in tests/reject")).collect());
}

/// Options, a program under `tests/options`, whether it passes, and the code of each remark in order.
const OPTIONS: &[(&[&str], &str, bool, &[&str])] = &[
    (&[], "clamp", true, &[]),
    (&["--mutate"], "clamp", true, &["unspecified", "notices", "notices", "notices", "survived", "survived"]),
    (&["--fuzz"], "clamp", false, &["E0614"]),
    (&["--fuzz", "--seed", "7"], "clamp", false, &["E0614"]),
    (&["--mutate"], "unreached", true, &["untested", "untested"]),
    (&["--fuzz"], "unreached", true, &["untested", "untested"]),
];

#[test]
fn options_report_what_they_should() {
    let wrong = OPTIONS.iter().filter_map(|(options, program, passes, words)| {
        let path = format!("{}/tests/options/{program}.wave", env!("CARGO_MANIFEST_DIR"));
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("check").args(*options).arg(path));
        let said: Vec<&str> = text.lines().filter(|l| !l.starts_with(' ')).filter_map(|l| l.split(' ').nth(1)).collect();
        (ok != *passes || said != *words).then(|| format!("{options:?} {program}: {text}"))
    });
    report(wrong.collect());
}

const HELLO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/hello.txt");

const SIZES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/sizes.txt");

/// Program, arguments, what it prints, and its exit code.
const RUNS: &[(&str, &[&str], &str, i32)] = &[
    ("examples/account", &[], "Sam has 300 cents left\n", 0),
    ("examples/calc", &["2 + 3 * (4 - 1)"], "11\n", 0),
    ("examples/calc", &["-(8 / 2) - -1"], "-3\n", 0),
    ("examples/calc", &["1 / (2 - 2)"], "error: div_by_zero\n", 0),
    ("examples/calc", &["2 $ 3"], "error: bad_char(36, 2)\n", 0),
    ("examples/calc", &["(1"], "error: unexpected_end\n", 0),
    ("examples/calc", &["9223372036854775807 + 1"], "", 101),
    ("examples/calc", &[], "usage: calc <expr>\n", 0),
    ("examples/words", &[HELLO], "the: 2\ncat: 1\nand: 1\ndog: 1\n", 0),
    ("examples/words", &["/does/not/exist"], "cannot read /does/not/exist: not_found\n", 0),
    ("examples/usage", &[SIZES, "size", "40"], "/ 219\n  src 210\n    check.rs 120\n    flow.rs 60\n", 0),
    ("examples/usage", &[SIZES, "depth", "1"], "/ 219\n  src 210\n  README.md 9\n", 0),
    ("examples/usage", &[HELLO, "depth", "1"], "bad_line(1)\n", 0),
    ("examples/merge", &["/does/not/exist", HELLO], "nothing written: bad_number(1)\n", 0),
    ("examples/merge", &["/does/not/exist", "/nor/this"], "nothing written: not_found\n", 0),
    ("tests/run/bodies", &[], "1 -2 red\n", 0),
    ("tests/run/audit_release", &[], "-1\n", 0),
];

#[test]
fn programs_print_what_they_should() {
    let wrong = RUNS.iter().filter_map(|(program, args, prints, code)| {
        let path = format!("{}/{program}.wave", env!("CARGO_MANIFEST_DIR"));
        let out = Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(path).args(*args).output().unwrap();
        let printed = String::from_utf8_lossy(&out.stdout);
        (printed != *prints || out.status.code() != Some(*code)).then(|| format!("{program} {args:?}: printed {printed:?}, exit {:?}, {}", out.status.code(), String::from_utf8_lossy(&out.stderr)))
    });
    report(wrong.collect());
}
