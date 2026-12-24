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
    ("tests/run/containers", &[], "a\nb\nd\ne\nf\ng\n", 0),
    ("tests/run/blocks", &["0"], "<\n(\ns\n0\n)\n,\n>\nd\n000a\n", 0),
    ("tests/run/blocks", &["1"], "<\n(\ns\n0\n)\n,\n>\nr\n<\n(\ns\n1\n)\n,\n>\nr\nd\n[a, b] 2\n", 0),
    ("tests/run/blocks", &["2"], "<\n(\ns\n0\n)\n(\ns\n0\n)\nk0\n,\n(\ns\n0\n)\n(\ns\n0\n)\nk1\n,\n>\nr\n<\n(\ns\n1\n)\n(\ns\n1\n)\nk0\n,\n(\ns\n1\n)\n(\ns\n1\n)\nk1\n,\n>\nr\nd\n[a, b] 8\n", 0),
    ("tests/run/blocks", &["3"], "<\n(\nf\ns\n0\n)\n,\n>\ne\nd\nbad\n", 0),
    ("tests/run/blocks", &["4"], "<\n(\nf\ns\n0\n)\n,\n>\ne\nd\nbad\n", 0),
    ("tests/run/blocks", &["5"], "<\n(\ns\n0\n)\n,\n>\nd\nouter\n", 0),
    ("tests/run/blocks", &["6"], "<\n(\ns\n0\n)\nn\n(\ns\n0\n)\nn\nk0\n,\n(\ns\n0\n)\nn\n(\ns\n0\n)\nn\nk1\n,\n>\nr\n<\n(\ns\n1\n)\nn\n(\ns\n1\n)\nn\nk0\n,\n(\ns\n1\n)\nn\n(\ns\n1\n)\nn\nk1\n,\n>\nr\nd\n[aokokokok, bokokokok] 8\n", 0),
    ("tests/run/bodies", &[], "1 -2 red\n", 0),
    ("tests/run/audit_release", &[], "-1\n", 0),
];

/// Programs that call C, which only a compiled one can.
const BUILT: &[(&str, &[&str], &str, i32)] = &[("tests/run/calls_c", &[], "5 65 true false 1024.0 [1, 7, 7, 4]\n", 3)];

fn wrong_output(command: &mut Command, (program, args, prints, code): &(&str, &[&str], &str, i32)) -> Option<String> {
    let out = command.args(*args).output().unwrap();
    let printed = String::from_utf8_lossy(&out.stdout);
    (printed != *prints || out.status.code() != Some(*code)).then(|| format!("{program} {args:?}: printed {printed:?}, exit {:?}, {}", out.status.code(), String::from_utf8_lossy(&out.stderr)))
}

fn wave(program: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(program).with_extension("wave")
}

/// Compiles with every check Clang has. The program itself fails when it leaves memory behind.
fn build(path: &Path, purpose: &str, extra: &[&str]) -> Result<PathBuf, String> {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-{purpose}", path.file_stem().unwrap().to_str().unwrap()));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(path).arg("-o").arg(&out).arg("--sanitize").args(extra));
    if ok { Ok(out) } else { Err(format!("{}: {text}", path.display())) }
}

/// Does `one` for each item, a few at a time, and collects what went wrong.
fn all_of<T: Sync>(items: &[T], one: impl Fn(&T) -> Option<String> + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || std::iter::from_fn(|| items.get(next.fetch_add(1, std::sync::atomic::Ordering::SeqCst))).filter_map(&one).collect::<Vec<_>>();
    report(std::thread::scope(|s| {
        let threads: Vec<_> = (0..3).map(|_| s.spawn(work)).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    }));
}

#[test]
fn programs_print_what_they_should() {
    report(RUNS.iter().filter_map(|run| wrong_output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(wave(run.0)), run)).collect());
}

#[test]
fn compiled_programs_print_the_same() {
    let runs: Vec<_> = RUNS.iter().chain(BUILT).enumerate().collect();
    all_of(&runs, |(i, run)| match build(&wave(run.0), &i.to_string(), &[]) {
        Ok(program) => wrong_output(&mut Command::new(program), run),
        Err(text) => Some(text),
    });
}

/// `check` has run them already, so a failure here is the compiler's.
#[test]
fn examples_and_tests_hold_when_compiled() {
    let all: Vec<PathBuf> = ["tests/run", "examples"].into_iter().flat_map(programs).filter(|p| !is_later(p)).collect();
    all_of(&all, |p| match build(p, "tests", &["--tests"]) {
        Ok(program) => Some(output(&mut Command::new(program))).filter(|(ok, _)| !ok).map(|(_, text)| text),
        Err(text) => Some(text),
    });
}

/// `tests/run/traps.wave` stops in every way there is. Interpreted and compiled, it says the same and exits alike.
#[test]
fn compiled_programs_trap_like_interpreted_ones() {
    let path = wave("tests/run/traps");
    let src = std::fs::read_to_string(&path).unwrap();
    let names: Vec<&str> = src.split("name == \"").skip(1).map(|s| s.split('"').next().unwrap()).collect();
    let program = build(&path, "traps", &[]).unwrap();
    all_of(&names, |name| {
        let said = |command: &mut Command| {
            let out = command.arg(name).output().unwrap();
            (out.status.code(), out.stdout, String::from_utf8_lossy(&out.stderr).lines().next().map(String::from))
        };
        let (run, built) = (said(Command::new(env!("CARGO_BIN_EXE_wave")).arg("run").arg(&path)), said(&mut Command::new(&program)));
        (run != built || run.0 != Some(101)).then(|| format!("{name}: {run:?} and {built:?}"))
    });
}

/// The first line of a program that is correct, but not compiled yet, says what is missing.
#[test]
fn what_is_not_compiled_yet_is_named() {
    all_of(&programs("tests/unbuilt"), |p| {
        let src = std::fs::read_to_string(p).unwrap();
        let why = src.lines().next().unwrap().trim_start_matches("// ");
        let got = build(p, "unbuilt", &[]).err().unwrap_or_default();
        (!got.contains(&format!(": not yet in the C backend: {why}"))).then(|| format!("{}: wanted {why}, got: {got}", p.display()))
    });
}

/// Frames so large that the stack ends before the 10,000th call. The sanitizers have an answer of their own to that, so
/// this one goes without, and only macOS keeps the names that the fault is looked up by.
#[test]
fn a_full_stack_names_a_function() {
    let (path, out) = (wave("tests/run/large_frames"), Path::new(env!("CARGO_TARGET_TMPDIR")).join("large_frames"));
    let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).arg("build").arg(&path).arg("-o").arg(&out));
    assert!(ok, "{text}");
    let ran = Command::new(&out).output().unwrap();
    let place = if cfg!(target_os = "macos") { (":6:4", ", in `deep`") } else { ("", "") };
    let want = format!("{}{}: trap: the stack is full{}\n", path.display(), place.0, place.1);
    assert_eq!((ran.status.code(), String::from_utf8_lossy(&ran.stderr).into_owned()), (Some(101), want));
}
