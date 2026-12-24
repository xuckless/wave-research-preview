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

#[test]
fn good_programs_are_accepted() {
    let all = ["tests/run", "examples"].into_iter().flat_map(programs);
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
