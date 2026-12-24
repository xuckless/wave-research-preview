//! Every program under `tests/` and `examples/`, through the built `wave` command.

#[path = "../src/json.rs"]
mod json;

use json::{Json, map, text};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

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
    let wrong = programs("examples").into_iter().filter(|p| is_later(p)).map(|p| (check(&p), p)).filter(|((ok, text), _)| *ok || text.lines().any(|l| !l.starts_with(' ') && !l.contains(": E0001 ")));
    report(wrong.map(|((_, text), p)| format!("{}: {text}", p.display())).collect());
}

/// An error shows its line, and the line as each fix would leave it.
#[test]
fn errors_show_the_line_and_its_repair() {
    const ROWS: &[(&str, &[&str])] = &[
        ("copy_silent", &["    |     let b = a", "    |             ^", "    >     let b = move a", "    >     let b = copy a"]),
        ("hold_let", &["    |     append(mut s, \"x\")", "    |                ^", "    |     let word = trim(s)"]),
    ];
    let wrong = ROWS.iter().flat_map(|(name, lines)| {
        let text = check(&programs("tests/reject").into_iter().find(|p| p.file_stem().unwrap() == *name).unwrap()).1;
        lines.iter().filter(|l| !text.lines().any(|t| t == **l)).map(|l| format!("{name} does not show `{l}`:\n{text}")).collect::<Vec<_>>()
    });
    report(wrong.collect());
}

#[test]
fn good_programs_are_accepted() {
    let all = ["tests/run", "tests/explain", "examples"].into_iter().flat_map(programs).filter(|p| !is_later(p));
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
        let right = if word == "nothing" { text.is_empty() } else { !text.is_empty() && text.lines().filter(|l| !l.starts_with(' ')).all(|l| l.contains(&format!(": {word} "))) };
        (!ok || !right).then(|| format!("{}: wanted {word}, got: {text}", p.display()))
    });
    report(wrong.collect());
}

/// What `--fix` may do without asking leaves the program without the error, and without a new one.
#[test]
fn mechanical_fixes_cure_what_they_are_for() {
    let mut cured = 0;
    let wrong = programs("tests/reject").into_iter().filter_map(|p| {
        let records = |p: &Path| output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(p)).1;
        let before = records(&p);
        let safe = |l: &&str| l.contains(r#""class": "mechanical""#);
        let left = before.lines().filter(|l| l.contains(r#""code": "E"#) && !safe(l)).count();
        if before.lines().filter(safe).count() == 0 {
            return None;
        }
        cured += 1;
        let copy = copy(&p, "fixed");
        let (ok, _) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--fix"]).arg(&copy));
        let after = records(&copy);
        (ok != (left == 0) || after.lines().filter(safe).count() > 0 || after.lines().count() > left).then(|| format!("{}: {before}became\n{after}", p.display()))
    });
    report(wrong.collect());
    assert!(cured > 9, "only {cured} programs have a mechanical fix");
}

/// A copy of a program that a test may change.
fn copy(of: &Path, purpose: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(purpose);
    std::fs::create_dir_all(&dir).unwrap();
    let to = dir.join(of.file_name().unwrap());
    std::fs::copy(of, &to).unwrap();
    to
}

fn edit(path: &Path, request: &str) -> Json {
    let mut run = Command::new(env!("CARGO_BIN_EXE_wave")).arg("edit").arg(path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    run.stdin.take().unwrap().write_all(request.as_bytes()).unwrap();
    let out = run.wait_with_output().unwrap();
    let reply = Json::read(&String::from_utf8(out.stdout).unwrap()).unwrap();
    assert_eq!(reply.get("done"), Some(&Json::Bool(out.status.success())));
    reply
}

fn items(of: Option<&Json>) -> &[Json] {
    if let Some(Json::List(items)) = of { items } else { panic!("not a list: {of:?}") }
}

/// Operations on `tests/edit/bank.wave`, and what is wrong with them, or the file they make of it. In a request `BASE` is
/// the hash of the file, `PAY`, `AREA`, `ACCOUNT` and `SUMS` are those of definitions, and `OLD` is one of nothing.
const EDITS: &[(&str, Result<&str, &str>)] = &[
    (r#"{"base": "BASE", "ops": []}"#, Ok("bank.wave")),
    (r#"{"base": "BASE", "ops": [
        {"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "if n>9{return}\na.cents-=n // all of it"},
        {"op": "replace_text", "def": "bank.shape for square.area", "expect": "AREA", "old": "s.side * 1", "new": "s.side*s.side"},
        {"op": "replace_text", "def": "bank.account", "expect": "ACCOUNT", "old": "cents: i64", "new": "cents:i64,name:string"},
        {"op": "replace_text", "def": "bank.account", "expect": "ACCOUNT", "old": "type account", "new": "type  account"},
        {"op": "replace_body", "def": "bank.test \"sums\"", "expect": "SUMS", "text": "assert 1+1==2"},
        {"op": "remove_import", "name": "term"}, {"op": "add_import", "name": "fs"}]}"#, Ok("bank.txt")),
    ("nonsense", Err("a request is")),
    (r#"{"base": "OLD", "ops": []}"#, Err("`base` is not the hash")),
    (r#"{"ops": []}"#, Err("`base` is not the hash")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "OLD", "text": ""}]}"#, Err("has changed since")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "text": ""}]}"#, Err("needs `expect`")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "a.cents -="}]}"#, Err("does not parse")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": "}\nfn more() needs {} {"}]}"#, Err("neither add nor remove")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.account", "expect": "ACCOUNT", "text": ""}]}"#, Err("has no body")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "n", "new": "m"}]}"#, Err("times in `bank.pay`, not once")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "nothing", "new": "m"}]}"#, Err("stands 0 times")),
    (r#"{"base": "BASE", "ops": [
        {"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": ""},
        {"op": "replace_text", "def": "bank.pay", "expect": "PAY", "old": "-=", "new": "+="}]}"#, Err("change the same text")),
    // The first is fine, and is not made either.
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.pay", "expect": "PAY", "text": ""}, {"op": "add_import", "name": "term"}]}"#, Err("already imported")),
    (r#"{"base": "BASE", "ops": [{"op": "remove_import", "name": "fs"}]}"#, Err("is not imported")),
    (r#"{"base": "BASE", "ops": [{"op": "replace_body", "def": "bank.gone", "expect": "PAY", "text": ""}]}"#, Err("not exactly one `bank.gone`")),
    (r#"{"base": "BASE", "ops": [{"op": "rename", "def": "bank.pay"}]}"#, Err("no operation `rename`")),
];

#[test]
fn edits_are_made_whole_or_not_at_all() {
    let bank = wave("tests/edit/bank");
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    // A stale request is how an agent learns the hashes.
    let names = [("PAY", "bank.pay"), ("AREA", "bank.shape for square.area"), ("ACCOUNT", "bank.account"), ("SUMS", "bank.test \"sums\"")];
    let ask = Json::List(names.iter().map(|n| map([("def", text(n.1))])).collect());
    let now = edit(&bank, &map([("base", text("OLD")), ("ops", ask)]).to_string());
    let hash = |name: &str| items(now.get("defs")).iter().find(|d| d.str("def") == Some(name)).unwrap().str("hash").unwrap().to_string();
    let wrong = EDITS.iter().filter_map(|(request, want)| {
        let path = copy(&bank, "edit");
        let request = names.iter().fold(request.replace("BASE", now.str("base").unwrap()), |r, (short, name)| r.replace(&format!("\"{short}\""), &format!("\"{}\"", hash(name))));
        let reply = edit(&path, &request);
        let (file, right) = match want {
            Ok(file) => (*file, reply.get("why") == Some(&Json::Null)),
            Err(why) => ("bank.wave", reply.str("why").is_some_and(|w| w.contains(why))),
        };
        (!right || read(&path) != read(&bank.with_file_name(file))).then(|| format!("{request}\n{reply}\n{}", read(&path)))
    });
    report(wrong.collect());
}

/// What `check --json` offers is what `edit` takes, once a definition and its hash are filled in, and it cures the error.
#[test]
fn offered_fixes_can_be_made_by_edit() {
    let records = |p: &Path| output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["check", "--json"]).arg(p)).1.lines().map(|l| Json::read(l).unwrap()).collect::<Vec<_>>();
    let mut made = 0;
    let mut wrong = Vec::new();
    for p in programs("tests/reject") {
        let found = records(&p);
        for d in &found {
            let same = |all: &[Json]| all.iter().filter(|o| (o.str("code"), o.str("message")) == (d.str("code"), d.str("message"))).count();
            for f in items(d.get("fixes")).iter().filter(|f| d.str("def").is_some() && !items(f.get("ops")).is_empty()) {
                let path = copy(&p, "offered");
                let ops = items(f.get("ops")).iter().map(|op| {
                    let Json::Map(mut op) = op.clone() else { panic!("{op}") };
                    if !op.iter().any(|o| o.0 == "def") {
                        op.extend([("def".to_string(), text(d.str("def").unwrap())), ("expect".to_string(), text(d.str("def_hash").unwrap()))]);
                    }
                    Json::Map(op)
                });
                let base = edit(&path, "").str("base").unwrap().to_string();
                let reply = edit(&path, &map([("base", text(base)), ("ops", Json::List(ops.collect()))]).to_string());
                made += 1;
                if reply.get("done") != Some(&Json::Bool(true)) || same(&records(&path)) >= same(&found) {
                    wrong.push(format!("{}: {f}\n{reply}", p.display()));
                }
            }
        }
    }
    report(wrong);
    assert!(made > 45, "only {made} fixes with a change");
}

/// `tools/parse.py` was written separately from the same grammar.
#[test]
fn both_parsers_agree() {
    let wrong = ["tests/run", "tests/explain", "tests/reject", "examples"].into_iter().flat_map(programs).filter_map(|p| {
        let (python, said) = output(Command::new("python3").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/tools/parse.py")).arg(&p));
        let (_, text) = check(&p);
        (python == text.contains(": E0002 ")).then(|| format!("{}: python: {said} rust: {text}", p.display()))
    });
    report(wrong.collect());
}

/// Every error code that the source can report.
fn codes() -> Vec<String> {
    let files = ["src", "src/interp"].into_iter().flat_map(|d| std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(d)).unwrap());
    let source: String = files.map(|f| f.unwrap().path()).filter(|p| p.is_file()).map(|p| std::fs::read_to_string(p).unwrap()).collect();
    let numbers = source.split("\"E").skip(1).filter_map(|s| s.split('"').next()).filter(|c| c.len() == 4 && c.bytes().all(|b| b.is_ascii_digit()));
    let mut codes: Vec<String> = numbers.map(|n| format!("E{n}")).collect();
    codes.sort();
    codes.dedup();
    codes
}

/// The code or word in the first line of each program: `// CODE why`.
fn first_words(dir: &str) -> Vec<String> {
    programs(dir).into_iter().map(|p| std::fs::read_to_string(p).unwrap().split_whitespace().nth(1).unwrap().to_string()).collect()
}

/// An error code nobody can trigger is either untested or dead.
#[test]
fn every_code_has_a_bad_program() {
    let tested = first_words("tests/reject");
    report(codes().into_iter().filter(|c| !tested.contains(c)).map(|c| format!("{c} has no program in tests/reject")).collect());
}

/// The accepted program lies in `tests/explain`, and the refused one comes from the tests of that code.
#[test]
fn every_code_is_explained() {
    let remarks = first_words("tests/remark").into_iter().filter(|w| w != "nothing");
    let options = OPTIONS.iter().flat_map(|o| o.3).map(|w| w.to_string());
    let wrong = codes().into_iter().chain(remarks).chain(options).filter_map(|c| {
        let (ok, text) = output(Command::new(env!("CARGO_BIN_EXE_wave")).args(["explain", &c]));
        let shown = !c.starts_with('E') || text.contains(&format!("\n// {c} ")) && text.contains(&std::fs::read_to_string(wave(&format!("tests/explain/{c}"))).unwrap());
        (!ok || !shown).then(|| format!("{c}: {text}"))
    });
    report(wrong.collect());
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

const PEOPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/people.json");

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
    ("examples/jq", &["-c", ".[] | select(.born < 1900)", PEOPLE], "{\"name\":\"Ann\",\"born\":1815.0,\"tags\":[\"maths\",\"café\"]}\n", 0),
    ("examples/jq", &["{oldest: .[0].name, n: length}", PEOPLE], "{\n  \"oldest\": \"Ann\",\n  \"n\": 2\n}\n", 0),
    ("examples/jq", &[".[].name.x", PEOPLE], "", 5),
    ("examples/jq", &[".[", PEOPLE], "", 3),
    ("examples/jq", &[".", "/does/not/exist"], "", 2),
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
