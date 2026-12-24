mod ast;
mod check;
mod diag;
mod emit;
mod flow;
mod hir;
mod interp;
mod lex;
mod mutants;
mod parse;
mod scope;
mod trial;
mod types;

use diag::Diag;
use interp::{Files, Interp, Trap, Value};
use std::collections::HashMap;
use std::io::Write;
use std::process::{Command, ExitCode, Stdio};

const USAGE: &str = "usage: wave check [--mutate] [--fuzz [--seed N]] FILE
       wave run FILE [ARGS]
       wave build FILE [-o OUT] [--sanitize] [--tests]

`build` compiles with Clang; an OUT that ends in `.c` is left as C. `--sanitize` adds Clang's checks and counts what is
never freed. `--tests` builds a program that runs the examples and tests.";
/// What the emitted C relies on: no guesses from types or from loops that end, and no fused rounding.
const CLANG: &[&str] = &["-x", "c", "-", "-std=gnu11", "-O3", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fstack-clash-protection", "-fbracket-depth=65536", "-w", "-lm"];
const SANITIZE: &[&str] = &["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-DWAVE_CHECKED", "-g"];
/// What a program that trapped exits with.
const TRAPPED: u8 = 101;
/// The interpreter recurses with the program, and stops it at a fixed depth before this runs out.
const STACK: usize = 4 << 30;

fn main() -> ExitCode {
    std::thread::Builder::new().stack_size(STACK).spawn(command).unwrap().join().unwrap_or(ExitCode::from(2))
}

fn command() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let Some((todo, path)) = Todo::read(&words) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let src = match std::fs::read_to_string(path) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let checked = check(&src).and_then(|(world, program, mut diags)| {
        diags.extend(try_examples(&world, &program));
        let extra: &[Extra] = if let Todo::Check(extra) = &todo { extra } else { &[] };
        if !diags.iter().any(Diag::refuses) || matches!(todo, Todo::Check(_)) {
            diags.extend(trial::vacuity(&world, &program));
        }
        // What does not hold already needs no further search.
        if !diags.iter().any(Diag::refuses) {
            for e in extra {
                let found = match e {
                    Extra::Mutate => trial::mutate(&world, &program),
                    Extra::Fuzz(seed) => trial::fuzz(&world, &program, *seed),
                };
                // Each tries the contracts for itself, and may find the same.
                let known = |d: &Diag| diags.iter().any(|k| (k.code, k.at, &k.message) == (d.code, d.at, &d.message));
                let new: Vec<Diag> = found.into_iter().filter(|d| !known(d)).collect();
                diags.extend(new);
            }
        }
        if diags.iter().any(Diag::refuses) { Err(diags) } else { Ok((world, program, diags)) }
    });
    let (world, program, remarks) = match checked {
        Ok(checked) => checked,
        Err(diags) => {
            diags.iter().for_each(|d| report(path, d));
            return ExitCode::FAILURE;
        }
    };
    if matches!(todo, Todo::Check(_)) {
        remarks.iter().for_each(|d| report(path, d));
        return ExitCode::SUCCESS;
    }
    let tests = matches!(&todo, Todo::Build(b) if b.tests);
    if !tests && !program.fns.iter().any(|f| f.module.is_empty() && f.name == "main") {
        eprintln!("{path} has no `fn main`");
        return ExitCode::from(2);
    }
    if let Todo::Build(build) = todo {
        return build.compile(&world, &program, path);
    }
    // The program's own name comes first, as everywhere.
    match Interp::new(&world, &program, Files::Real).main(args[1..].to_vec()) {
        Ok(code) => ExitCode::from(code),
        Err(t) => {
            eprintln!("{path}:{}:{}: trap: {}", t.at.line, t.at.col, t.message);
            t.calls.iter().for_each(|c| eprintln!("    in `{c}`"));
            ExitCode::from(TRAPPED)
        }
    }
}

enum Todo {
    Check(Vec<Extra>),
    Run,
    Build(Build),
}

/// What `check` does on request.
enum Extra {
    Mutate,
    Fuzz(u64),
}

impl Todo {
    /// What to do, and the path of the program.
    fn read<'a>(words: &[&'a str]) -> Option<(Todo, &'a str)> {
        let mut rest = match words {
            ["run", path, ..] => return Some((Todo::Run, path)),
            ["build", path, rest @ ..] => return Some((Todo::Build(Build::read(path, rest)?), path)),
            ["check", rest @ ..] => rest,
            _ => return None,
        };
        let mut extra = Vec::new();
        loop {
            rest = match rest {
                ["--mutate", rest @ ..] => {
                    extra.push(Extra::Mutate);
                    rest
                }
                ["--fuzz", "--seed", n, rest @ ..] => {
                    extra.push(Extra::Fuzz(n.parse().ok()?));
                    rest
                }
                ["--fuzz", rest @ ..] => {
                    extra.push(Extra::Fuzz(0));
                    rest
                }
                [path] if !path.starts_with('-') => return Some((Todo::Check(extra), path)),
                _ => return None,
            }
        }
    }
}

struct Build {
    out: String,
    sanitize: bool,
    tests: bool,
}

impl Build {
    fn read(path: &str, mut words: &[&str]) -> Option<Build> {
        let stem = std::path::Path::new(path).file_stem()?.to_str()?;
        let mut build = Build { out: stem.into(), sanitize: false, tests: false };
        while let [word, rest @ ..] = words {
            words = rest;
            match (*word, rest) {
                ("-o", [out, rest @ ..]) => (build.out, words) = (out.to_string(), rest),
                ("--sanitize", _) => build.sanitize = true,
                ("--tests", _) => build.tests = true,
                _ => return None,
            }
        }
        Some(build)
    }

    fn compile(&self, world: &types::World, program: &hir::Program, path: &str) -> ExitCode {
        let c = match emit::emit(world, program, path, self.tests) {
            Ok(c) => c,
            Err(refused) => {
                refused.iter().for_each(|(at, what)| eprintln!("{path}:{}:{}: not yet in the C backend: {what}", at.line, at.col));
                return ExitCode::FAILURE;
            }
        };
        if self.out.ends_with(".c") {
            return written(std::fs::write(&self.out, c), &self.out);
        }
        let extra = if self.sanitize { SANITIZE } else { &[] };
        let clang = Command::new("clang").args(CLANG).args(extra).args(["-o", &self.out]).stdin(Stdio::piped()).spawn();
        let done = clang.and_then(|mut clang| {
            clang.stdin.take().unwrap().write_all(c.as_bytes())?;
            clang.wait()
        });
        match done {
            Ok(status) if !status.success() => {
                eprintln!("clang refused the C for {path}, which is a mistake in `wave`");
                ExitCode::from(2)
            }
            done => written(done.map(drop), "clang"),
        }
    }
}

fn written(done: std::io::Result<()>, what: &str) -> ExitCode {
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{what}: {e}");
            ExitCode::from(2)
        }
    }
}

fn report(path: &str, d: &Diag) {
    let def = if d.def.is_empty() { String::new() } else { format!(" (in `{}`)", d.def) };
    println!("{path}:{}:{}: {} {}{def}", d.at.line, d.at.col, d.code, d.message);
    if let Some(fix) = &d.fix {
        println!("    fix: {fix}");
    }
    for (at, why) in &d.because {
        println!("    {path}:{}:{}: {why}", at.line, at.col);
    }
}

/// The checked program, with the remarks that refuse nothing.
fn check(src: &str) -> Result<(types::World, hir::Program, Vec<Diag>), Vec<Diag>> {
    let (file, toks) = parse::parse(src).map_err(|d| vec![d])?;
    let later = scope::later(&toks);
    if !later.is_empty() {
        return Err(later);
    }
    let (world, diags) = types::collect(&file);
    if !diags.is_empty() {
        return Err(diags);
    }
    let (mut program, mut diags) = check::check(&world, &file);
    // A body with a type error hides its own later checks, and nobody else's.
    let sound: Vec<hir::Func> = std::mem::take(&mut program.fns).into_iter().filter(|f| !diags.iter().any(|d| d.def == f.name)).collect();
    program.fns = sound;
    program.tests.retain(|t| !diags.iter().any(|d| d.def == format!("test \"{}\"", t.0)));
    diags.extend(flow::check(&world, &program));
    diags.sort_by_key(|d| d.at.start);
    if diags.iter().any(Diag::refuses) { Err(diags) } else { Ok((world, program, diags)) }
}

/// Runs every `example`, `traps` and `test`, on files that exist only in memory.
fn try_examples(world: &types::World, program: &hir::Program) -> Vec<Diag> {
    let mut out = Vec::new();
    let mut say = |code, at, def: &str, message| out.push(Diag { def: def.into(), ..Diag::new(code, at, message) });
    let fresh = || Interp::new(world, program, Files::Memory(HashMap::new()));
    let trapped = |t: Option<Box<Trap>>| t.map_or("it failed".to_string(), |t| format!("line {}: {}", t.at.line, t.message));
    for f in &program.fns {
        for e in &f.examples {
            let mut cx = fresh();
            let got = cx.alone(f.locals.len(), "example", |cx| cx.example(&e.value));
            match (got, e.traps) {
                (Ok(Value::Bool(true)), false) | (Err(Some(_)), true) => {}
                (Ok(_), false) => {
                    say("E0610", e.at, &f.name, format!("this example is false{}", cx.sides(&e.value)));
                }
                (Err(t), _) => say("E0611", e.at, &f.name, format!("this example did not finish: {}", trapped(t))),
                (Ok(_), true) => say("E0612", e.at, &f.name, "this was meant to trap, and it returned".into()),
            }
        }
    }
    for (name, at, locals, body) in &program.tests {
        if let Err(t) = fresh().alone(locals.len(), "test", |cx| cx.test(body)) {
            say("E0613", *at, name, format!("this test failed: {}", trapped(t)));
        }
    }
    out
}
