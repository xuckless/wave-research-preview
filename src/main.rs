mod ast;
mod check;
mod diag;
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
use std::process::ExitCode;

const USAGE: &str = "usage: wave check [--mutate] [--fuzz [--seed N]] FILE
       wave run FILE [ARGS]";
/// What a program that trapped exits with.
const TRAPPED: u8 = 101;
/// The interpreter recurses with the program, and stops it at a fixed depth before this runs out.
const STACK: usize = 4 << 30;

fn main() -> ExitCode {
    std::thread::Builder::new().stack_size(STACK).spawn(command).unwrap().join().unwrap_or(ExitCode::from(2))
}

fn command() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((runs, path, extra)) = options(&args) else {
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
        if diags.is_empty() || !runs {
            diags.extend(trial::vacuity(&world, &program));
        }
        // What does not hold already needs no further search.
        if !diags.iter().any(Diag::refuses) {
            for e in &extra {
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
    if !runs {
        remarks.iter().for_each(|d| report(path, d));
        return ExitCode::SUCCESS;
    }
    if !program.fns.iter().any(|f| f.module.is_empty() && f.name == "main") {
        eprintln!("{path} has no `fn main`");
        return ExitCode::from(2);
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

/// What `check` does on request.
enum Extra {
    Mutate,
    Fuzz(u64),
}

/// Whether the program runs, its path, and what else to check.
fn options(args: &[String]) -> Option<(bool, &str, Vec<Extra>)> {
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    if let ["run", path, ..] = words[..] {
        return Some((true, path, vec![]));
    }
    if words.first() != Some(&"check") {
        return None;
    }
    let mut rest = &words[1..];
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
            [path] if !path.starts_with('-') => return Some((false, path, extra)),
            _ => return None,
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
                    let sides = cx.sides(&e.value).map_or(String::new(), |(a, b)| format!(": the sides are {a} and {b}"));
                    say("E0610", e.at, &f.name, format!("this example is false{sides}"));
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
