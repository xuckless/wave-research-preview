mod ast;
mod diag;
mod lex;
mod parse;
mod scope;
mod types;

use std::process::ExitCode;

const USAGE: &str = "usage: wave check FILE";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let ["check", path] = args[..] else {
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
    let diags = check(&src);
    for d in &diags {
        println!("{path}:{}:{}: {} {}", d.at.line, d.at.col, d.code, d.message);
        for (at, why) in &d.because {
            println!("    {path}:{}:{}: {why}", at.line, at.col);
        }
    }
    if diags.is_empty() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// Each phase runs only on what the one before it accepted.
fn check(src: &str) -> Vec<diag::Diag> {
    let (file, toks) = match parse::parse(src) {
        Ok(parsed) => parsed,
        Err(d) => return vec![d],
    };
    let later = scope::later(&toks);
    if !later.is_empty() {
        return later;
    }
    types::collect(&file).1
}
