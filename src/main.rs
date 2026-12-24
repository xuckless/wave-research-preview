mod ast;
mod diag;
mod lex;
mod parse;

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
    match parse::parse(&src) {
        Ok(_) => ExitCode::SUCCESS,
        Err(d) => {
            println!("{path}:{}:{}: {} {}", d.at.line, d.at.col, d.code, d.message);
            ExitCode::FAILURE
        }
    }
}
