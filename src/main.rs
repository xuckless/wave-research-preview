mod ast;
mod cache;
mod callback;
mod carry;
mod ceiling;
mod check;
/// `wave ci` compiles and runs, which Windows cannot yet (`system.rs`).
#[cfg(unix)]
mod ci;
mod clause;
mod collected;
mod typed;
mod content;
mod context;
mod cpu;
mod crew;
mod defs;
mod deps;
mod diag;
mod driver;
mod dump;
mod edit;
mod embed;
mod emit;
mod entropy;
mod explain;
mod export;
mod facts;
mod flow;
mod format;
mod git;
mod growth;
mod headers;
mod hir;
mod interp;
mod json;
mod lex;
mod library;
mod memory;
mod mutants;
mod native;
mod new;
mod package;
mod parse;
mod paths;
mod place;
mod project;
mod promise;
mod publish;
mod reach;
mod record;
mod report;
mod scope;
mod settings;
mod sha256;
mod size;
mod source;
mod store;
mod system;
mod table;
mod trial;
mod types;
mod unseen;
mod update;

use ast::Span;
use diag::{Class, Diag};
use interp::tasks::{Order, played};
use interp::{Files, Interp, Trap, Value};
use json::Json;
use project::Project;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use source::{Source, Texts};
use std::process::{Child, Command, ExitCode, Stdio};
use std::sync::Arc;

const USAGE: &str = "usage: wave check [--json] [--fix] [--mutate] [--fuzz] [--seed N] [FILE]
       wave run [--seed N] FILE [ARGS], or without FILE: wave run [--seed N] [-- ARGS]
       wave build [FILE] [-o OUT] [--cpu NAMES] [--sanitize] [--audit] [--tests]
       wave build --lib [FILE] [-o NAME] [--cpu NAME] [--sanitize] [--audit]
       wave new NAME [--lib]
       wave new NAME --from PACKAGE [--example EXAMPLE]
       wave add ADDRESS [VERSION] [--accept --allow EFFECTS --trust PACKAGES]
       wave remove NAME
       wave update [NAME [--major]] [--accept --allow EFFECTS --trust PACKAGES]
       wave outdated
       wave vendor
       wave accept
       wave ci
       wave publish [--accept]
       wave explain CODE | MODULE
       wave fmt FILE
       wave edit FILE
       wave context FILE DEF [--budget TOKENS]
       wave facts FILE DEF
       wave cache [clean]

Without FILE it is the package around this folder: `check` looks at all of its files and at `examples/`, `run` and `build`
start in `main.wave`, `build --lib` takes the file with the package's name, and what is built goes to `out/`.
`new` makes the folder NAME with a program, with a package for others, or with an example of the package in a folder.
`add` shows a package, what it brings along and what all of them may do, and changes nothing until the owner of the program
accepts and names each effect, and each package that is to be trusted with C of its own. `update NAME` says what a newer version
changes for this program and tries it; without NAME it brings `wave.lock` up to date with `wave.toml`. `outdated` lists newer versions, and
ends with 1 if one in use is unsafe.
`vendor` copies what is locked into `vendor/`.
`ci` looks at all that has to hold before work is merged, on a build server or here, and changes no file of the package.
`accept` writes `spec.lock`, which says what the package promises to others, and `check` tells what differs from it. `publish`
checks what others would get, says which version it has to be at least, and makes the tag in git without pushing it.
`check --json` prints one record per line, and `--fix` first makes every change that needs no decision.
`--seed` chooses the inputs of `--fuzz`, and which of the tasks that are ready goes on in a `test`; 0 keeps them in order.
`run --seed` does so for the whole program, and time passes only while every task waits.
`fmt` lays the file out in the one way there is. `edit` reads changes by definition as JSON, and says what became of them.
`explain E0312` says what a code means, and `explain proc` lists the types and functions of a module of the library.
`context` gives what one needs to know to change a definition, which is named as in `check --json`: `calc.eval` in calc.wave.
`facts` lists where it may trap, which checks are left, its stack, its loops, and through whom it uses each effect.
`build` compiles with Clang; an OUT that ends in `.c` is left as C, which names what else it has to be linked with. `--cpu x86-64-v3,x86-64-v4` puts code for each into one
program, which takes the best that the processor under it can run. `--sanitize` adds Clang's checks and counts what is
never freed. `--audit` has the `audit` clauses run in the program. `--tests` builds a program that runs the examples and tests,
and those run them anyway.
`build --lib` makes a static and a shared library of every `pub extern fn`, and a C header: libNAME.a and NAME.h, where NAME
is that of the file unless `-o` gives another, with a folder in front if it is not to be this one.
`cache` shows where packages and object files are kept that need not be fetched or made again, and `cache clean` empties it.";
/// What the emitted C relies on: no guesses from types or from loops that end, and no fused rounding.
/// Clang 21 from Apple computes wrong numbers when it eliminates constraints (`tests/run/clang_umin.wave`); Clang 22 does not.
/// Without that step no kernel in experiments/backend takes over 3% longer.
pub const CLANG: &[&str] = &["-x", "c", "-", "-std=gnu11", "-O3", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-finite-loops", "-fwrapv", "-fstack-clash-protection", "-fbracket-depth=65536", "-w", "-lm", "-mllvm", "-enable-constraint-elimination=false"];
const SANITIZE: &[&str] = &["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-wrapv", "-DWAVE_CHECKED", "-g"];
/// What a program that trapped exits with.
pub const TRAPPED: u8 = 101;
/// And one that ended as it should, while some of what it printed did not arrive.
const LOST: u8 = 1;
/// How many tokens a reply to `context` may take when nobody says.
const BUDGET: usize = 4000;
/// The interpreter recurses with the program, and stops it at `calls` deep, or before this runs out. It uses little of it.
pub const STACK: usize = 4 << 30;

fn main() -> ExitCode {
    std::thread::Builder::new().stack_size(STACK).spawn(command).unwrap().join().unwrap_or(ExitCode::from(2))
}

fn command() -> ExitCode {
    // A program that is built says the same of what it is given.
    let args: Result<Vec<String>, usize> = std::env::args_os().enumerate().skip(1).map(|(i, a)| a.into_string().map_err(|_| i)).collect();
    let args = match args {
        Ok(args) => args,
        Err(i) => {
            eprintln!("argument {i} is not text");
            return ExitCode::from(2);
        }
    };
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    // Neither is in the usage: they are there to compare `self/`, the compiler in Wave, with this one.
    // Names and typed trees are not one pass over a text: each round loads the program from the disk and collects it, and for
    // the trees checks its bodies too, as `self bench` does.
    if let ["dump", "--bench", pass @ ("names" | "typed"), times, paths @ ..] = &words[..] && let Ok(times) = times.parse::<usize>() {
        let collected = |path: &&str| load(path).map_or(0, |source| {
            let (world, found) = types::collect(source);
            found.len() + if *pass == "typed" { check::check(&world).1.len() } else { 0 } + 1
        });
        println!("{}", (0..times).flat_map(|_| paths.iter().map(collected)).sum::<usize>());
        return ExitCode::SUCCESS;
    }
    if let ["dump", "--bench", pass, times, paths @ ..] = &words[..] && let Ok(times) = times.parse() {
        return told(sources(paths).map(|s| dump::bench(pass, times, &s).to_string()));
    }
    // Nor are these, which are there for the names and types of `self/`.
    if let ["dump", "--tables"] = words[..] {
        print!("{}", collected::tables());
        return ExitCode::SUCCESS;
    }
    if let ["dump", "--typed", paths @ ..] = &words[..] {
        for path in paths {
            print!("== {path}\n{}", load(path).map_or_else(|_| "part before\n".into(), typed::typed));
        }
        return ExitCode::SUCCESS;
    }
    if let ["dump", which @ ("--names" | "--library"), paths @ ..] = &words[..] {
        for path in paths {
            let later = |source| check_all(source).err().map(|refused| refused.stage.word());
            let said = match load(path) {
                Ok(source) => collected::named(source, *which == "--library", later),
                Err(_) => "part project\n".into(),
            };
            print!("== {path}\n{said}");
        }
        return ExitCode::SUCCESS;
    }
    if let ["dump", paths @ ..] = &words[..] {
        return match sources(paths) {
            Ok(all) => {
                paths.iter().zip(&all).for_each(|(path, src)| print!("== {path}\n{}", dump::dumped(src)));
                ExitCode::SUCCESS
            }
            Err(why) => told(Err(why)),
        };
    }
    if let ["explain"] = words[..] {
        let modules: std::collections::BTreeSet<&str> = types::library_modules().filter(|m| !types::LATER_MODULES.contains(m)).collect();
        eprintln!("usage: wave explain CODE | MODULE\n\nThe modules of the library: {}.", modules.into_iter().collect::<Vec<_>>().join(", "));
        return ExitCode::from(2);
    }
    if let ["explain", code] = words[..] {
        return explained(code);
    }
    if let ["new", rest @ ..] = &words[..] && let Some(wanted) = new::New::read(rest) {
        return told(new::new(&wanted).map_err(deps::Not::Said));
    }
    if let Some(why) = words.first().and_then(|word| system::command(word)) {
        eprintln!("{why}");
        return ExitCode::from(2);
    }
    if let Some(done) = depends(&words) {
        return told(done);
    }
    match words[..] {
        #[cfg(unix)]
        ["ci"] => return ci::ci(),
        ["cache"] => return told(cache::shown().map_err(deps::Not::Said)),
        ["cache", "clean"] => return told(cache::clean().map_err(deps::Not::Said)),
        _ => {}
    }
    let Some((todo, path)) = Todo::read(&words) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let Some(path) = path else { return whole(todo) };
    match todo {
        Todo::Fmt => laid_out(path),
        todo => {
            let from = if let Todo::Run(Some(_)) = todo { 3 } else { 1 };
            with_program(path, args.get(from..).unwrap_or_default(), todo)
        }
    }
}

fn sources(paths: &[&str]) -> Result<Vec<String>, deps::Not> {
    paths.iter().map(|p| std::fs::read_to_string(p).map_err(|e| deps::Not::Said(format!("cannot read {p}: {e}")))).collect()
}

/// Says what a command did, or why it did nothing.
fn told(done: Result<String, deps::Not>) -> ExitCode {
    match done {
        Ok(what) => {
            println!("{what}");
            ExitCode::SUCCESS
        }
        Err(deps::Not::Said(why)) => {
            eprintln!("{why}");
            ExitCode::FAILURE
        }
        Err(deps::Not::Settings(refused)) => unsettled(refused, false),
    }
}

/// The commands that change dependencies.
fn depends(words: &[&str]) -> Option<Result<String, deps::Not>> {
    let (command, rest) = words.split_first()?;
    let (names, consent) = deps::Consent::read(rest)?;
    match (*command, &names[..]) {
        ("update", [name, "--major"] | ["--major", name]) => Some(update::update(name, update::Reach::Major, &consent)),
        (_, names) if names.iter().any(|n| n.starts_with('-')) => None,
        ("add", [address]) => Some(deps::add(address, None, &consent)),
        ("add", [address, version]) => Some(deps::add(address, Some(version), &consent)),
        ("remove", [name]) if !consent.given => Some(deps::remove(name)),
        ("update", []) => Some(deps::relock(&consent)),
        ("update", [name]) => Some(update::update(name, update::Reach::Line, &consent)),
        ("outdated", []) if !consent.given => Some(update::outdated()),
        ("publish", []) => Some(publish::publish(consent.given)),
        ("accept", []) if !consent.given => Some(publish::accept()),
        ("vendor", []) if !consent.given => Some(deps::vendor()),
        _ => None,
    }
}

/// Why something was not done.
enum Fault {
    /// By what is wrong in the program.
    Program(Arc<Source>, Vec<Diag>),
    /// By one thing at a place in it, and the code to end with.
    At(Arc<Source>, Span, String, u8),
    Settings(settings::Refused),
    Said(String, u8),
}

impl Fault {
    fn io(what: &str, e: std::io::Error) -> Fault {
        Fault::Said(format!("{what}: {e}"), 2)
    }

    fn tell(self, json: bool) -> ExitCode {
        match self {
            Fault::Program(source, diags) => {
                report::people(&source, &diags);
                ExitCode::FAILURE
            }
            Fault::At(source, at, why, code) => {
                eprintln!("{}:{}:{}: {why}", source.path(at), at.line, at.col);
                ExitCode::from(code)
            }
            Fault::Settings(refused) => unsettled(refused, json),
            Fault::Said(why, code) => {
                eprintln!("{why}");
                ExitCode::from(code)
            }
        }
    }
}

impl From<deps::Not> for Fault {
    fn from(not: deps::Not) -> Fault {
        match not {
            deps::Not::Settings(refused) => Fault::Settings(refused),
            deps::Not::Said(why) => Fault::Said(why, 1),
        }
    }
}

/// Tells of all, and ends as the first says.
fn told_all(faults: Vec<Fault>) -> ExitCode {
    let codes: Vec<ExitCode> = faults.into_iter().map(|f| f.tell(false)).collect();
    codes.into_iter().next().unwrap_or(ExitCode::SUCCESS)
}

/// Hands every program of the package to `one`, which gives the files that it looked at. None is a program that an earlier one
/// imports.
fn each_program(project: &Project, mut one: impl FnMut(&str) -> Vec<std::path::PathBuf>) -> Result<(), Fault> {
    let mut read = HashSet::new();
    for path in project.programs().map_err(|(path, e)| Fault::io(&path, e))? {
        if !paths::canonical(&path).is_ok_and(|p| read.contains(&p)) {
            read.extend(one(&path.display().to_string()));
        }
    }
    Ok(())
}

/// Does it with the package around this folder.
fn whole(todo: Todo) -> ExitCode {
    let project = match Project::here() {
        Ok(Some(project)) => project,
        Ok(None) => {
            eprintln!("this folder is in no package: there is no `{}` with a `[package]` here or above. Name a FILE, or make a package with `wave new NAME`", settings::FILE);
            return ExitCode::from(2);
        }
        Err(refused) => return unsettled(refused, todo.json()),
    };
    if let Todo::Check(_) = todo {
        let (mut told, mut fine, mut in_c) = (HashSet::new(), true, 0);
        match publish::differs(&project) {
            Ok(changes) => for c in changes {
                if todo.json() { println!("{}", publish::record(&c)) } else { println!("{}: {} {} {}", publish::PROMISES, c.class.word(), c.def, c.what) }
            },
            Err(why) => {
                eprintln!("{why}");
                return ExitCode::FAILURE;
            }
        }
        let done = each_program(&project, |path| {
            let (ok, tests, files) = checked(path, &todo, Some(&mut told));
            fine &= ok;
            in_c += tests;
            files
        });
        if let Err(fault) = done {
            return fault.tell(todo.json());
        }
        left_to("`wave ci`", in_c, &todo);
        return if fine { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    }
    let library = matches!(&todo, Todo::Build(b) if b.kind == Made::Library);
    let Some(path) = project.start(library) else {
        eprintln!("`{}` has no `{}.wave`, so there is nothing to start", project.packages[0].name, if library { &project.packages[0].name } else { package::MAIN });
        return ExitCode::from(2);
    };
    let path = path.display().to_string();
    let mut todo = todo;
    if let Todo::Build(build) = &mut todo && build.out.is_empty() {
        let out = project.out();
        if let Err(e) = std::fs::create_dir_all(&out) {
            return written(Err(e), &out.display().to_string());
        }
        build.out = out.join(&project.packages[0].name).display().to_string();
    }
    let args: Vec<String> = [path.clone()].into_iter().chain(std::env::args().skip_while(|a| a != "--").skip(1)).collect();
    with_program(&path, &args, todo)
}

fn read(path: &str) -> Result<String, Fault> {
    std::fs::read_to_string(path).map_err(|e| Fault::Said(format!("cannot read {path}: {e}"), 2))
}

/// Reads the program that starts in `path`, and the settings around it.
fn load(path: &str) -> Result<Arc<Source>, Fault> {
    let src = read(path)?;
    let project = Project::around(std::path::Path::new(path)).map_err(Fault::Settings)?;
    Ok(Arc::new(Source::load(path, &HashMap::from([(String::new(), src)]), Arc::new(project))))
}

fn laid_out(path: &str) -> ExitCode {
    match layout(path) {
        Ok((src, done)) if done == src => ExitCode::SUCCESS,
        Ok((_, done)) => written(std::fs::write(path, done), path),
        Err(fault) => fault.tell(false),
    }
}

/// The text of a file, and the same in the one layout.
fn layout(path: &str) -> Result<(String, String), Fault> {
    let src = read(path)?;
    match format::format(&src) {
        Ok(done) => Ok((src, done)),
        Err(d) => Err(Fault::Program(Arc::new(Source::alone(path, src)), vec![d])),
    }
}

/// What `check` found in one program, which is there if it can be compiled.
struct Look {
    source: Arc<Source>,
    /// Only `wave ci` takes it, which Windows has not.
    #[cfg_attr(windows, allow(dead_code))]
    program: Option<(types::World, hir::Program)>,
    /// Whether nothing refuses it, told here or before.
    fine: bool,
    diags: Vec<Diag>,
}

impl Look {
    /// Where the program is one of several, that is without what was `told` before.
    fn at(source: Arc<Source>, todo: &Todo, told: Option<&mut HashSet<String>>) -> Look {
        let (program, mut diags) = examined(source.clone(), todo);
        let fine = !diags.iter().any(Diag::refuses);
        carry::effects(&source, &mut diags, found);
        if let Some(told) = told {
            diags.retain(|d| told.insert(format!("{}:{}:{} {} {}", source.path(d.at), d.at.line, d.at.col, d.code, d.message)));
        }
        settle(&source, &mut diags);
        Look { source, program, fine, diags }
    }

    /// All but the tests that wait for C, of which there is one line for all programs.
    fn people(&self) {
        report::people(&self.source, self.diags.iter().filter(|d| !d.waits_for_c()));
        let easy = self.diags.iter().filter(|d| d.fixes.iter().any(|f| f.class == Class::Mechanical)).count();
        if easy > 0 {
            println!("    fix: `wave check --fix` makes each change here that needs no decision, {easy} in all");
        }
    }

    /// The files of the package that it is made of.
    fn files(&self) -> Vec<std::path::PathBuf> {
        self.source.parts.iter().filter(|p| p.package == 0).filter_map(|p| paths::canonical(std::path::Path::new(&p.path)).ok()).collect()
    }
}

/// Checks one program and says what is wrong. Where it is one of several, that is without what was `told` before. Gives how many
/// tests wait for C, and the files that were looked at.
fn checked(path: &str, todo: &Todo, told: Option<&mut HashSet<String>>) -> (bool, usize, Vec<std::path::PathBuf>) {
    let Todo::Check(options) = todo else { unreachable!("only `check` looks at several programs") };
    let mut source = match load(path) {
        Ok(source) => source,
        Err(fault) => {
            _ = fault.tell(todo.json());
            return (false, 0, vec![]);
        }
    };
    if options.contains(&Extra::Fix) {
        let fixed = fixed(source.clone());
        if let Err((path, e)) = replaced(&source, &fixed.texts()) {
            _ = written(Err(e), &path);
            return (false, 0, vec![]);
        }
        source = fixed;
    }
    let several = told.is_some();
    let look = Look::at(source, todo, told);
    if todo.json() {
        let defs = if look.source.slips.is_empty() { look.source.defs() } else { Vec::new() };
        look.diags.iter().for_each(|d| println!("{}", report::json(&look.source, &defs, d, several)));
    } else {
        look.people();
    }
    (look.fine, look.diags.iter().filter(|d| d.waits_for_c()).count(), look.files())
}

/// Says who runs the tests that `check` did not. It starts no C, since nobody expects a check to do what C may do. As records
/// they have been told already.
fn left_to(who: &str, tests: usize, todo: &Todo) {
    if tests > 0 && !todo.json() {
        println!("{}", if tests == 1 { format!("1 test calls C, {who} runs it") } else { format!("{tests} tests call C, {who} runs them") });
    }
}

/// Does it with the program that starts in `path`, which `args` name with what it is given.
fn with_program(path: &str, args: &[String], todo: Todo) -> ExitCode {
    if let Todo::Check(_) = todo {
        let (fine, in_c, _) = checked(path, &todo, None);
        left_to("a program that `wave build --tests` makes", in_c, &todo);
        return if fine { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    }
    let source = match load(path) {
        Ok(source) => source,
        Err(fault) => return fault.tell(todo.json()),
    };
    match &todo {
        Todo::Edit => return edit(&source),
        Todo::Facts(def) => return answered(def, facts(source, def)),
        Todo::Context(def, budget) => return answered(def, context(source, def, *budget)),
        Todo::Check(_) | Todo::Run(_) | Todo::Build(_) | Todo::Fmt => {}
    }
    let (checked, diags) = examined(source.clone(), &todo);
    let Some((world, mut program)) = checked.filter(|_| !diags.iter().any(Diag::refuses)) else {
        report::people(&source, &diags);
        return ExitCode::FAILURE;
    };
    if let Todo::Build(build) = todo {
        return build.make(&world, &mut program, path).map_or_else(told_all, |()| ExitCode::SUCCESS);
    }
    let start = match begins(&program, path) {
        Ok(start) => start,
        Err(fault) => return fault.tell(false),
    };
    if let Some(why) = system::run(&start.sig.needs) {
        return Fault::Said(format!("{path}: {why}"), 2).tell(false);
    }
    // The program's own name comes first, as everywhere.
    let order = if let Todo::Run(Some(seed)) = todo { Order::Played(seed) } else { Order::Real };
    match played(&world, &program, Files::Real, order, |cx| cx.main(args.to_vec()).map(|code| cx.over(path, code))) {
        Ok(code) => ExitCode::from(code),
        Err(t) => {
            t.tell(&source);
            ExitCode::from(TRAPPED)
        }
    }
}

/// Whether there is something to start.
fn begins<'p>(program: &'p hir::Program, path: &str) -> Result<&'p hir::Func, Fault> {
    let main = program.fns.iter().find(|f| f.module.is_empty() && f.name == "main" && f.sig.kind == ast::FnKind::Plain);
    main.ok_or_else(|| Fault::Said(format!("{path} has no `fn main`"), 2))
}

/// Tells what is wrong in a `wave.toml`. A record for agents names a file only beside the root's, so its message says it.
fn unsettled(wrong: settings::Refused, json: bool) -> ExitCode {
    let file = Source::alone(&wrong.path, wrong.text);
    for d in &wrong.diags {
        if json {
            println!("{}", report::json(&file, &[], &Diag { message: format!("{}: {}", settings::FILE, d.message), ..d.clone() }, false));
        } else {
            report::people(&file, std::slice::from_ref(d));
        }
    }
    ExitCode::FAILURE
}

/// Makes the changes that standard input asks for, or none of them.
fn edit(source: &Source) -> ExitCode {
    let request = std::io::read_to_string(std::io::stdin()).ok().and_then(|r| Json::read(&r)).unwrap_or(Json::Null);
    match edit::edited(source, &request) {
        Ok(new) => {
            if let Err((path, e)) = replaced(source, &new) {
                return written(Err(e), &path);
            }
            println!("{}", edit::reply(&source.with(&new), &request, None));
            ExitCode::SUCCESS
        }
        Err(why) => {
            println!("{}", edit::reply(source, &request, Some(why)));
            ExitCode::FAILURE
        }
    }
}

/// Gives the files of `source` these texts: all that differ, or none, and then which could not be written.
fn replaced(source: &Source, new: &Texts) -> Result<(), (String, std::io::Error)> {
    let old = source.texts();
    let changed: Vec<(&String, &String)> = source.parts.iter().filter(|p| new[&p.module] != old[&p.module]).map(|p| (&p.path, &p.module)).collect();
    // Nothing changes before each has said that it can.
    for (path, _) in &changed {
        std::fs::OpenOptions::new().write(true).open(path).map_err(|e| (path.to_string(), e))?;
    }
    for (i, (path, module)) in changed.iter().enumerate() {
        if let Err(e) = std::fs::write(path, &new[*module]) {
            changed[..=i].iter().for_each(|(path, module)| drop(std::fs::write(path, &old[*module])));
            return Err((path.to_string(), e));
        }
    }
    Ok(())
}

/// Prints the answer to a question about a definition, or why there is none.
fn answered(def: &str, answer: Result<Json, String>) -> ExitCode {
    let code = if answer.is_ok() { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    println!("{}", answer.unwrap_or_else(|why| json::map([("schema", Json::Int(1)), ("def", json::text(def)), ("why", json::text(why))])));
    code
}

fn first_error(source: &Source, diags: &[Diag]) -> String {
    let d = diags.iter().find(|d| d.refuses()).expect("a refused program has an error");
    let file = if source.number(d.at) > 0 { format!(" of `{}`", source.path(d.at)) } else { String::new() };
    format!("the program is refused, first at line {}{file}: {} {}", d.at.line, d.code, d.message)
}

fn facts(source: Arc<Source>, def: &str) -> Result<Json, String> {
    let (world, program, _) = check(source.clone()).map_err(|r| first_error(&source, &r.diags))?;
    facts::facts(&world, &program, &source.defs(), def)
}

/// An agent asks this while it repairs a program, so bodies may be wrong. Names and signatures must be known.
fn context(source: Arc<Source>, def: &str, budget: usize) -> Result<Json, String> {
    let defs = source.defs();
    match check(source.clone()) {
        Ok((world, program, _)) => {
            let failed = try_examples(&world, &program, 0);
            context::context(&world, &program, &defs, def, budget, Some(&|at| !failed.iter().any(|d| d.at == at)))
        }
        Err(refused) if refused.stage >= Stage::Bodies => {
            let world = types::collect(source).0;
            context::context(&world, &check::check(&world).0, &defs, def, budget, None)
        }
        Err(refused) => Err(first_error(&source, &refused.diags)),
    }
}

/// What Clang prints for this input: its result and its remarks.
fn clang(args: &[&str], input: &str) -> Result<(String, String), String> {
    let run = || {
        fed(Command::new("clang").args(args).stdout(Stdio::piped()).stderr(Stdio::piped()), input)?.wait_with_output()
    };
    let out = run().map_err(|e: std::io::Error| format!("clang: {e}"))?;
    let said = |bytes| String::from_utf8_lossy(bytes).into_owned();
    if out.status.success() {
        return Ok((said(&out.stdout), said(&out.stderr)));
    }
    // It may as well have been stopped from outside, or have found no room on the disk. Only its own words tell.
    eprintln!("clang ended with {}:\n{}", out.status, said(&out.stderr));
    Err("clang refused the C, which is a mistake in `wave`".into())
}

/// Starts `command` with `input` to read.
fn fed(command: &mut Command, input: &str) -> std::io::Result<Child> {
    let mut child = command.stdin(Stdio::piped()).spawn()?;
    child.stdin.take().unwrap().write_all(input.as_bytes())?;
    Ok(child)
}

fn explained(code: &str) -> ExitCode {
    let Some(e) = explain::ENTRIES.iter().find(|e| e.code == code) else {
        if let Some(text) = explain::module(code) {
            print!("{text}");
            return ExitCode::SUCCESS;
        }
        eprintln!("there is no code and no module of the library `{code}`");
        return ExitCode::from(2);
    };
    println!("{}: {}\n\nRefused or remarked on:\n\n{}\nFine:\n\n{}", e.code, e.rule, explain::shown(e.refused), explain::shown(e.accepted));
    ExitCode::SUCCESS
}

enum Todo {
    Check(Vec<Extra>),
    /// With a seed the tasks play on simulated time.
    Run(Option<u64>),
    Build(Build),
    Fmt,
    Edit,
    Facts(String),
    Context(String, usize),
}

/// What `check` does on request.
#[derive(PartialEq)]
enum Extra {
    Json,
    Fix,
    Mutate,
    Fuzz,
    Seed(u64),
}

impl Todo {
    fn json(&self) -> bool {
        matches!(self, Todo::Check(options) if options.contains(&Extra::Json))
    }

    /// What to do, and the path of the program. Without one it is the package around this folder.
    fn read<'a>(words: &[&'a str]) -> Option<(Todo, Option<&'a str>)> {
        let mut rest = match words {
            ["fmt", path] => return Some((Todo::Fmt, Some(path))),
            ["facts", path, def] => return Some((Todo::Facts(def.to_string()), Some(path))),
            ["context", path, def] => return Some((Todo::Context(def.to_string(), BUDGET), Some(path))),
            ["context", path, def, "--budget", n] => return Some((Todo::Context(def.to_string(), n.parse().ok()?), Some(path))),
            ["edit", path] => return Some((Todo::Edit, Some(path))),
            ["run"] | ["run", "--", ..] => return Some((Todo::Run(None), None)),
            ["run", "--seed", n] | ["run", "--seed", n, "--", ..] => return Some((Todo::Run(Some(n.parse().ok()?)), None)),
            ["run", "--seed", n, path, ..] => return Some((Todo::Run(Some(n.parse().ok()?)), Some(path))),
            ["run", path, ..] => return Some((Todo::Run(None), Some(path))),
            ["build", rest @ ..] => return Build::read(rest).map(|(build, path)| (Todo::Build(build), path)),
            ["check", rest @ ..] => rest,
            _ => return None,
        };
        let (mut extra, mut file) = (Vec::new(), None);
        loop {
            rest = match rest {
                ["--json", rest @ ..] => {
                    extra.push(Extra::Json);
                    rest
                }
                ["--fix", rest @ ..] => {
                    extra.push(Extra::Fix);
                    rest
                }
                ["--mutate", rest @ ..] => {
                    extra.push(Extra::Mutate);
                    rest
                }
                ["--fuzz", rest @ ..] => {
                    extra.push(Extra::Fuzz);
                    rest
                }
                ["--seed", n, rest @ ..] => {
                    extra.push(Extra::Seed(n.parse().ok()?));
                    rest
                }
                [path, rest @ ..] if !path.starts_with('-') && file.is_none() => {
                    file = Some(*path);
                    rest
                }
                [] => return Some((Todo::Check(extra), file)),
                _ => return None,
            }
        }
    }
}

/// What Clang makes.
#[derive(Clone, Copy, PartialEq)]
enum Made {
    Program,
    /// It runs the examples and tests.
    Tests,
    /// Two libraries and a header, from the exports.
    Library,
}

struct Build {
    /// "" where nobody named it and the package decides.
    out: String,
    /// The processors to hold code for, where somebody named them.
    cpu: Option<String>,
    sanitize: bool,
    /// Whether the `audit` clauses run in what is built.
    audit: bool,
    kind: Made,
    /// `--threads` and `--pieces` are not in the usage: they are there for the tools that compare what has to be the same.
    lowering: emit::Lowering,
    cut: emit::Cut,
}

/// How a build ended.
enum Built {
    Yes,
    /// Clang said why.
    No,
    /// The linker named what it did not find: functions that an `extern` may declare, and others that C uses.
    Missed(Vec<String>, Vec<settings::Refused>),
    /// By what `wave.toml` asks for.
    Refused(settings::Refused),
}

impl Build {
    /// What to make, and the path of the program. Options may stand in any order, and on both sides of it.
    fn read<'a>(mut words: &[&'a str]) -> Option<(Build, Option<&'a str>)> {
        let mut file = None;
        let mut build = Build { out: String::new(), cpu: None, sanitize: false, audit: false, kind: Made::Program, lowering: emit::Lowering::Machines, cut: emit::Cut::Usual };
        while let [word, rest @ ..] = words {
            words = rest;
            match (*word, rest) {
                ("-o", [out, rest @ ..]) => (build.out, words) = (out.to_string(), rest),
                ("--cpu", [list, rest @ ..]) => (build.cpu, words) = (Some(list.to_string()), rest),
                ("--sanitize", _) => build.sanitize = true,
                ("--audit", _) => build.audit = true,
                ("--tests", _) if build.kind == Made::Program => build.kind = Made::Tests,
                ("--lib", _) if build.kind == Made::Program => build.kind = Made::Library,
                ("--threads", _) => build.lowering = emit::Lowering::Threads,
                ("--pieces", _) => build.cut = emit::Cut::Each,
                (path, _) if !path.starts_with('-') && file.is_none() => file = Some(path),
                _ => return None,
            }
        }
        // Each task on a thread of its own is for programs to be compared with.
        if build.kind == Made::Library && build.lowering != emit::Lowering::Machines {
            return None;
        }
        if let Some(path) = file && build.out.is_empty() {
            build.out = std::path::Path::new(path).file_stem().map_or(Some(""), |s| s.to_str())?.into();
        }
        Some((build, file))
    }

    /// What every name in a library begins with, if this makes one and it can have that name.
    fn library_name(&self) -> Option<&str> {
        library::name(self.out.strip_suffix(".c").unwrap_or(&self.out)).filter(|_| self.kind == Made::Library)
    }

    /// Compares what the program says of C with its headers, and compiles all.
    fn make(&self, world: &types::World, program: &mut hir::Program, path: &str) -> Result<(), Vec<Fault>> {
        if self.kind == Made::Program {
            begins(program, path).map_err(|f| vec![f])?;
        }
        let source = &world.source;
        let shown = self.library_name().map_or(Vec::new(), |name| export::seen(world, program, name));
        let c = source.c().map_err(|refused| vec![Fault::Settings(refused)])?;
        for package in source.packages() {
            match headers::compare(world, program, &shown, package) {
                Ok(Ok(symbols)) => program.symbols.extend(symbols),
                Ok(Err(headers::Wrong::Program(diags))) => return Err(vec![Fault::Program(source.clone(), diags)]),
                Ok(Err(headers::Wrong::Settings(d))) => return Err(vec![Fault::Settings(source.project.packages[package].c.as_ref().unwrap().refused(d))]),
                Err(e) => return Err(vec![Fault::io("clang", e)]),
            }
        }
        self.compile(world, program, path, &c)
    }

    /// Writes the header, and beside it the libraries, or the C of them.
    fn library(&self, world: &types::World, program: &hir::Program, path: &str, lib: &[&settings::C]) -> Result<(), Vec<Fault>> {
        let said = |why: String| vec![Fault::Said(format!("{path}: {why}"), 2)];
        let at = |at: Span, why| vec![Fault::At(world.source.clone(), at, why, 2)];
        let out = self.out.strip_suffix(".c").unwrap_or(&self.out);
        let name = self.library_name().ok_or_else(|| said(format!("`{out}` is no name for a library: every name in its header begins with it, so it has only small letters, digits and `_`; `-o` gives another")))?;
        if export::exports(program).next().is_none() {
            return Err(said("it has no `pub extern fn`, so there is nothing to call".into()));
        }
        let cpus = self.cpu.as_ref().map_or(Ok(vec![]), |list| cpu::named(list)).map_err(said)?;
        if cpus.len() > 1 {
            return Err(said("E0001 not in 0.3: a library for several processors; `--cpu` takes one of them".into()));
        }
        let clashes = export::clashes(world, program, name);
        if let Some(d) = clashes.first() {
            return Err(at(d.at, format!("{} {}", d.code, d.message)));
        }
        let c = emit::emit(world, program, emit::Root::Library(name), self.lowering, self.cut, self.audit).map_err(|refused| not_yet(world, refused))?;
        if let Some((f, called)) = export::hides(program, name, &(c.c.clone() + &if c.driver { driver::text() } else { String::new() })) {
            return Err(at(f.at, format!("E0805 the export `{}` is called `{called}` in C, and the runtime has something of that name; `-o` gives the library another", f.name)));
        }
        let failed = |e| said(format!("{out}: {e}"));
        let seen = export::seen(world, program, name);
        let system = linked(lib);
        let from = std::path::Path::new(path).file_name().unwrap_or_default().to_string_lossy();
        let header = || std::fs::write(format!("{out}.h"), export::header(world, program, name, &from, (!system.is_empty()).then(|| system.join(" ")).as_deref()));
        if out != self.out {
            return header().and_then(|()| std::fs::write(&self.out, by_hand(lib) + &c.c)).map_err(failed);
        }
        let cpu = cpus.first().map_or(vec![], |cpu| [cpu::ARCH, cpu.flags].concat());
        let base = [&cpu, library::HIDDEN].concat();
        let built = with_folder(out, |dir| {
            let mut objects = match self.parts(&c, dir, &base, lib)? {
                Ok(objects) => objects,
                Err(not) => return Ok(Ok(not)),
            };
            for object in &objects {
                let theirs = native::shown(&std::fs::read(object)?).ok_or_else(|| std::io::Error::other("an object that Clang made cannot be read"))?;
                if let Some((called, place)) = seen.iter().find(|s| theirs.contains(&s.0)) {
                    return Ok(Err(at(*place, format!("E0805 the library would show `{called}`, and its own C has something of that name; `-o` gives the library another"))));
                }
            }
            let Ok(own) = cache::objects(dir, &[self.unit("own".into(), &c.c, &base)])? else { return Ok(Ok(Built::No)) };
            objects.extend(own);
            let linked: Vec<&str> = system.iter().map(String::as_str).collect();
            let names: Vec<String> = seen.iter().map(|s| s.0.clone()).collect();
            let parts = library::Parts { objects: &objects, seen: &names, system: &linked };
            let flags = [&cpu, self.checks()].concat();
            Ok(Ok(library::build(&parts, dir, out, name, &flags, self.sanitize)?.map_or(Built::Yes, |said| unlinked(&said, program, lib, dir))))
        });
        ended(built.map_err(failed)??, world, program, path)?;
        if !system.is_empty() {
            println!("a program with lib{name}.a is linked with {} as well", system.join(" "));
        }
        header().map_err(failed)
    }

    fn compile(&self, world: &types::World, program: &hir::Program, path: &str, c: &[&settings::C]) -> Result<(), Vec<Fault>> {
        if self.kind == Made::Library {
            return self.library(world, program, path, c);
        }
        let to_c = self.out.ends_with(".c");
        let cpus = match &self.cpu {
            Some(_) if to_c => Err("the C is the same for every processor, so `--cpu` has no use there".into()),
            Some(list) => cpu::named(list),
            None => Ok(cpu::usual()),
        };
        let cpus = cpus.map_err(|why| vec![Fault::Said(why, 2)])?;
        let root = if self.kind == Made::Tests { emit::Root::Tests } else { emit::Root::Main };
        let done = emit::emit(world, program, root, self.lowering, self.cut, self.audit).map_err(|refused| not_yet(world, refused))?;
        if to_c {
            return std::fs::write(&self.out, by_hand(c) + &done.c).map_err(|e| vec![Fault::io(&self.out, e)]);
        }
        let built = self.clang(&done, &cpus, path, program, c).map_err(|e| vec![Fault::io("clang", e)])?;
        ended(built, world, program, path)
    }

    /// Compiles and links. Code for several processors is compiled at the same time.
    fn clang(&self, emitted: &emit::Emitted, cpus: &[&cpu::Cpu], path: &str, program: &hir::Program, c: &[&settings::C]) -> std::io::Result<Built> {
        // Every processor can run the last row of a list, and with it the driver and what stands before the choice.
        let base = if cpus.is_empty() { vec![] } else { [cpu::ARCH, cpu::X86.last().unwrap().flags].concat() };
        // The most that Apple's linker gives the first thread.
        let stack: &[&str] = if cfg!(target_os = "macos") && emitted.called_back { &["-Wl,-stack_size,0x20000000"] } else { &[] };
        let library = linked(c);
        with_folder(&self.out, |dir| {
            let given = match self.parts(emitted, dir, &base, c)? {
                Ok(given) => given,
                Err(not) => return Ok(not),
            };
            let Ok(own) = cache::objects(dir, &self.units(emitted, cpus))? else { return Ok(Built::No) };
            // A library stands behind all that uses it, for linkers that read once from left to right.
            let objects: Vec<&str> = own.iter().chain(&given).chain(&library).map(String::as_str).collect();
            let link = [&base, &["-o", &self.out][..], stack, &["-x", "none"], &objects].concat();
            let mut clang = Command::new("clang");
            clang.args(self.checks()).stderr(Stdio::piped());
            let linker = if cpus.is_empty() { clang.args(link).args(["-lm", "-w"]).spawn()? } else { fed(clang.args(CLANG).args(link), &cpu::chooser(path, cpus))? };
            Ok(driver::failed(linker)?.map_or(Built::Yes, |said| unlinked(&said, program, c, dir)))
        })
    }

    /// The program's own C, in pieces or once for each processor.
    fn units(&self, program: &emit::Emitted, cpus: &[&cpu::Cpu]) -> Vec<cache::Unit> {
        // Pieces call each other by names that the code for another processor has too.
        let texts = if cpus.len() > 1 || program.pieces.is_empty() { std::slice::from_ref(&program.c) } else { &program.pieces };
        if cpus.is_empty() {
            return texts.iter().enumerate().map(|(i, text)| self.unit(format!("piece{i}"), text, &[])).collect();
        }
        let of = |cpu: &&cpu::Cpu| {
            let entry = format!("-Dmain={}", cpu::entry(cpu));
            texts.iter().enumerate().map(|(i, text)| self.unit(format!("{}.{i}", cpu.name), text, &[cpu::ARCH, cpu.flags, &[&entry]].concat())).collect::<Vec<_>>()
        };
        cpus.iter().flat_map(of).collect()
    }

    /// C that `wave` wrote, to be compiled with `more`.
    fn unit(&self, name: String, text: &str, more: &[&str]) -> cache::Unit {
        cache::Unit { name, text: text.as_bytes().into(), from: cache::From::Wave(String::new()), flags: [CLANG, self.checks(), more].concat().iter().map(|f| f.to_string()).collect() }
    }

    /// The objects that the program is linked with, made in the empty folder `dir`.
    fn parts(&self, program: &emit::Emitted, dir: &str, base: &[&str], c: &[&settings::C]) -> std::io::Result<Result<Vec<String>, Built>> {
        let mut objects = Vec::new();
        match native::all(c, dir, base, self.checks())? {
            Ok(all) => objects.extend(all),
            Err(refused) => return Ok(Err(Built::Refused(refused))),
        }
        if program.driver {
            match driver::compile(dir, &[base, self.checks()].concat())? {
                Some(all) => objects.extend(all),
                None => return Ok(Err(Built::No)),
            }
        }
        Ok(Ok(objects))
    }

    fn checks(&self) -> &'static [&'static str] {
        if self.sanitize { SANITIZE } else { &[] }
    }
}

/// What the C backend does not have.
fn not_yet(world: &types::World, refused: Vec<(Span, String)>) -> Vec<Fault> {
    refused.into_iter().map(|(at, what)| Fault::At(world.source.clone(), at, format!("not yet in the C backend: {what}"), 1)).collect()
}

/// Gives `make` an empty folder beside `out`, which is gone when it is done.
fn with_folder<T>(out: &str, make: impl FnOnce(&str) -> std::io::Result<T>) -> std::io::Result<T> {
    let dir = format!("{out}.{}.parts", std::process::id());
    std::fs::create_dir(&dir)?;
    let done = make(&dir);
    std::fs::remove_dir_all(&dir)?;
    done
}

/// What stands above C that somebody else is to compile, if it needs more than itself.
fn by_hand(c: &[&settings::C]) -> String {
    if c.is_empty() {
        return String::new();
    }
    let all: Vec<String> = c.iter().flat_map(|c| c.sources.iter().map(|s| s.0.clone())).chain(linked(c)).collect();
    format!("// To compile this C by hand, link it with these of `{}`: {}\n", settings::FILE, all.join(" "))
}

/// What a linker is told of the libraries and frameworks of the system, each once.
fn linked(c: &[&settings::C]) -> Vec<String> {
    let mut all: Vec<String> = c.iter().flat_map(|c| c.linked()).collect();
    all.sort();
    all.dedup();
    all
}

/// What the linker missed, by what it `said`. The objects of `c` are still in `dir`.
fn unlinked(said: &str, program: &hir::Program, c: &[&settings::C], dir: &str) -> Built {
    let (ours, theirs): (Vec<String>, Vec<String>) = native::missed(said).into_iter().partition(|name| declares(program, name).is_some());
    let used = theirs.iter().filter_map(|name| {
        let (c, i) = native::user(c, dir, name)?;
        let (file, at) = &c.sources[i];
        Some(c.refused(missing(*at, format!("`{file}` uses `{name}`, and nothing that the program is linked with has that"))))
    });
    let used: Vec<_> = used.collect();
    if ours.is_empty() && used.is_empty() { Built::No } else { Built::Missed(ours, used) }
}

fn missing(at: ast::Span, why: String) -> Diag {
    let mut d = Diag::new("E0814", at, why);
    d.hint(format!("list the C file that has it in `sources` of `{}`, or name what the system has of it: the `library`, with `system = true`, or on macOS one of the `frameworks`", settings::FILE));
    d
}

/// The `extern` that stands for `name` of C.
fn declares<'a>(program: &'a hir::Program, name: &str) -> Option<&'a hir::Func> {
    // A header may have another name for the linker, and that of Apple puts a `_` in front.
    let quoted = [format!("\"{name}\""), format!("\"_{name}\"")];
    let has = |f: &hir::Func| program.symbols.get(&f.name).map_or(headers::in_c(&f.name) == name, |s| quoted.iter().any(|q| s.contains(q)));
    program.fns.iter().find(|f| f.sig.kind == ast::FnKind::C && has(f))
}

/// Why a build of `path` made nothing. What Clang said itself is told already.
fn ended(built: Built, world: &types::World, program: &hir::Program, path: &str) -> Result<(), Vec<Fault>> {
    match built {
        Built::Yes => Ok(()),
        Built::Missed(ours, theirs) => {
            let ours = ours.iter().filter_map(|name| declares(program, name)).map(|f| {
                let why = format!("nothing that the program is linked with has the C function `{}`, though a header declares it", headers::in_c(&f.name));
                Fault::Program(world.source.clone(), vec![missing(f.at, why)])
            });
            Err(ours.chain(theirs.into_iter().map(Fault::Settings)).collect())
        }
        Built::No if program.fns.iter().any(|f| f.sig.kind == ast::FnKind::C) => {
            Err(vec![Fault::Said(format!("{path} was not built. Where Clang names a C function above that it did not find, neither the C library nor `{}` has it", settings::FILE), 1)])
        }
        Built::No => Err(vec![Fault::Said(format!("clang refused the C for {path}, which is a mistake in `wave`"), 2)]),
        Built::Refused(why) => Err(vec![Fault::Settings(why)]),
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

/// How far a program got. A mistake hides every later stage.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Stage {
    Parse,
    Scope,
    Imports,
    Declarations,
    Bodies,
    /// Every check passed, and it needs what a later version has.
    Unbuilt,
}

impl Stage {
    fn word(self) -> &'static str {
        match self {
            Stage::Parse => "parse",
            Stage::Scope => "scope",
            Stage::Imports => "imports",
            Stage::Declarations => "declarations",
            Stage::Bodies => "bodies",
            Stage::Unbuilt => "unbuilt",
        }
    }
}

struct Refused {
    stage: Stage,
    diags: Vec<Diag>,
}

/// The checked program, with the remarks that refuse nothing. Nobody here changes the files of another package.
fn check(source: Arc<Source>) -> Result<(types::World, hir::Program, Vec<Diag>), Refused> {
    let tidy = |mut diags: Vec<Diag>| {
        diags.retain(|d| d.refuses() || source.own(d.at));
        for d in &mut diags {
            if !source.own(d.at) {
                // What is said of a ceiling can be done here.
                if d.code == "E0550" {
                    continue;
                }
                d.fixes.clear();
                let package = &source.project.packages[source.part(d.at).unwrap().package];
                d.hint(format!("this is in the package `{}`, which is not changed from here", package.name));
            }
            d.fixes.iter_mut().filter(|f| f.edits.iter().any(|e| !source.own(e.at()))).for_each(|f| (f.class, f.edits) = (Class::Semantic, vec![]));
        }
        diags
    };
    match check_all(source.clone()) {
        Ok((world, mut program, diags)) => {
            // Its author has tried them. Here they would only take time, and be somebody else's code that runs.
            program.fns.iter_mut().filter(|f| !source.own(f.at)).for_each(|f| f.examples.clear());
            program.tests.retain(|t| source.own(t.1));
            Ok((world, program, tidy(diags)))
        }
        Err(refused) => Err(Refused { diags: tidy(refused.diags), ..refused }),
    }
}

fn check_all(source: Arc<Source>) -> Result<(types::World, hir::Program, Vec<Diag>), Refused> {
    let refused = |stage| move |diags| Refused { stage, diags };
    let later = source.parts.iter().flat_map(|p| scope::later(&p.toks)).collect();
    // What a file that is not there would hold is missed everywhere.
    for (stage, diags) in [(Stage::Parse, source.slips.clone()), (Stage::Scope, later), (Stage::Imports, source.refused.clone())] {
        if !diags.is_empty() {
            return Err(refused(stage)(diags));
        }
    }
    let (mut world, diags) = types::collect(source.clone());
    if diags.iter().any(Diag::refuses) {
        let refusing = diags.into_iter().filter(Diag::refuses).collect();
        return Err(refused(Stage::Declarations)(refusing));
    }
    let declared = diags;
    let (mut program, mut found) = check::check(&world);
    let (again, unsaid) = reach::mark(&mut world, &program);
    if again {
        (program, found) = check::check(&world);
    }
    found.extend(unsaid);
    // What only a later version runs refuses nothing yet, so that it hides no mistake.
    let (mut unbuilt, mut diags): (Vec<Diag>, Vec<Diag>) = declared.into_iter().chain(found).partition(|d| d.code == diag::UNBUILT);
    // A body with a type error hides its own later checks, and nobody else's.
    let wrong = |from: usize, to: usize| diags.iter().any(|d| d.refuses() && (from..to).contains(&d.at.start));
    program.keep(|f| !wrong(f.at.start, f.body.end.end));
    program.tests.retain(|t| !wrong(t.1.start, t.1.end));
    diags.extend(export::clashes(&world, &program, export::ANY));
    let (wrong, let_go) = flow::check(&world, &program);
    diags.extend(wrong);
    program.let_go = let_go;
    diags.extend(ceiling::above(&world, &program));
    diags.extend(ceiling::hidden(&world));
    diags.extend(source.parts.iter().flat_map(|p| scope::unused(&source, p)));
    diags.sort_by_key(|d| d.at.start);
    if diags.iter().any(Diag::refuses) {
        return Err(refused(Stage::Bodies)(diags));
    }
    // Only a program that is right in every other way needs a finite number of types.
    let large = size::limits(&world, &program);
    if !large.is_empty() {
        diags.extend(large);
        return Err(refused(Stage::Bodies)(diags));
    }
    unbuilt.extend(export::unbuilt(&world, &program));
    unbuilt.sort_by_key(|d| d.at.start);
    // One of them is enough to say why it does not run.
    if let Some(first) = unbuilt.into_iter().next() {
        diags.push(Diag { code: "E0001", ..first });
        return Err(refused(Stage::Unbuilt)(diags));
    }
    Ok((world, program, diags))
}

/// Every check that `todo` asks for. There is a program if it can be compiled, even where an example or a test fails.
fn examined(source: Arc<Source>, todo: &Todo) -> (Option<(types::World, hir::Program)>, Vec<Diag>) {
    let (world, program, mut diags) = match check(source) {
        Ok(checked) => checked,
        Err(refused) => return (None, refused.diags),
    };
    let wrong = compute_constants(&world, &program);
    if !wrong.is_empty() {
        // Whatever uses one of them would only say the same again.
        diags.extend(wrong);
        return (None, diags);
    }
    let extra: &[Extra] = if let Todo::Check(extra) = todo { extra } else { &[] };
    let seed = extra.iter().find_map(|e| if let Extra::Seed(n) = e { Some(*n) } else { None }).unwrap_or(0);
    diags.extend(try_examples(&world, &program, seed));
    if !diags.iter().any(Diag::refuses) || matches!(todo, Todo::Check(_)) {
        diags.extend(trial::vacuity(&world, &program));
    }
    // What does not hold already needs no further search.
    if !diags.iter().any(Diag::refuses) {
        for e in extra {
            let found = match e {
                Extra::Mutate => trial::mutate(&world, &program),
                Extra::Fuzz => trial::fuzz(&world, &program, seed),
                Extra::Json | Extra::Fix | Extra::Seed(_) => continue,
            };
            // Each tries the contracts for itself, and may find the same.
            let known = |d: &Diag| diags.iter().any(|k| (k.code, k.at, &k.message) == (d.code, d.at, &d.message));
            let new: Vec<Diag> = found.into_iter().filter(|d| !known(d)).collect();
            diags.extend(new);
        }
    }
    (Some((world, program)), diags)
}

/// What is wrong with a program, or worth a remark.
fn found(source: Arc<Source>) -> Vec<Diag> {
    check(source).map_or_else(|r| r.diags, |(_, _, diags)| diags)
}

/// What an error says, wherever it stands.
fn said(d: &Diag) -> (&str, &str) {
    (d.code, &d.message)
}

/// How far a program gets, and what stands in its way there.
type Standing = (Stage, Vec<Diag>);

fn standing(source: &Arc<Source>) -> Standing {
    let (stage, mut found) = check(source.clone()).map_or_else(|r| (r.stage, r.diags), |(_, _, diags)| (Stage::Bodies, diags));
    found.sort_by(|a, b| said(a).cmp(&said(b)));
    (stage, found)
}

/// Whether `after` is `before` with one thing less, or got further.
fn better(before: (&Source, &Standing), after: (&Source, &Standing)) -> bool {
    let ((source, (old, left)), (changed, (new, found))) = (before, after);
    // A syntax error hides the next one, so that one must lie further down.
    let further = *old == Stage::Parse && *new == Stage::Parse && {
        // How much is not read, of the files that were there before.
        let unread = |of: &Source| source.parts.iter().filter_map(|old| {
            let part = of.parts.iter().find(|p| p.module == old.module)?;
            Some(part.end - of.slips.iter().map(|d| d.at.start).find(|at| (part.start..=part.end).contains(at))?)
        }).sum::<usize>();
        unread(changed) < unread(source)
    };
    new > old || further || new == old && found.len() < left.len() && within(found, left)
}

/// Whether each of `some` is in `all`, as many times. Both are in order.
fn within(some: &[Diag], all: &[Diag]) -> bool {
    let mut all = all.iter();
    some.iter().all(|x| all.any(|y| said(x) == said(y)))
}

/// What only asks the signature to say more: an effect, or an error that it can fail with. So does a block that can fail now
/// and has to be marked. That is the next step, and no dead end.
fn asks_for_more(d: &Diag) -> bool {
    d.code == "E0502" || d.code == "E0119" || d.code == "E0122" && d.fixes.iter().any(|f| !f.edits.is_empty())
}

/// The dead ends of `now` that `before` does not have. A syntax error hides all others, so what follows one says nothing of its fix.
fn brought(before: &Standing, now: &Standing) -> Vec<Diag> {
    if before.0 == Stage::Parse {
        return vec![];
    }
    let mut old: Vec<_> = before.1.iter().map(said).collect();
    now.1.iter().filter(|d| d.refuses() && !asks_for_more(d) && old.iter().position(|o| *o == said(d)).map(|i| old.remove(i)).is_none()).cloned().collect()
}

/// Whether one of `new` is about what `fix` wrote, or about the place that `d` is about. `all` are the changes made of `source`.
fn refused_there(new: &[Diag], d: &Diag, fix: &diag::Fix, source: &Source, all: &[diag::Edit], after: &Source) -> bool {
    let replaced = |edits: &[diag::Edit]| edits.iter().filter_map(|e| if let diag::Edit::Replace(at, text) = e { Some((*at, text.len())) } else { None }).collect::<Vec<_>>();
    let all = replaced(all);
    let end_after = |file: usize| after.parts.iter().find(|p| p.module == source.parts[file].module).map_or(0, |p| p.end);
    // An import may come in further up, so places are counted from the end of a file.
    let place = |at: ast::Span| {
        let file = source.number(at);
        let later = |from: usize| all.iter().filter(|(e, _)| source.number(*e) == file && e.start >= from).map(|(e, len)| *len as isize - (e.end - e.start) as isize).sum::<isize>();
        let end = |from: usize, more: isize| end_after(file) as isize - (source.parts[file].end - from) as isize - more;
        (end(at.start, later(at.start)), end(at.end, later(at.end + 1)))
    };
    let places: Vec<_> = replaced(&fix.edits).into_iter().map(|e| e.0).chain([d.at]).map(place).collect();
    let meets = |at: ast::Span| places.iter().any(|p| at.start as isize <= p.1 && p.0 <= at.end as isize);
    new.iter().any(|n| meets(n.at) || n.because.iter().any(|b| meets(b.0)))
}

/// One of the fixes: that of which diagnostic, and which of its own.
type Offer = (usize, usize);

/// Takes the first of `offers`, and with it all of its class that make the same change or one at another place, from other diagnostics.
fn together(diags: &[Diag], offers: &mut Vec<Offer>) -> Vec<Offer> {
    let fix = |(d, f): Offer| &diags[d].fixes[f];
    let mut taken: Vec<Offer> = Vec::new();
    // Where nothing else may go: the places in the order in which they were taken.
    let mut spans: Vec<(usize, usize)> = Vec::new();
    offers.retain(|&o| {
        let edits = &fix(o).edits;
        let places: Option<Vec<(usize, usize)>> = edits.iter().map(|e| if let diag::Edit::Replace(at, _) = e { Some((at.start, at.end)) } else { None }).collect();
        let first = taken.first().copied();
        let alike = first.is_none_or(|t| fix(t).class == fix(o).class);
        let same = alike && first.is_some_and(|t| fix(t).edits == *edits);
        let fits = match (first, &places) {
            (None, _) => true,
            (Some(_), Some(places)) => alike && !spans.is_empty() && taken.last().is_some_and(|t| t.0 != o.0) && !places.iter().any(|p| spans.iter().any(|s| p.0 <= s.1 && s.0 <= p.1)),
            (Some(_), None) => false,
        };
        if same || fits {
            taken.push(o);
            spans.extend(places.filter(|_| !same).into_iter().flatten());
        }
        !same && !fits
    });
    taken
}

/// All these changes.
fn edits(diags: &[Diag], offers: &[Offer]) -> Vec<diag::Edit> {
    let mut edits: Vec<diag::Edit> = Vec::new();
    for &(d, f) in offers {
        let new = &diags[d].fixes[f].edits;
        if !edits.starts_with(new) {
            edits.extend(new.iter().cloned());
        }
    }
    edits
}

/// The program with all these changes.
fn changed(source: &Source, diags: &[Diag], offers: &[Offer]) -> Arc<Source> {
    Arc::new(source.with(&source.applied(&edits(diags, offers))))
}

/// Tries every fix. One that the tool may make must leave the program better. Any other must rid it of this error, though
/// it may bring up the next one; a change that does not is left out, and only the advice stays. Where the next one is about
/// that very change, there is no such advice either.
fn settle(source: &Arc<Source>, diags: &mut [Diag]) {
    let mut offers: Vec<Offer> = diags.iter().enumerate().flat_map(|(d, of)| of.fixes.iter().enumerate().filter(|(_, f)| !f.edits.is_empty()).map(move |(f, _)| (d, f))).collect();
    if offers.is_empty() {
        return;
    }
    let before = standing(source);
    let mut useless: Vec<Offer> = Vec::new();
    while !offers.is_empty() {
        // A check for each would take a second for some hundred findings. When all keep their promise at once, each does.
        let mut open = vec![together(diags, &mut offers)];
        while let Some(group) = open.pop() {
            let after = changed(source, diags, &group);
            let now = standing(&after);
            let new = brought(&before, &now);
            if !new.is_empty() {
                let all = edits(diags, &group);
                useless.extend(group.iter().filter(|(d, f)| diags[*d].fixes[*f].class == Class::Semantic && refused_there(&new, &diags[*d], &diags[*d].fixes[*f], source, &all, &after)));
            }
            let gone = |d: &Diag, times: usize| {
                let same = |found: &[Diag]| found.iter().filter(|f| said(f) == said(d)).count();
                now.0 >= before.0 && same(&now.1) + times <= same(&before.1)
            };
            let first = &diags[group[0].0].fixes[group[0].1];
            if group.iter().all(|&(d, f)| diags[d].fixes[f].edits == first.edits) {
                let better = better((source, &before), (&after, &now));
                for (d, f) in group {
                    let gone = gone(&diags[d], 1);
                    let fix = &mut diags[d].fixes[f];
                    if fix.class == Class::Mechanical && !better {
                        fix.class = Class::Semantic;
                    }
                    if fix.class == Class::Semantic && !gone {
                        fix.edits.clear();
                    }
                }
                continue;
            }
            let alike = |d: usize| group.iter().filter(|o| said(&diags[o.0]) == said(&diags[d])).count();
            let kept = now.0 == before.0 && (first.class != Class::Mechanical || within(&now.1, &before.1)) && group.iter().all(|&(d, _)| gone(&diags[d], alike(d)));
            if !kept {
                let half = group.len() / 2;
                open.extend([group[half..].to_vec(), group[..half].to_vec()]);
            }
        }
    }
    for (d, of) in diags.iter_mut().enumerate() {
        let mut n = 0..;
        of.fixes.retain(|_| !useless.contains(&(d, n.next().unwrap())));
    }
}

/// The program with every mechanical fix made, one after the other, and laid out.
fn fixed(mut source: Arc<Source>) -> Arc<Source> {
    loop {
        let mut diags = found(source.clone());
        settle(&source, &mut diags);
        let mut offers: Vec<Offer> = diags.iter().enumerate().filter_map(|(d, of)| Some((d, of.fixes.iter().position(|f| f.class == Class::Mechanical)?))).collect();
        if offers.is_empty() {
            return Arc::new(source.with(&laid(&source)));
        }
        // Each makes the program better by itself, and nearly always all do that together as well.
        let some = together(&diags, &mut offers);
        let all = changed(&source, &diags, &some);
        source = if better((&source, &standing(&source)), (&all, &standing(&all))) { all } else { changed(&source, &diags, &some[..1]) };
    }
}

/// The text of each file, with those of the package in the one layout.
fn laid(source: &Source) -> Texts {
    let own = |module: &String| source.parts.iter().any(|p| p.module == *module && p.package == 0);
    source.texts().into_iter().map(|(m, text)| if own(&m) { (m, format::format(&text).unwrap_or(text)) } else { (m, text) }).collect()
}

/// Computes every constant, used or not, and tells of those that cannot be.
fn compute_constants(world: &types::World, program: &hir::Program) -> Vec<Diag> {
    let mut out: Vec<Diag> = Vec::new();
    for (name, _, value) in &program.consts {
        // Each has all the steps for itself, as when it is compiled.
        let Err(Some(trap)) = Interp::new(world, program, Files::in_memory()).known(name) else { continue };
        // One that uses a wrong one is not wrong itself.
        if out.iter().any(|d| trap.calls.contains(&d.def)) {
            continue;
        }
        let wrong = trap.calls.iter().find_map(|c| program.consts.iter().find(|k| k.0 == *c));
        let (name, at) = wrong.map_or((name, value.at), |k| (&k.0, k.2.at));
        let because = trap.calls.first().filter(|c| *c != name).map(|f| (trap.at, format!("it stops here, in `{f}`"))).into_iter().collect();
        out.push(Diag { def: name.clone(), because, ..Diag::new("E0615", at, format!("`{name}` cannot be computed: {}", trap.message)) });
    }
    // What C gets without a handler is as good as a constant.
    for f in &program.fns {
        let Some(e) = &f.fallback else { continue };
        let Err(Some(trap)) = Interp::new(world, program, Files::in_memory()).alone(0, "else", |cx| cx.example(e)) else { continue };
        out.push(Diag { def: f.name.clone(), ..Diag::new("E0615", e.at, format!("what C gets without `{}` cannot be computed: {}", f.name, trap.message)) });
    }
    out.sort_by_key(|d| d.at.start);
    out
}

/// Runs every `example`, `traps` and `test`, on files that exist only in memory.
fn try_examples(world: &types::World, program: &hir::Program, seed: u64) -> Vec<Diag> {
    let say = |code, at, def: &str, message| Some(Diag { def: def.into(), ..Diag::new(code, at, message) });
    let trapped = |t: Option<Box<Trap>>, at| t.map_or("it failed".to_string(), |t| {
        let file = if world.source.number(t.at) == world.source.number(at) { String::new() } else { format!("{}, ", world.source.path(t.at)) };
        format!("{file}line {}: {}", t.at.line, t.message)
    });
    let example = |f: &hir::Func, e: &hir::Example| {
        let mut cx = Interp::new(world, program, Files::in_memory());
        let got = cx.alone(f.locals.len(), "example", |cx| cx.example(&e.value));
        if cx.needs_c {
            return say(diag::CALLS_C, e.at, &f.name, "this example calls C, so only a compiled program can run it".into());
        }
        match (got, e.traps) {
            (Ok(Value::Bool(true)), false) | (Err(Some(_)), true) => None,
            (Ok(_), false) => say("E0610", e.at, &f.name, format!("this example is false{}", cx.sides(&e.value))),
            (Err(t), _) => say("E0611", e.at, &f.name, format!("this example did not finish: {}", trapped(t, e.at))),
            (Ok(_), true) => say("E0612", e.at, &f.name, "this was meant to trap, and it returned".into()),
        }
    };
    let test = |(name, at, locals, body): &(String, ast::Span, Vec<hir::Local>, hir::Block)| {
        let (needs_c, ended) = played(world, program, Files::in_memory(), Order::Played(seed), |cx| {
            let ended = cx.alone(locals.len(), "test", |cx| cx.test(body));
            (cx.needs_c, ended)
        });
        if needs_c {
            return say(diag::CALLS_C, *at, name, "this test calls C, so only a compiled program can run it".into());
        }
        let t = ended.err()?;
        say("E0613", *at, name, format!("this test failed: {}", trapped(t, *at)))
    };
    let examples: Vec<_> = program.fns.iter().flat_map(|f| f.examples.iter().map(move |e| (f, e))).collect();
    let jobs = examples.len() + program.tests.len();
    let found = crew::all(jobs, || (), |(), i| examples.get(i).map_or_else(|| test(&program.tests[i - examples.len()]), |(f, e)| example(f, e)));
    found.into_iter().flatten().collect()
}

#[cfg(test)]
mod tests {
    use super::{Class, Diag, Offer, ast, diag, together};

    /// What keeps a file with very many fixes from taking minutes: those in different places are tried in one check.
    #[test]
    fn fixes_at_different_places_are_tried_together() {
        let at = |n: usize| ast::Span { line: 1, col: 1, start: 2 * n, end: 2 * n };
        let diags: Vec<Diag> = (0..2000).map(|n| {
            let mut d = Diag::new("E0701", at(n), String::new());
            d.fixes.push(diag::Fix { class: Class::Mechanical, note: String::new(), edits: vec![diag::Edit::Replace(at(n), "await ".into())] });
            d
        }).collect();
        let mut offers: Vec<Offer> = (0..diags.len()).map(|d| (d, 0)).collect();
        assert_eq!((together(&diags, &mut offers).len(), offers.len()), (diags.len(), 0));
    }
}
