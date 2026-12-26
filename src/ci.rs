//! `wave ci`: all that has to hold before work is merged, as SPEC.md has it under "On a build server". Each step does what
//! another command does, and only the order, the end and what GitHub reads are made here.

use crate::crew::{self, Turn};
use crate::deps::{self, Own};
use crate::diag::Diag;
use crate::package::file_of;
use crate::project::{self, Project};
use crate::publish::{self, PROMISES};
use crate::settings::FILE;
use crate::store::LOCK;
use crate::unseen::harmless;
use crate::{Build, Fault, Look, Made, Todo, check, each_program, emit, export, hir, layout, load, package, types};
use std::collections::HashSet;
use std::ffi::{c_int, c_void};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;

unsafe extern "C" {
    fn dup2(from: c_int, to: c_int) -> c_int;
    fn getentropy(to: *mut c_void, len: usize) -> c_int;
}

/// What a step works with.
#[derive(Clone, Copy)]
enum Needs {
    Files,
    /// The package with all that it uses.
    Project,
    /// Programs that passed `check`.
    Checked,
}

/// A name, what it needs, and what does it: it gives what there is to say when all was right, and what it found. It failed if
/// one of these refuses something.
type Step = (&'static str, Needs, fn(&mut Work) -> (String, Vec<Finding>));

/// In the order in which they are done.
const STEPS: &[Step] = &[
    ("lock", Needs::Files, lock),
    ("layout", Needs::Files, laid_out),
    ("check", Needs::Project, checked),
    ("compiled", Needs::Checked, compiled),
    ("build", Needs::Checked, built),
    ("promise", Needs::Checked, promised),
];

impl Needs {
    /// The step that did not bring it.
    fn missing(self, work: &Work) -> Option<&'static str> {
        match self {
            Needs::Project | Needs::Checked if work.project.is_none() => Some("lock"),
            Needs::Checked if work.programs.is_none() => Some("check"),
            Needs::Files | Needs::Project | Needs::Checked => None,
        }
    }
}

struct Checked {
    path: String,
    world: types::World,
    program: hir::Program,
}

/// What the steps hand on.
struct Work {
    /// Of the package.
    folder: PathBuf,
    /// Empty at the start, and gone at the end.
    scratch: PathBuf,
    project: Option<Project>,
    programs: Option<Vec<Checked>>,
}

/// One thing to be told in the pull request.
#[derive(PartialEq)]
struct Finding {
    /// The file, the line and the column, where they are known.
    at: Option<(String, u32, u32)>,
    what: String,
    /// Or it is a remark.
    refuses: bool,
}

impl Finding {
    fn new(file: &Path, line: u32, what: String) -> Finding {
        Finding { at: Some((file.display().to_string(), line, 1)), what, refuses: true }
    }

    fn diag(path: &str, d: &Diag) -> Finding {
        Finding { at: Some((path.into(), d.at.line, d.at.col)), what: format!("{} {}", d.code, d.message), refuses: d.refuses() }
    }

    /// As `check` and `build` tell it, which is done here too.
    fn of(fault: Fault) -> Vec<Finding> {
        Turn::to_print();
        let found = match &fault {
            Fault::Program(source, diags) => diags.iter().map(|d| Finding::diag(source.path(d.at), d)).collect(),
            Fault::At(source, at, why, _) => vec![Finding { at: Some((source.path(*at).into(), at.line, at.col)), what: why.clone(), refuses: true }],
            Fault::Settings(refused) => refused.diags.iter().map(|d| Finding::diag(&refused.path, d)).collect(),
            Fault::Said(why, _) => vec![Finding { at: None, what: why.clone(), refuses: true }],
        };
        _ = fault.tell(false);
        found
    }

    fn all(faults: Vec<Fault>) -> Vec<Finding> {
        faults.into_iter().flat_map(Finding::of).collect()
    }

    /// Prints it too, where nothing else does.
    fn told(self) -> Finding {
        let place = self.at.as_ref().map_or(String::new(), |(file, line, _)| format!("{file}:{line}: "));
        println!("{}", harmless(&format!("{place}{}", self.what)));
        self
    }
}

pub fn ci() -> ExitCode {
    let folder = match project::package_around(Path::new("")) {
        Ok(Some((folder, _))) => folder,
        Ok(None) => {
            eprintln!("this folder is in no package: there is no `{FILE}` with a `[package]` here or above, so there is nothing that `wave ci` could look at");
            return ExitCode::from(2);
        }
        // The step `lock` says what is wrong there.
        Err(refused) => Path::new(&refused.path).parent().map_or_else(PathBuf::new, PathBuf::from),
    };
    let scratch = std::env::temp_dir().join(format!("wave-ci-{}", nobody_knows()));
    if let Err(e) = std::fs::DirBuilder::new().mode(0o700).create(&scratch) {
        return Fault::io(&scratch.display().to_string(), e).tell(false);
    }
    // Of two streams nobody can say which line came first, so a command could not switch off what the other one brings.
    // SAFETY: it takes two numbers, and one that is not open changes nothing.
    unsafe { dup2(1, 2) };
    let github = std::env::var("GITHUB_ACTIONS").is_ok_and(|v| v == "true").then(nobody_knows);
    if let Some(word) = &github {
        println!("::stop-commands::{word}");
    }
    let mut work = Work { folder, scratch, project: None, programs: None };
    let (mut lines, mut found, mut fine) = (Vec::new(), Vec::new(), true);
    for (name, needs, run) in STEPS {
        let (right, says) = match needs.missing(&work) {
            Some(other) => (false, format!("not run, since `{other}` failed")),
            None => {
                let (says, new) = run(&mut work);
                let wrong = new.iter().filter(|f| f.refuses).count();
                found.extend(new);
                (wrong == 0, if wrong == 0 { format!("fine: {says}") } else { format!("failed: {}", counted(wrong, "finding")) })
            }
        };
        fine &= right;
        lines.push(format!("{name:<8}  {says}"));
    }
    if let Err(e) = std::fs::remove_dir_all(&work.scratch) {
        println!("{}: {e}", work.scratch.display());
    }
    println!("\n{}", lines.join("\n"));
    if let Some(word) = &github {
        annotate(word, found);
    }
    if fine { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn counted(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

/// A word that is another one each time.
fn nobody_knows() -> String {
    let mut bytes = [0u8; 16];
    // SAFETY: there is room for so many.
    assert!(unsafe { getentropy(bytes.as_mut_ptr().cast(), bytes.len()) } == 0, "the system has no random numbers");
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

// ---- the steps

fn lock(work: &mut Work) -> (String, Vec<Finding>) {
    let (mut fetched, mut found) = (0, vec![]);
    match Own::here().and_then(|own| Ok((deps::stale(&own)?.1, own))) {
        Ok((lines, own)) => {
            fetched = own.store.locked.len();
            if !lines.is_empty() {
                let what = format!("`{LOCK}` does not fit `{FILE}`. `wave update` would change\n{}", lines.trim_end());
                found.push(Finding::new(&work.folder.join(LOCK), 1, what).told());
            }
        }
        Err(not) => found.extend(Finding::of(not.into())),
    }
    match Project::here() {
        Ok(project) => work.project = project,
        // Mostly it is the same as above.
        Err(refused) => if found.is_empty() { found.extend(Finding::of(Fault::Settings(refused))) },
    }
    (format!("`{LOCK}` has {}", counted(fetched, "package")), found)
}

fn laid_out(work: &mut Work) -> (String, Vec<Finding>) {
    let (mut files, mut found) = (vec![], vec![]);
    if let Err(e) = project::files(&work.folder, &mut files) {
        found.extend(Finding::of(Fault::io(&work.folder.display().to_string(), e)));
    }
    files.sort();
    for path in &files {
        match layout(&path.display().to_string()) {
            Ok((src, done)) => if src != done {
                let same = src.lines().zip(done.lines()).take_while(|(a, b)| a == b).count();
                found.push(Finding::new(path, same as u32 + 1, "`wave fmt` would change this file, here first".into()).told());
            },
            Err(fault) => found.extend(Finding::of(fault)),
        }
    }
    (counted(files.len(), "file"), found)
}

fn checked(work: &mut Work) -> (String, Vec<Finding>) {
    let project = work.project.as_ref().expect("the step needs it");
    let (todo, mut told, mut found) = (Todo::Check(vec![]), HashSet::new(), vec![]);
    let (mut programs, mut right) = (vec![], true);
    let done = each_program(project, |path| {
        let source = match load(path) {
            Ok(source) => source,
            Err(fault) => {
                right = false;
                found.extend(Finding::of(fault));
                return vec![];
            }
        };
        let look = Look::at(source, &todo, Some(&mut told));
        look.people();
        found.extend(look.diags.iter().map(|d| Finding::diag(look.source.path(d.at), d)));
        let files = look.files();
        right &= look.program.is_some();
        programs.extend(look.program.map(|(world, program)| Checked { path: path.into(), world, program }));
        files
    });
    if let Err(fault) = done {
        right = false;
        found.extend(Finding::of(fault));
    }
    let says = tried_out(programs.iter().map(|p| cases(&p.program)).sum());
    work.programs = right.then_some(programs);
    (says, found)
}

/// How many examples and tests there are to run.
fn cases(program: &hir::Program) -> usize {
    program.tests.len() + program.fns.iter().map(|f| f.examples.len()).sum::<usize>()
}

fn tried_out(cases: usize) -> String {
    if cases == 0 { "there are no examples and no tests".into() } else { format!("examples and tests: {cases}") }
}

fn wanted(kind: Made, out: String) -> Build {
    Build { out, cpu: None, sanitize: kind == Made::Tests, kind, lowering: emit::Lowering::Machines, cut: emit::Cut::Usual }
}

fn compiled(work: &mut Work) -> (String, Vec<Finding>) {
    let programs: Vec<Mutex<&mut Checked>> = work.programs.as_mut().expect("the step needs them").iter_mut().filter(|p| cases(&p.program) > 0).map(Mutex::new).collect();
    let ran = programs.iter().map(|p| cases(&p.lock().unwrap().program)).sum();
    let found = crew::all(programs.len(), || (), |(), i| tried(&work.scratch.join(i.to_string()), &mut programs[i].lock().unwrap()));
    (tried_out(ran), found.into_iter().flatten().collect())
}

/// Compiles the examples and tests of a program and runs them. What they print is C's as well, so it goes into a file: nobody
/// else hears a process that C left behind. They start in an empty folder, where no path leads to the project by accident.
fn tried(folder: &Path, p: &mut Checked) -> Vec<Finding> {
    let (tests, log, inside) = (folder.join("tests"), folder.join("log"), folder.join("inside"));
    if let Err(e) = std::fs::create_dir_all(&inside) {
        return Finding::of(Fault::io(&inside.display().to_string(), e));
    }
    if let Err(faults) = wanted(Made::Tests, tests.display().to_string()).make(&p.world, &mut p.program, &p.path) {
        return Finding::all(faults);
    }
    let ended = std::fs::File::create(&log).and_then(|file| Command::new(&tests).current_dir(&inside).stdin(Stdio::null()).stdout(file.try_clone()?).stderr(file).status());
    let ended = match ended {
        Ok(ended) if ended.success() => return vec![],
        Ok(ended) => ended,
        Err(e) => return Finding::of(Fault::io(&tests.display().to_string(), e)),
    };
    let said = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).into_owned();
    Turn::to_print();
    said.lines().for_each(|l| println!("{}", harmless(l)));
    // `wave_try` in runtime.h writes a line for each, and C may write one that looks like it. So only a place that there is counts.
    let one = |line: &str| {
        let (place, code) = line.rsplit_once(" went wrong: exit ")?;
        let part = p.world.source.parts.iter().filter(|part| part.package == 0).find(|part| place.strip_prefix(&part.path).is_some_and(|rest| rest.starts_with(':')))?;
        let (line, what) = place[part.path.len() + 1..].split_once(": ")?;
        Some(Finding::new(Path::new(&part.path), line.parse().ok()?, format!("{what} ends otherwise when it is compiled: exit {code}")))
    };
    let found: Vec<Finding> = said.lines().filter_map(one).collect();
    if found.is_empty() { vec![Finding::new(Path::new(&p.path), 1, format!("its examples and tests, compiled, ended with {ended}")).told()] } else { found }
}

fn built(work: &mut Work) -> (String, Vec<Finding>) {
    let project = work.project.as_ref().expect("the step needs it");
    let programs = work.programs.as_mut().expect("the step needs them");
    let (mut made, mut found) = (vec![], vec![]);
    let build = |kind, folder: &str, p: &mut Checked| {
        let out = work.scratch.join(folder);
        let done = std::fs::create_dir(&out).map_err(|e| vec![Fault::io(folder, e)]).and_then(|()| {
            wanted(kind, out.join(&project.packages[0].name).display().to_string()).make(&p.world, &mut p.program, &p.path)
        });
        done.err().map(Finding::all)
    };
    if let Some(p) = project.start(false).and_then(|main| programs.iter_mut().find(|p| Path::new(&p.path) == main)) {
        made.push("the program");
        found.extend(build(Made::Program, "program", p).into_iter().flatten());
    }
    if let Some(front) = project.start(true) {
        // Mostly a program that was looked at imports it, and it was none itself.
        let path = front.display().to_string();
        match load(&path).map(|source| (source.clone(), check(source))) {
            Ok((_, Ok((world, program, _)))) => if export::exports(&program).next().is_some() {
                made.push("the library");
                found.extend(build(Made::Library, "library", &mut Checked { path, world, program }).into_iter().flatten());
            },
            Ok((source, Err(refused))) => found.extend(Finding::of(Fault::Program(source, refused.diags))),
            Err(fault) => found.extend(Finding::of(fault)),
        }
    }
    let nothing = || format!("there is nothing to build, since there is no `{}` and no `pub extern fn`", file_of(package::MAIN));
    (if made.is_empty() { nothing() } else { made.join(" and ") }, found)
}

fn promised(work: &mut Work) -> (String, Vec<Finding>) {
    let project = work.project.as_ref().expect("the step needs it");
    let changes = match publish::against(project) {
        Ok(Some(changes)) => changes,
        Ok(None) => return (format!("there is no `{PROMISES}`, so nothing is promised"), vec![]),
        Err(why) => return (String::new(), Finding::of(Fault::Said(why, 1))),
    };
    let path = work.folder.join(PROMISES);
    let text = std::fs::read_to_string(&path).unwrap_or_default();
    // A new one has no line there.
    let line = |def: &str| text.lines().position(|l| l == def).map_or(1, |i| i as u32 + 1);
    let found: Vec<Finding> = changes.iter().map(|c| Finding::new(&path, line(&c.def), format!("{} {} {}", c.class.word(), c.def, c.what)).told()).collect();
    if !found.is_empty() {
        println!("    fix: if that is meant so, `wave accept` writes it down, and the change shows it");
    }
    (format!("the package promises what `{PROMISES}` says"), found)
}

// ---- what GitHub reads

/// Switches the commands on again with the same word, and says each finding once. GitHub shows only the first few of a step,
/// so what refuses comes first.
fn annotate(word: &str, found: Vec<Finding>) {
    // Whoever printed last may not have ended the line.
    println!("\n::{word}::");
    let mut told: Vec<&Finding> = Vec::new();
    for f in found.iter().filter(|f| f.refuses).chain(found.iter().filter(|f| !f.refuses)) {
        if !told.contains(&f) {
            println!("{}", command(f, &placed));
            told.push(f);
        }
    }
}

/// The command for one finding, with what its characters would mean there written as GitHub's own toolkit does it: `escapeData`
/// (a `\r` is gone by then) and `escapeProperty` in `packages/core/src/command.ts` of https://github.com/actions/toolkit.
fn command(f: &Finding, place: &dyn Fn(&str) -> String) -> String {
    let data = |text: &str| harmless(text).replace('%', "%25").replace('\n', "%0A");
    let property = |text: &str| data(text).replace(':', "%3A").replace(',', "%2C");
    let at = f.at.as_ref().map_or(String::new(), |(file, line, col)| format!(" file={},line={line},col={col}", property(&place(file))));
    format!("::{}{at}::{}", if f.refuses { "error" } else { "warning" }, data(&f.what))
}

/// A file as GitHub knows it: from the root of the repository, and whole where it lies outside.
fn placed(file: &str) -> String {
    let path = Path::new(file);
    let Some(folder) = path.parent().and_then(project::real) else { return file.into() };
    let whole = folder.join(path.file_name().unwrap_or_default());
    let root = std::env::var_os("GITHUB_WORKSPACE").and_then(|w| Path::new(&w).canonicalize().ok());
    root.and_then(|root| whole.strip_prefix(root).ok()).unwrap_or(&whole).display().to_string()
}

#[cfg(test)]
mod tests {
    use super::{Finding, command};

    #[test]
    fn nothing_in_a_finding_is_a_command() {
        let same = |file: &str| file.to_string();
        let f = |file: &str, what: &str| Finding { at: Some((file.into(), 2, 3)), what: what.into(), refuses: true };
        for (finding, want) in [
            (f("a,b:c%2C.wave", "fine"), "::error file=a%2Cb%3Ac%252C.wave,line=2,col=3::fine"),
            (f("a\n::set-env::b", "x"), "::error file=a%0A%3A%3Aset-env%3A%3Ab,line=2,col=3::x"),
            (f("a", "100%\n::error::no\r::warning::%0A"), "::error file=a,line=2,col=3::100%25%0A::error::no\\u{D}::warning::%250A"),
            (Finding { at: None, ..f("", "::stop-commands::x") }, "::error::::stop-commands::x"),
        ] {
            assert_eq!(command(&finding, &same), want);
        }
    }
}
