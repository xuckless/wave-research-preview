//! Writes a checked program as C11.
//!
//! There is no IR in between. The typed tree already has every name, copy, move and check written out, and flow.rs has
//! shown that moves agree on all paths, so drops and defers are placed while walking it once, exit by exit.

use crate::ast::{BinOp, FnKind, Mode, Span, Wait};
use crate::check::{impl_types, peel};
use crate::embed::Embedded;
use crate::hir::*;
use crate::interp::{Files, Interp, Value};
use crate::package::CALLS;
use crate::size::Sizes;
use crate::source::apart;
use crate::types::{Class, DOWN, FLOAT, FnTy, INTS, ShapeTy, Sig, Ty, WAITS, World, impl_module, int_range, is_float, passed, pauses, unit, varies, width};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;
pub use library::traps as library_traps;
pub use types::{named, quoted};
use frames::*;
use pieces::{Item, Made, Part};
use quick::{Numbers, Turn};
use types::*;

mod callback;
mod export;
mod expr;
mod frames;
mod library;
mod par;
mod pieces;
mod quick;
mod room;
mod text;
mod types;

const RUNTIME: &str = include_str!("runtime.h");
const ALLOC: &str = include_str!("alloc.h");
const MUTEX: &str = include_str!("mutex.h");
/// What a library has where a program has a start.
const LIBRARY: &str = include_str!("library.h");
/// How deep a stack is that somebody else made.
const STACK: &str = include_str!("stack.h");
/// What C is given of a `hook`.
const HOOK: &str = include_str!("hook.h");
/// Work that ends alone when it traps.
const ISOLATE: &str = include_str!("isolate.h");
/// The same for work that waits.
const STAY: &str = include_str!("stay.h");
/// What stands around each call of C.
const MARKS: &str = include_str!("marks.h");
/// What a program says when it crashes.
const CRASH: &str = include_str!("crash.h");
/// Gives it what it knows of the calls of C.
const TELL: &str = "wave_known = known;";
/// Only a program with a `par for` has this.
const PAR: &str = include_str!("par.h");
/// Only a program with tasks has this, and passes the task that runs from function to function.
const TASKS: &str = include_str!("tasks.h");
/// Only one whose tasks wait for what is outside of it has these. A `test` never does, so it has the first alone, and no
/// driver to be linked with.
const NET: &str = include_str!("net.h");
const IO: &str = include_str!("io.h");
/// Only one whose tasks await work in isolates.
const AWAY: &str = include_str!("away.h");
/// The threads of an `await par for`.
const ACROSS: &str = include_str!("across.h");
const PROC: &str = include_str!("proc.h");
/// How an expression is wanted.
#[derive(Clone, Copy, PartialEq, Debug)]
enum How {
    /// A value to keep: the receiver frees it.
    Own,
    /// Something to look at, or to change when set.
    Lend(bool),
}

/// What an expression turned out to be, in C.
enum Form {
    Owned,
    /// Lent, but small enough to have been copied, or a view.
    Value,
    /// Lent through a pointer.
    Pointer,
}

struct Got {
    c: String,
    ty: Ty,
    form: Form,
}

/// Something to free at the end of its scope.
struct Slot {
    c: String,
    ty: Ty,
    /// Its place in `State::live`. A temporary that is lent has none: it starts as zeros, which own nothing, because it
    /// may be made on one path only and yet has to last until its statement ends.
    live: Option<usize>,
}

/// What a scope belongs to.
enum Kind {
    Block,
    /// Where temporaries live.
    Statement,
    /// A deferred statement. Nothing outside of it cuts it off.
    Deferred,
    Nursery(Gate),
}

struct Scope<'a> {
    kind: Kind,
    slots: Vec<Slot>,
    /// Each with what it takes, for an `errdefer`.
    defers: Vec<(Option<Vec<usize>>, &'a St)>,
    /// Gives back what a `lock` holds, after all else that ends with this scope.
    held: Option<String>,
    /// Declarations that go in front of the statement.
    ahead: String,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Normal,
    Error,
    /// The task was cancelled while it paused.
    Gone,
}

/// What is known where the walk stands: whether anything gets here, and which locals and temporaries hold a value.
/// Locals come first, by number.
#[derive(Clone, Default)]
struct State {
    dead: bool,
    live: Vec<bool>,
}

/// What a C function takes and gives.
#[derive(Clone)]
struct Signature {
    params: Vec<(Mode, Ty)>,
    ret: Ty,
    how: How,
    err: Ty,
    /// What an `access fn` or `iter fn` yields.
    yields: Option<Lent>,
    /// Whether it is a state machine.
    waits: bool,
}

impl Signature {
    fn of_type(f: &FnTy) -> Signature {
        Signature { params: f.params.clone(), err: union(f.fails.clone()), waits: f.needs.is_some(), ..Signature::plain(f.ret.clone()) }
    }

    fn plain(ret: Ty) -> Signature {
        Signature { params: vec![], ret, how: How::Own, err: Ty::Never, yields: None, waits: false }
    }
}

/// What the block of a `with` or `for` is lent.
#[derive(Clone)]
struct Lent {
    kind: FnKind,
    ty: Ty,
    mutable: bool,
}

/// How to leave a loop, and how to start its next round.
type Jumps = [&'static str; 2];
const LOOP: Jumps = ["break;", "continue;"];
/// The same for a loop whose body is a function that an `iter fn` calls. It answers whether to stop.
const CALLED: Jumps = ["stop = true; goto leave;", "goto leave;"];

/// A block that runs as a function of its own, called by the `access fn` or `iter fn` that lends to it. That function is
/// always inlined unless it calls itself, and then so is the block: what is left is the body around the block.
type Around = Ways;

/// The ways out of a block that has to be followed by something else before they go on.
struct Ways {
    /// The variable that says how the block was left. For one that is called: 0 when it never ran, 1 at its end. For that
    /// of a nursery: 0 at its end, `FAILED` when it failed itself. After that comes one number for each of `exits`.
    left: String,
    exits: Vec<Way>,
}

struct Way {
    how: Exit,
    /// The outermost scope that is left.
    depth: usize,
    jump: String,
    state: State,
}

/// How `left` says that the block of a nursery failed itself.
const FAILED: usize = 1;

impl Ways {
    /// Notes one more way out, and returns its number.
    fn add(&mut self, way: Way) -> usize {
        self.exits.push(way);
        self.exits.len() + 1
    }
}

/// The end of a nursery's block, where every way out of it waits for the tasks. Its variables in C all end in `id`:
/// `nursery$`, `left$`, the first `error$` and the one that is the block's own, `mine$`, and the label `joined$`.
struct Gate {
    /// The local that `spawn` names.
    name: usize,
    id: usize,
    /// The body that these variables are in.
    owner: usize,
    err: Ty,
    /// Whether it has so many places, and `spawn` waits for one.
    fixed: bool,
    /// What each kind of task takes along.
    rooms: Vec<String>,
    ways: Ways,
    /// How things stand outside when it fails. The checker made sure that this is the same wherever it does.
    failed: Option<State>,
}

/// How a function ends whose task was cancelled. Whoever called it sees `gone`, and nothing in its result.
const GONE: &str = "memset(&ret, 0, sizeof ret); t->gone = true; goto leave;";

/// A C function being written: a Wave function, a closure inside one, or a block that is called.
struct Body {
    sig: Signature,
    /// How many calls deep a function called from here is.
    depth: &'static str,
    /// Scopes outside it.
    base: usize,
    loops: Vec<(usize, Jumps)>,
    /// The C variable of each local. One that belongs to the function around this is reached through `env`.
    vars: HashMap<usize, String>,
    /// The fields of its `env`, as declaration and value.
    captures: Vec<(String, String)>,
    /// Declarations that last as long as the call.
    ahead: String,
    /// Set for a block, which can leave the function around it.
    around: Option<Around>,
    /// Set for a function that waits.
    frame: Option<Frame>,
    /// Set for the items of a `par for`, which begin with their own copy of what numbers, text and lists they read.
    /// Nobody changes those meanwhile, but C could not tell.
    copies: bool,
}

impl Body {
    fn new(sig: Signature, depth: &'static str, base: usize) -> Body {
        let frame = sig.waits.then(Frame::default);
        Body { sig, depth, base, loops: vec![], vars: HashMap::new(), captures: vec![], ahead: String::new(), around: None, frame, copies: false }
    }
}

/// Whose code is being written. All names in it are made from its own, so that no change elsewhere changes them.
#[derive(Default)]
struct Writer {
    /// The end of its name, by which it is known.
    tag: String,
    at: Option<Span>,
    /// How many names it has made.
    count: usize,
    /// Whether it may run in an isolate, and so looks whether that is late.
    looks: bool,
    /// Each place that it asked for, and its number.
    places: RefCell<HashMap<Span, usize>>,
}

impl Writer {
    fn of(name: &str, at: Option<Span>) -> Writer {
        Writer { tag: pieces::tag(name).into(), at, ..Writer::default() }
    }
}

/// A C function still to be written.
enum Job<'a> {
    /// `bare` leaves the contracts out, for a call from inside one.
    Function { name: String, f: &'a Func, map: HashMap<String, Ty>, sig: Signature, bare: bool },
    /// Whether a value keeps the invariant with this number.
    Invariant { name: String, which: usize, ty: Ty },
}

pub struct Emit<'a> {
    w: &'a World,
    p: &'a Program,
    root: Root<'a>,
    /// Whether the `audit` clauses run in what is built.
    audit: bool,
    /// Whether tasks wait for what is outside of the program. In tests files are in memory, and there is no network.
    io: bool,
    /// Whether it calls C, which may ask for the limits of its stack.
    calls_c: bool,
    /// Whether the functions that wait are state machines.
    machine: bool,
    /// Whether several threads have tasks.
    across: bool,
    /// Whether some export of the library gives C a number for a trap.
    survives: bool,
    /// What C keeps that a trap may leave half changed.
    lost: Vec<Ty>,
    /// The `await par for` that is being written.
    shared: Option<par::Shared>,
    copies: Vec<String>,
    /// The types behind the numbers that C is given.
    kinds: Vec<String>,
    /// What a crash says of a call of C, by the C name of the function that makes it.
    sites: HashMap<String, String>,
    /// Those of `KNOWN` that it gives a pointer.
    known: BTreeSet<String>,
    /// The call that is being written. Each call of C has a copy of its own of what goes around it.
    calling: Span,
    fns: HashMap<(&'a str, &'a str), &'a Func>,
    // Names given out so far, by what they stand for.
    types: HashMap<String, String>,
    defined: HashSet<String>,
    undefined: Vec<Ty>,
    /// What was written once and is not written again.
    glued: HashSet<String>,
    instances: HashMap<String, String>,
    consts: HashMap<String, Result<(String, Ty), String>>,
    jobs: VecDeque<Job<'a>>,
    /// Every declaration, and every function, in the order they were asked for.
    items: Vec<Item>,
    made: Vec<Made>,
    /// The work of each `isolate.run`, and each function whose address is taken, behind the C type of the pointer.
    works: Vec<String>,
    pointed: Vec<(String, String)>,
    /// The tags of the functions that run in isolates, or nothing while nobody knows.
    isolated: Option<HashSet<String>>,
    /// The types whose definitions came first for the one being written.
    whole: Vec<String>,
    writer: Writer,
    /// For each function the places that its traps name.
    places: Vec<(String, Vec<Span>)>,
    /// The files that constants hold, each once. Like the places they stand in one piece for all.
    files: Vec<(String, Embedded)>,
    /// Which function has which C name, for a fault to find.
    names: String,
    // The function being written.
    within: &'a str,
    map: HashMap<String, Ty>,
    locals: &'a [Local],
    /// Those that are never below zero.
    naturals: HashSet<usize>,
    /// How long a part of a list is that a `let` names as `v[at..at + 8]`.
    lengths: HashMap<usize, i128>,
    /// By the number of a loop, those that stay behind it, and what each starts from.
    behind: HashMap<usize, Vec<(usize, i128)>>,
    /// By where a `push` stands, the flag that says that its list has the room.
    sure: HashMap<usize, String>,
    /// The parameters' types, where a function type knows what it can really fail with.
    param_types: Vec<Ty>,
    /// The copy that each `old` of a clause names, its type and its C type.
    olds: HashMap<*const Ex, (String, Ty, String)>,
    /// The C type of every variable that may be needed after a pause.
    declared: HashMap<String, String>,
    bodies: Vec<Body>,
    scopes: Vec<Scope<'a>>,
    state: State,
    out: String,
    /// Inside a contract clause, where sums have 128 bits.
    clause: bool,
    /// Whether the function whose name comes next as a value may have the room for its frame here.
    lends: bool,
    /// Whether the function being written is called from a clause, however far up. Contracts rest in all it calls.
    bare: bool,
    /// Whether the function being written can be cut off.
    cuts: bool,
    refused: Vec<(Span, String)>,
}

/// Errors as one type: none, the only one, or any of several.
fn union(tys: Vec<Ty>) -> Ty {
    let mut all: Vec<Ty> = Vec::new();
    for ty in tys {
        let parts = match ty {
            Ty::Never => vec![],
            Ty::Named(n, parts) if n == "one_of" => parts,
            ty => vec![ty],
        };
        for p in parts {
            if !all.contains(&p) {
                all.push(p);
            }
        }
    }
    match all.len() {
        0 => Ty::Never,
        1 => all.remove(0),
        _ => Ty::Named("one_of".into(), all),
    }
}

/// How tasks are compiled. Both do the same, and differ only in how a pause is written.
#[derive(Clone, Copy, PartialEq)]
pub enum Lowering {
    /// A function that waits is a state machine, and one thread runs them all.
    Machines,
    /// Every task has a thread, and one of them runs at a time. This one is simpler, so the other is compared with it.
    Threads,
}

/// Into how much C at a time a program is cut.
#[derive(Clone, Copy, PartialEq)]
pub enum Cut {
    /// Pieces that Clang compiles in the least time.
    Usual,
    /// Each function by itself, which only shows that it makes no difference where the cuts are.
    Each,
}

/// What a build is made for, and so where it starts.
#[derive(Clone, Copy)]
pub enum Root<'a> {
    Main,
    /// The exports, under the name of the library.
    Library(&'a str),
    /// The examples and tests.
    Tests,
    /// One function, in every copy that the program uses, to measure what Clang makes of it. It never runs.
    Measured(&'a Func),
}

pub struct Emitted {
    pub c: String,
    /// The same program as several files that are compiled apart, or none where that has no use.
    pub pieces: Vec<String>,
    /// The C names of the function that is measured.
    pub copies: Vec<String>,
    /// Whether it is to be linked with the driver.
    pub driver: bool,
    /// Whether C calls it back, for which macOS has `main` on the first thread.
    pub called_back: bool,
}

/// A place of its own for each part of the source, also where two of them start together. Only `Root::Measured` uses it,
/// since a trap shows its place as line and column.
pub fn place(s: Span) -> u64 {
    (s.start as u64 + 1) << 32 | s.end as u64
}

/// How the first and the last line of a loop in the C say which one it is.
pub const MARK: &str = "/* loop ";
pub fn mark(over: Span) -> String {
    format!("{MARK}{}:{} at {} */", over.line, over.col, over.start)
}

/// Of a loop that `quick` tries first: what does the rest of it, with every check.
fn rest(over: Span) -> String {
    format!("{MARK}rest {}:{} at {} */", over.line, over.col, over.start)
}

/// How the name of what is measured of a frame ends.
pub const MEASURE: &str = "$frame";

/// A name for what `key` says, which is the same in every program.
fn known(hint: &str, key: &str) -> String {
    format!("{hint}${}", pieces::short(key))
}

/// The program as one C file, and in pieces, or what cannot be compiled yet.
pub fn emit<'a>(w: &'a World, p: &'a Program, root: Root<'a>, lowering: Lowering, cut: Cut, audit: bool) -> Result<Emitted, Vec<(Span, String)>> {
    // Tests always check the `audit` clauses, and what is built with `--audit`.
    let audit = audit || matches!(root, Root::Tests);
    // Where work of isolates can run is known once all is written, so then it is written again.
    let mut done = written(w, p, root, lowering, audit, if p.isolates { None } else { Some(HashSet::new()) })?;
    if p.isolates {
        let cx = &done.0;
        let within = pieces::Parts::new(&cx.items, &cx.made, &cx.places, &cx.files).reached(&cx.works, &cx.pointed);
        done = written(w, p, root, lowering, audit, Some(within))?;
    }
    let (cx, start) = done;
    let defines = match root {
        Root::Main => String::new(),
        // The names of sections have room for no more.
        Root::Library(name) => format!("#define WAVE_WHOSE \"_{}\"\n", &crate::sha256::sha256(name.as_bytes())[..8]),
        Root::Tests => "#define WAVE_TESTS\n#define WAVE_CHECKED\n".into(),
        Root::Measured(_) => "#define WAVE_MEASURED\n".into(),
    };
    // The one setting of the program that the C has to know. Without it, the runtime has its own.
    let calls = w.source.project.calls;
    let defines = if calls == CALLS { defines } else { format!("#define MAX_CALLS {calls}\n{defines}") };
    let library = matches!(root, Root::Library(_));
    let paths: Vec<String> = w.source.parts.iter().map(|p| quoted(&p.path)).collect();
    let paths = format!("static const char *const paths[] = {{{}}};\n", paths.join(", "));
    // Where nothing calls C, a program knows whose mistake a crash is. A library is called by others all the same.
    let walks = cx.calls_c || library;
    let (mut table, mut tell) = (String::new(), "");
    if walks {
        let known: Vec<String> = cx.known.iter().map(|f| format!("`{f}`")).collect();
        table = format!("static const char *const known = {};\n", quoted(&known.join(", ")));
        tell = TELL;
    }
    let main = if library { format!("{table}{paths}static const char *const *wave_paths = paths;\n{start}") } else {
        let names = format!("static const wave_function functions[] = {{\n{}  {{0}}\n}};\n", cx.names);
        format!("{names}{table}{paths}{start}int main(int count, char **args) {{ wave_functions = functions; {tell} return wave_main(paths, count, args, start); }}\n")
    };
    let base = [RUNTIME.replacen("#include \"alloc.h\"\n", ALLOC, 1).replacen("#include \"library.h\"\n", LIBRARY, 1).replacen("#include \"stack.h\"\n", STACK, 1).replacen("#include \"mutex.h\"\n", MUTEX, 1).as_str(), if p.par { PAR } else { "" }].concat();
    let (proc, with_proc) = if p.proc { (PROC, "WAVE_PROC") } else { ("", "") };
    let away = p.away && cx.io;
    let parts = |more: &[&'static str]| [if p.par || away { &["WAVE_PAR"][..] } else { &[] }, if away { &["WAVE_AWAY"] } else { &[] }, if p.par || away || library || p.called_back { &["WAVE_THREADS"] } else { &[] }, if library || p.called_back { &["WAVE_BY_PLACE"] } else { &[] }, if library { &["WAVE_LIBRARY"] } else { &[] }, if p.called_back { &["WAVE_HOOKS"] } else { &[] }, if cx.across { &["WAVE_ACROSS"] } else { &[] }, if p.isolates { &["WAVE_ISOLATES"] } else { &[] }, if p.stays { &["WAVE_STAYS"] } else { &[] }, if cx.survives { &["WAVE_SURVIVES"] } else { &[] }, if p.reads_at { &["WAVE_READS_AT"] } else { &[] }, more].concat();
    // What the tasks of the program do besides taking turns.
    let outside: &[&str] = match (p.tasks, cx.io) {
        (true, true) => &["WAVE_NET", "WAVE_IO", with_proc],
        (true, false) if p.io => &["WAVE_NET", with_proc],
        _ => &[],
    };
    let parts = parts(outside);
    let runtime = match (p.tasks, cx.io) {
        (false, _) => fitted(&base, &parts),
        (true, false) if p.io => fitted(&[&base, TASKS, NET, proc].concat(), &parts),
        (true, false) => fitted(&[&base, TASKS].concat(), &parts),
        (true, true) => [crate::driver::HEADER, &fitted(&[&base, TASKS, NET, IO, proc].concat(), &parts), if cx.across { ACROSS } else { "" }].concat(),
    };
    let hooks = if p.called_back { fitted(HOOK, &parts) } else { String::new() };
    let isolates = if p.isolates { fitted(&[ISOLATE, if p.stays { STAY } else { "" }, if away { AWAY } else { "" }].concat(), &parts) } else { String::new() };
    let calls_c = [(cx.calls_c, "#define WAVE_CALLS_C\n"), (walks, "#define WAVE_WALKS\n")].iter().filter(|d| d.0).map(|d| d.1).collect::<String>();
    let runtime = [defines.as_str(), &calls_c, &runtime, &isolates, &hooks, if walks { MARKS } else { "" }, &sizes()].join("\n");
    // Only the first piece tells of a crash. All of them have marks.
    let main = fitted(CRASH, &parts) + "\n" + &main;
    let all = pieces::Parts::new(&cx.items, &cx.made, &cx.places, &cx.files);
    let pieces = if matches!(root, Root::Main | Root::Tests) { all.pieces(w, cut, &runtime, &start, &main) } else { vec![] };
    Ok(Emitted { c: all.whole(w, &runtime, &main), pieces, copies: cx.copies, driver: cx.io, called_back: p.called_back })
}

/// The functions and what they need, with what the program starts with. Loops look at the deadlines in the functions whose
/// tags are `isolated`, or in all.
fn written<'a>(w: &'a World, p: &'a Program, root: Root<'a>, lowering: Lowering, audit: bool, isolated: Option<HashSet<String>>) -> Result<(Emit<'a>, String), Vec<(Span, String)>> {
    let writer = Writer { looks: isolated.is_none(), ..Writer::of("main", None) };
    let mut cx = Emit {
        w,
        p,
        root,
        audit,
        io: p.io && !matches!(root, Root::Tests),
        calls_c: false,
        machine: p.tasks && lowering == Lowering::Machines,
        // A test is on simulated time, where one thread does all items. So do tasks that are threads. No export reaches one.
        across: p.across && !matches!(root, Root::Tests | Root::Library(_)) && lowering == Lowering::Machines,
        survives: false,
        lost: vec![],
        shared: None,
        copies: vec![],
        kinds: vec![],
        sites: HashMap::new(),
        known: BTreeSet::new(),
        calling: Span::default(),
        fns: p.fns.iter().map(|f| ((f.module.as_str(), f.name.as_str()), f)).collect(),
        types: HashMap::new(),
        defined: HashSet::new(),
        undefined: vec![],
        glued: HashSet::new(),
        instances: HashMap::new(),
        consts: HashMap::new(),
        jobs: VecDeque::new(),
        items: vec![],
        made: vec![],
        works: vec![],
        pointed: vec![],
        isolated,
        whole: vec![],
        writer,
        places: vec![],
        files: vec![],
        names: String::new(),
        within: "",
        map: HashMap::new(),
        locals: &[],
        naturals: HashSet::new(),
        lengths: HashMap::new(),
        behind: HashMap::new(),
        sure: HashMap::new(),
        param_types: vec![],
        olds: HashMap::new(),
        declared: HashMap::new(),
        bodies: vec![],
        scopes: vec![],
        state: State::default(),
        out: String::new(),
        clause: false,
        lends: false,
        bare: false,
        cuts: false,
        refused: vec![],
    };
    let start = match root {
        Root::Main => cx.start(),
        Root::Library(name) => cx.exports(name),
        Root::Tests => cx.cases(),
        Root::Measured(f) => cx.measured(f),
    };
    while let Some(job) = cx.jobs.pop_front() {
        cx.job(job);
        if !cx.refused.is_empty() {
            return Err(cx.refused);
        }
    }
    cx.define_all();
    let last = std::mem::take(&mut cx.writer);
    cx.close(last);
    if !cx.refused.is_empty() {
        return Err(cx.refused);
    }
    Ok((cx, start))
}

/// The functions of C that Clang turns into instructions, or moves and drops because they do nothing but compute, copy or
/// compare. Those for an `f32` have an `f` behind them.
pub const KNOWN: &[&str] = &[
    "abs", "labs", "llabs", "fabs", "sqrt", "cbrt", "floor", "ceil", "trunc", "round", "roundeven", "rint", "nearbyint", "lrint", "llrint", "lround", "llround",
    "fmin", "fmax", "fdim", "fma", "fmod", "copysign", "ldexp", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
    "exp", "exp2", "exp10", "expm1", "log", "log2", "log10", "log1p", "logb", "pow", "hypot",
    "memcpy", "memmove", "memset", "memcmp", "memchr", "bcmp", "mempcpy", "memccpy", "strlen", "strnlen", "strcmp", "strncmp", "strchr", "strrchr", "strstr",
    "strcpy", "strncpy", "stpcpy", "stpncpy", "strcat", "strncat", "strspn", "strcspn", "strpbrk",
];

/// The parts of the runtime that `#ifdef` or `#ifndef` surrounds with these names. WAVE_IO: tasks wait for what is outside of the
/// program. WAVE_NET: they do, or are tested as if they did. WAVE_PROC: it calls `proc`. WAVE_PAR: items of a `par for` run
/// on several threads. WAVE_ACROSS: so do those of an `await par for`, and there several threads have tasks. WAVE_LIBRARY:
/// C calls it, on threads of its own. WAVE_HOOKS: it has functions that C calls back. WAVE_BY_PLACE: so C chooses the stack,
/// in both cases. WAVE_ISOLATES: work in it may end alone when it traps. WAVE_STAYS: and may wait. WAVE_AWAY: and
/// may go on on another thread, while a task awaits it. WAVE_SURVIVES: so may a call of an export. WAVE_THREADS: several threads run the program, for whichever reason.
/// WAVE_READS_AT: it calls `fs.read_at`.
const PARTS: &[&str] = &["WAVE_IO", "WAVE_NET", "WAVE_PROC", "WAVE_PAR", "WAVE_AWAY", "WAVE_ACROSS", "WAVE_LIBRARY", "WAVE_HOOKS", "WAVE_BY_PLACE", "WAVE_THREADS", "WAVE_ISOLATES", "WAVE_STAYS", "WAVE_SURVIVES", "WAVE_READS_AT"];

/// The runtime with those `parts` alone, so that a program that has no use for one does not show it.
fn fitted(text: &str, parts: &[&str]) -> String {
    let mut out = String::with_capacity(text.len());
    // The conditions around a line: whether it is kept, or nothing where C decides that itself.
    let mut around: Vec<Option<bool>> = vec![];
    for l in text.split_inclusive('\n') {
        let line = l.trim_end();
        let part = [("#ifdef ", true), ("#ifndef ", false)].into_iter().find_map(|(word, with)| {
            let name = line.strip_prefix(word)?;
            PARTS.contains(&name).then(|| parts.contains(&name) == with)
        });
        match (line, around.last_mut()) {
            _ if part.is_some() => around.push(part),
            ("#else", Some(Some(kept))) => *kept = !*kept,
            ("#endif", Some(Some(_))) => _ = around.pop(),
            _ => {
                let missed = (line.starts_with("#if ") || line.starts_with("#elif")) && PARTS.iter().any(|p| line.contains(p));
                assert!(!missed, "only `#ifdef` and `#ifndef` choose a part: {line}");
                if line.starts_with("#if") {
                    around.push(None);
                }
                if around.iter().flatten().all(|kept| *kept) {
                    out.push_str(l);
                }
                if line == "#endif" {
                    around.pop();
                }
            }
        }
    }
    out
}

/// The ranges of C's numbers were taken from this machine, and checks were left out by them.
fn sizes() -> String {
    let rows = INTS.iter().filter(|i| varies(&Ty::named(i.0)));
    // Where it lies, nothing else than numbers of 8 bytes is counted on.
    let lanes = "typedef uint8_t wave_u8x16 __attribute__((vector_size(16), aligned(8)));\n";
    lanes.to_string() + &rows.map(|(name, lo, hi)| {
        let (c, sign) = (named(name).unwrap(), if *lo < 0 { "<" } else { ">" });
        format!("_Static_assert(sizeof({c}) * 8 == {} && ({c})-1 {sign} 0, \"this C is for another target\");\n", width((*lo, *hi)))
    }).collect::<String>()
}

impl<'a> Emit<'a> {
    // ---- the whole program

    /// Calls `main`.
    fn start(&mut self) -> String {
        let f = self.fns[&("", "main")];
        let (name, sig) = self.instance(f, &[], &[], false, false);
        let (mut before, mut args, mut after) = (String::new(), vec![], "");
        let (open, close) = self.playing();
        if let Some((_, ty)) = sig.params.first() {
            let c = self.c(ty);
            after = "if (all.cap) wave_free(ROOM(all)); ";
            before = format!(
                "{c} all = {{(void *)wave_nowhere, 0, 0}}; for (int i = 0; i < count; i++) {{ int64_t n = (int64_t)strlen(args[i]); \
                 if (!wave_is_utf8((uint8_t *)args[i], n)) {{ {after}{close}return fprintf(stderr, \"argument %d is not text\\n\", i), 2; }} \
                 {c}_push(&all, (string){{(uint8_t *)args[i], n, 0}}); }} "
            );
            args.push("&all".into());
        }
        let code = if sig.ret.is("unit") { "0" } else { "(uint8_t)code" };
        let ret = self.c(&sig.ret);
        // Other threads may look at it until the program is gone.
        let open = open.replacen("wave_tasks tasks", "static wave_tasks tasks", 1);
        let run = if sig.waits { Self::driven(&name, "WAVE_ON_THIS(0)", &args) } else { format!("{ret} code = {name}({}); ", [vec![self.passed("WAVE_ON_THIS(0)")], args].concat().join(", ")) };
        let result = if sig.waits { format!("{ret} code = frame.ret; ") } else { String::new() };
        format!("static int start(int count, char **args) {{ (void)count, (void)args; {open}{before}{run}{result}(void)code; {after}{close}return {code}; }}\n")
    }

    /// Runs `name` as the main task, and all others, until it has ended.
    fn driven(name: &str, depth: &str, args: &[String]) -> String {
        let args: String = args.iter().enumerate().map(|(i, a)| format!("frame.p{i} = {a}; ")).collect();
        format!("{name}_frame frame; frame.at = 0; frame.depth = {depth}; {args}t->run = {name}; t->frame = &frame; wave_drive(t); ")
    }

    /// What begins and ends the thread on which all tasks take turns. Its first task is the one that runs.
    fn playing(&self) -> (&'static str, &'static str) {
        if self.p.tasks { ("wave_tasks tasks; task *t = wave_tasks_begin(&tasks); ", "wave_tasks_close(&tasks); ") } else { ("", "") }
    }

    /// The first parameters of every function: which task runs, where there are any, and how many calls deep.
    fn context(&self) -> &'static str {
        if self.p.tasks { "task *t, int64_t depth" } else { "int64_t depth" }
    }

    /// What is passed on for them.
    fn passed(&self, depth: &str) -> String {
        if self.p.tasks { format!("t, {depth}") } else { depth.into() }
    }

    /// The same from where the walk stands.
    fn deeper(&self) -> String {
        self.passed(self.bodies.last().unwrap().depth)
    }

    /// Asks for `f`, or for all that may use it when it is a copy for each set of types.
    fn measured(&mut self, f: &'a Func) -> String {
        let p = self.p;
        let whole = |f: &&Func| f.sig.generics.is_empty() && !f.sig.kind.opens();
        for f in if whole(&f) { vec![f] } else { p.fns.iter().filter(whole).collect() } {
            self.instance(f, &[], &[], false, false);
        }
        "static int start(int count, char **args) { (void)count, (void)args; return 0; }\n".into()
    }

    /// Runs every example and test.
    fn cases(&mut self) -> String {
        let mut rows = String::new();
        let p = self.p;
        for f in &p.fns {
            for (i, e) in f.examples.iter().enumerate() {
                if !self.has_c([&e.value]) {
                    continue;
                }
                let name = self.case(&format!("{}.{} {i}", f.module, f.name), e.at, &f.locals, false, |cx| {
                    let want = if e.traps { cx.real(&e.value.ty) } else { Ty::named("bool") };
                    let v = cx.value(&e.value, &want, How::Lend(false));
                    if !e.traps {
                        cx.line(format!("held = {v};"));
                    }
                });
                rows.push_str(&format!("  {{{}, {}, {}, {name}}},\n", self.at(e.at), quoted(&format!("example of {}", f.name)), e.traps));
            }
        }
        for (test, span, locals, body) in &p.tests {
            let mut parts = Vec::new();
            body.parts(&mut parts);
            if !self.has_c(parts) {
                continue;
            }
            let name = self.case(&format!("{} {test}", self.w.source.path(*span)), *span, locals, body.waits(), |cx| {
                cx.block(body, &unit(), How::Own);
                // Leaving early is not passing.
                cx.line("held = true;".into());
            });
            rows.push_str(&format!("  {{{}, {}, false, {name}}},\n", self.at(*span), quoted(&format!("test {test}"))));
        }
        let count = rows.lines().count();
        format!("static const wave_case cases[] = {{\n{rows}  {{0}}\n}};\nstatic int start(int count, char **args) {{ (void)count, (void)args; return wave_try(cases, {count}) ? 1 : 0; }}\n")
    }

    fn case(&mut self, key: &str, at: Span, locals: &'a [Local], waits: bool, run: impl FnOnce(&mut Self)) -> String {
        let mut name = known("case", key);
        // Two tests may be called the same.
        while !self.glued.insert(name.clone()) {
            name = known("case", &name);
        }
        self.writing(&name.clone(), Some(at), |cx| cx.write_case(name, locals, waits, run))
    }

    fn write_case(&mut self, name: String, locals: &'a [Local], waits: bool, run: impl FnOnce(&mut Self)) -> String {
        self.within = "";
        self.enter(HashMap::new(), locals, vec![]);
        let waits = self.machine && waits;
        let mut code = self.body(Signature { waits, ..Signature::plain(unit()) }, "depth", |cx| run(cx));
        let frame = self.bodies.pop().unwrap().frame;
        let (open, close) = self.playing();
        if let Some(frame) = frame {
            let step = format!("{name}_test");
            code.insert_str(0, &format!("{};\n", self.declare("unit", "ret")));
            let head = "int at; wave_deep depth; bool held;".into();
            self.step(Step { name: &step, inline: "", before: String::new(), head, fixed: &["held"], top: "int64_t depth = frame->depth;\n".into(), code, ends: ENDS }, frame);
            code = format!("{}held = frame.held;\n", Self::driven(&step, "depth", &[]).replacen("frame.at = 0;", "frame.at = 0; frame.held = false;", 1));
        }
        self.function(&name, &format!("static bool {name}(int64_t depth)"), &format!("bool held = false; unit ret; (void)ret, (void)depth;\n{open}{code}{close}return held;\n"));
        name
    }

    fn function(&mut self, name: &str, head: &str, body: &str) {
        self.made.push(Made { name: name.into(), head: head.into(), body: body.into(), at: self.writer.at });
    }

    fn item(&mut self, part: Part, name: &str, text: String) {
        self.items.push(Item { part, name: name.into(), text, after: None });
    }

    /// Data that is the same wherever its name is made.
    fn data(&mut self, name: &str, text: String) {
        if self.glued.insert(name.into()) {
            self.item(Part::Data, name, text);
        }
    }

    fn job(&mut self, job: Job<'a>) {
        match job {
            Job::Function { name, f, map, sig, bare } => {
                self.bare = bare;
                self.writing(&name, Some(f.at), |cx| cx.write(&name, f, map, sig));
                self.bare = false;
            }
            Job::Invariant { name, which, ty } => self.writing(&name, Some(self.p.invariants[which].2.at), |cx| cx.invariant(&name, which, &ty)),
        }
    }

    fn invariant(&mut self, name: &str, which: usize, ty: &Ty) {
        let (_, locals, clause) = &self.p.invariants[which];
        if !self.has_c([clause]) {
            return;
        }
        let c = self.c(ty);
        let map = match (ty, self.w.types.get(number(ty))) {
            (Ty::Named(_, args), Some(info)) => crate::types::bind_args(&info.generics, args),
            _ => HashMap::new(),
        };
        self.within = "";
        self.enter(map, locals, vec![]);
        let fields = self.w.fields(ty).unwrap();
        let code = self.body(Signature::plain(unit()), "depth", |cx| {
            for (i, (field, fty)) in fields.iter().enumerate() {
                let fty = cx.real(fty);
                let place = format!("self->f_{field}");
                let var = if cx.by_pointer(&fty, false) { format!("(&{place})") } else { place };
                cx.bodies[0].vars.insert(i + 1, var);
            }
            cx.clause = true;
            let v = cx.value(clause, &Ty::named("bool"), How::Lend(false));
            cx.clause = false;
            cx.line(format!("held = {v};"));
        });
        self.bodies.pop();
        self.function(name, &format!("static bool {name}(const {c} *self, {})", self.context()), &format!("bool held = false; (void)depth;\n{code}return held;\n"));
    }

    /// A place as C is given it: where the runtime finds it. So a function whose places move, since a line above it is new,
    /// is still the same C.
    fn at(&self, s: Span) -> String {
        if matches!(self.root, Root::Measured(_)) {
            return format!("{:#x}", place(s));
        }
        let mut places = self.writer.places.borrow_mut();
        let all = places.len();
        format!("(wave_at)&at$${}[{}]", self.writer.tag, places.entry(s).or_insert(all))
    }

    /// Lets `run` write what is called `name`, and then goes on with what was being written.
    fn writing<R>(&mut self, name: &str, at: Option<Span>, run: impl FnOnce(&mut Self) -> R) -> R {
        let new = Writer { looks: self.in_isolates(name), ..Writer::of(name, at) };
        let around = std::mem::replace(&mut self.writer, new);
        let out = run(self);
        let done = std::mem::replace(&mut self.writer, around);
        self.close(done);
        out
    }

    /// Whether the function `name` may run in an isolate.
    fn in_isolates(&self, name: &str) -> bool {
        self.isolated.as_ref().is_none_or(|i| i.contains(pieces::tag(name)))
    }

    fn close(&mut self, done: Writer) {
        let mut places: Vec<_> = done.places.into_inner().into_iter().collect();
        if !places.is_empty() {
            places.sort_by_key(|p| p.1);
            let name = format!("at$${}", done.tag);
            self.item(Part::Places, &name, format!("extern const uint64_t {name}[];\n"));
            self.places.push((name, places.into_iter().map(|p| p.0).collect()));
        }
    }

    /// The mark of a loop for `wave facts`, which nobody else looks for.
    fn marked(&self, mark: String) -> String {
        if matches!(self.root, Root::Measured(_)) { mark } else { String::new() }
    }

    // ---- types where the walk stands

    /// A type with every parameter replaced by what it stands for here.
    fn real(&self, ty: &Ty) -> Ty {
        self.plain(&ty.with(&self.map))
    }

    /// One way to write each type: errors as a flat union, and function types without what C does not see.
    fn plain(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Named(n, args) => {
                let args = args.iter().map(|a| self.plain(a)).collect();
                if n == "one_of" { union(args) } else { Ty::Named(n.clone(), args) }
            }
            Ty::Fn(f) => {
                let fails = match union(f.fails.iter().map(|t| self.plain(t)).collect()) {
                    Ty::Never => vec![],
                    Ty::Named(n, all) if n == "one_of" => all,
                    one => vec![one],
                };
                let params = f.params.iter().map(|(m, t)| (*m, self.plain(t))).collect();
                // Only whether it may pause counts, and `await f` says that it does where `f` does.
                let waits = self.machine && f.needs.iter().flatten().any(|n| pauses(n) && (n == "suspend" || self.map.contains_key(n)));
                Ty::Fn(Arc::new(FnTy { pointer: f.pointer, mode: Mode::Read, params, ret: self.plain(&f.ret), fails, needs: waits.then(|| vec!["suspend".into()]) }))
            }
            Ty::Param(_) | Ty::Int(_) | Ty::Never => ty.clone(),
        }
    }

    fn local_type(&self, i: usize) -> Ty {
        self.param_types.get(i).cloned().unwrap_or_else(|| self.real(&self.locals[i].ty))
    }

    fn is_view(&self, ty: &Ty) -> bool {
        self.w.class(ty) == Class::View
    }

    /// Whether something of this type is lent as a pointer, and not as a copy of it.
    fn by_pointer(&self, ty: &Ty, mutable: bool) -> bool {
        !self.is_view(ty) && (mutable || self.w.class(ty) != Class::Copy || self.w.holds_array(ty))
    }

    /// The type of the C variable that receives a `ty`.
    fn carried(&self, ty: &Ty, how: How) -> Ty {
        let How::Lend(mutable) = how else { return ty.clone() };
        match ty {
            // Null, or an empty option, when it is absent.
            Ty::Named(n, args) if n == "maybe" => if self.by_pointer(&args[0], mutable) { reference(&args[0]) } else { Ty::of("option", args[0].clone()) },
            _ if self.by_pointer(ty, mutable) => reference(ty),
            _ => ty.clone(),
        }
    }

    fn out_type(&self, s: &Signature) -> Ty {
        let ok = self.carried(&s.ret, s.how);
        if s.err == Ty::Never { ok } else { Ty::Named("$out".into(), vec![ok, s.err.clone()]) }
    }

    /// The C parameters for one parameter. A slice that may be changed comes in two parts, so that `restrict` counts.
    fn param_types(&mut self, mode: Mode, ty: &Ty) -> Vec<String> {
        match (mode, ty) {
            (Mode::Mut, Ty::Named(n, args)) if n == "slice" => vec![format!("{} *restrict", self.c(&args[0])), "int64_t".into()],
            (Mode::Mut, _) if !self.is_view(ty) => vec![format!("{} *restrict", self.c(ty))],
            (Mode::Move, _) => vec![self.c(ty)],
            (Mode::Read | Mode::Mut, _) => {
                let carried = self.carried(ty, How::Lend(false));
                vec![self.c(&carried)]
            }
        }
    }

    // ---- functions

    /// A C name that no program can contain, for something inside the function being written.
    fn name(&mut self, hint: &str) -> String {
        self.writer.count += 1;
        format!("{hint}${}", self.writer.count)
    }

    /// The same for a function that belongs to the one being written, or a type of its own, which all of the C can see.
    fn part_name(&mut self, hint: &str) -> String {
        self.writer.count += 1;
        format!("{hint}${}{}{}", self.writer.tag, pieces::PART, self.writer.count)
    }

    fn refuse(&mut self, at: Span, what: String) -> String {
        if !self.refused.iter().any(|r| r.0 == at) {
            self.refused.push((at, what));
        }
        "0".into()
    }

    /// Whether there is C for everything in `all`. What has none is refused before any of it is written.
    fn has_c<'e>(&mut self, all: impl IntoIterator<Item = &'e Ex>) -> bool {
        let mut missing = Vec::new();
        for e in all {
            e.walk(&mut |x| missing.extend(self.no_c(x).map(|what| (x.at, what))));
        }
        let none = missing.is_empty();
        missing.into_iter().for_each(|(at, what)| drop(self.refuse(at, what)));
        none
    }

    /// What there is no C for in this expression, apart from its parts.
    fn no_c(&self, e: &Ex) -> Option<String> {
        match &e.kind {
            ExKind::Call { callee: Callee::Fn(module, name, _), types, .. } if !module.is_empty() && !self.fns.contains_key(&(module.as_str(), name.as_str())) => {
                library::row(module, name, types.first(), self.io).is_none().then(|| format!("`{module}.{name}`"))
            }
            _ => None,
        }
    }

    /// The clauses that this build checks.
    fn requires(&self, f: &'a Func) -> Vec<&'a Ex> {
        if self.audit { f.all_requires().collect() } else { f.requires.iter().collect() }
    }

    fn ensures(&self, f: &'a Func) -> Vec<&'a Ex> {
        if self.audit { f.all_ensures().collect() } else { f.ensures.iter().collect() }
    }

    /// What `sig` means for these type arguments, and for functions in `args` that fail as they do.
    fn signature(&mut self, sig: &Sig, types: &[Ty], args: &[Ty]) -> (HashMap<String, Ty>, Signature) {
        let mut map: HashMap<String, Ty> = sig.generics.iter().map(|g| g.name.text.clone()).zip(types.iter().cloned()).collect();
        for like in &sig.fails_like {
            let fails = match like.split_once('.') {
                Some((of, method)) => {
                    let found = self.w.behind(sig, &map[of], of, method);
                    found.map_or(Ty::Never, |s| union(s.own_fails().map(|f| self.real(f)).collect()))
                }
                None => {
                    let i = sig.params.iter().position(|p| p.0 == *like).unwrap();
                    if let Some(Ty::Fn(f)) = args.get(i) { union(f.fails.clone()) } else { Ty::Never }
                }
            };
            map.insert(like.clone(), fails);
        }
        for need in sig.needs.iter().filter(|n| self.machine && n.starts_with(WAITS)) {
            let waits = match passed(need).split_once('.') {
                Some((of, method)) => self.w.behind(sig, &map[of], of, method).is_some_and(|s| s.own_needs().any(|n| pauses(n))),
                None => {
                    let i = sig.params.iter().position(|p| p.0 == passed(need)).unwrap();
                    !matches!(args.get(i), Some(Ty::Fn(f)) if f.needs.is_none())
                }
            };
            if waits {
                map.insert(need.clone(), unit());
            }
        }
        let outer = std::mem::replace(&mut self.map, map);
        let params = sig.params.iter().map(|(name, mode, ty)| {
            let ty = match self.real(ty) {
                Ty::Fn(t) if sig.fails_like.contains(name) => {
                    let fails = t.fails.iter().cloned().chain([self.map[name].clone()]).collect();
                    self.plain(&Ty::Fn(Arc::new(FnTy { fails, ..(*t).clone() })))
                }
                ty => ty,
            };
            let ty = match ty {
                Ty::Fn(t) if self.map.contains_key(&format!("{WAITS}{name}")) => Ty::Fn(Arc::new(FnTy { needs: Some(vec!["suspend".into()]), ..(*t).clone() })),
                ty => ty,
            };
            (*mode, ty)
        }).collect();
        let waits = self.machine && sig.needs.iter().any(|n| n == "suspend" || self.map.contains_key(n) && n.starts_with(WAITS));
        let ret = self.real(&sig.ret);
        let how = match sig.lends {
            Some((mutable, _)) => How::Lend(mutable),
            None if self.is_view(&ret) => How::Lend(false),
            None => How::Own,
        };
        // What it yields goes to the block, so its own result says nothing.
        let yields = sig.kind.opens().then(|| Lent { kind: sig.kind, ty: ret.clone(), mutable: how == How::Lend(true) });
        let (ret, how) = if yields.is_some() { (unit(), How::Own) } else { (ret, how) };
        let ret = if yields.is_none() && matches!(sig.lends, Some((_, true))) { Ty::of("maybe", ret) } else { ret };
        let err = union(sig.fails.iter().map(|t| self.real(t)).chain(sig.fails_like.iter().map(|l| self.map[l].clone())).collect());
        let map = std::mem::replace(&mut self.map, outer);
        (map, Signature { params, ret, how, err, yields, waits })
    }

    /// The copy of `f` for these types. `block` says whether the block that it lends to waits.
    fn instance(&mut self, f: &'a Func, types: &[Ty], args: &[Ty], bare: bool, block: bool) -> (String, Signature) {
        let (map, mut sig) = self.signature(&f.sig, types, args);
        // C that waits does so on a helper thread, or blocks this one where there are none.
        sig.waits &= if f.sig.kind == FnKind::C { self.io } else { f.body.waits() };
        sig.waits |= block;
        let bare = bare || self.bare;
        let mut sorted: Vec<_> = map.iter().collect();
        sorted.sort_by_key(|m| m.0);
        let site = self.site(f);
        let key = format!("{} {} {sorted:?} {bare} {} {site:?}", f.module, f.name, sig.waits);
        if let Some(name) = self.instances.get(&key) {
            return (name.clone(), sig);
        }
        // What goes around a call of C belongs to whoever calls it, and so to their piece.
        let name = if site.is_some() { self.part_name(&f.name) } else { known(&f.name, &key) };
        self.instances.insert(key, name.clone());
        if let Some(row) = site {
            self.sites.insert(name.clone(), row);
        }
        self.jobs.push_back(Job::Function { name: name.clone(), f, map, sig: sig.clone(), bare });
        (name, sig)
    }

    /// What a crash says of the call that is being written, if it calls C.
    fn site(&self, f: &Func) -> Option<String> {
        let says = !matches!(self.root, Root::Measured(_)) && f.sig.kind == FnKind::C;
        says.then(|| format!("{}, {}, {}", self.at(self.calling), quoted(self.within), quoted(crate::headers::in_c(&f.name))))
    }

    /// The implementation of a method for these types, by the function `f`.
    fn implementation(&mut self, declared: &Sig, f: &'a Func, types: &[Ty], args: &[Ty], bare: bool, span: Span) -> Option<(String, Signature)> {
        let Some(bound) = impl_types(declared, types, &f.sig) else {
            self.refuse(span, format!("a call of `{}` whose arguments do not name every type parameter of its `impl`", f.name));
            return None;
        };
        let bound: Vec<Ty> = bound.iter().map(|t| self.plain(t)).collect();
        Some(self.instance(f, &bound, args, bare, false))
    }

    fn enter(&mut self, map: HashMap<String, Ty>, locals: &'a [Local], param_types: Vec<Ty>) {
        self.map = map;
        self.locals = locals;
        self.naturals.clear();
        self.lengths.clear();
        self.behind.clear();
        self.sure.clear();
        self.param_types = param_types;
        self.olds.clear();
        self.declared.clear();
        self.state = State { dead: false, live: vec![false; locals.len()] };
    }

    /// Writes the code of one C function with `run`. What leaves early jumps to its end. The caller pops the `Body`.
    fn body(&mut self, sig: Signature, depth: &'static str, run: impl FnOnce(&mut Self)) -> String {
        self.bodies.push(Body::new(sig, depth, self.scopes.len()));
        let ((), code) = self.nested(|cx| cx.scoped(Kind::Statement, run));
        let ahead = std::mem::take(&mut self.bodies.last_mut().unwrap().ahead);
        format!("{ahead}{code}leave: ;\n")
    }

    /// The first lines of a function: a variable for each parameter.
    fn receive(&mut self, params: &[(Mode, Ty)], locals: &[usize]) -> String {
        let (mut list, mut first) = (String::new(), String::new());
        let waits = self.bodies.last().unwrap().frame.is_some();
        for (n, ((mode, ty), i)) in params.iter().zip(locals).enumerate() {
            // Whoever starts a function that waits puts them into its frame.
            let var = if waits { format!("frame->p{n}") } else { format!("{}_{i}", self.locals[*i].name) };
            if !waits {
                let types = self.param_types(*mode, ty);
                if let [data, len] = &types[..] {
                    list.push_str(&format!(", {data} {var}_data, {len} {var}_len"));
                    first.push_str(&format!("{} {var} = {{{var}_data, {var}_len}};\n", self.c(ty)));
                } else {
                    list.push_str(&format!(", {} {var}", types[0]));
                }
            }
            self.bodies.last_mut().unwrap().vars.insert(*i, var.clone());
            self.state.live[*i] = true;
            if *mode == Mode::Move && self.needs_drop(ty) {
                self.scopes.last_mut().unwrap().slots.push(Slot { c: var, ty: ty.clone(), live: Some(*i) });
            }
        }
        self.line(first);
        list
    }

    fn write(&mut self, name: &str, f: &'a Func, map: HashMap<String, Ty>, sig: Signature) {
        self.within = &f.name;
        let (requires, ensures) = (self.requires(f), self.ensures(f));
        let mut parts: Vec<&Ex> = requires.iter().chain(&ensures).copied().collect();
        f.body.parts(&mut parts);
        if !self.has_c(parts) {
            return;
        }
        self.enter(map, &f.locals, sig.params.iter().map(|p| p.1.clone()).collect());
        self.cuts = false;
        self.naturals = naturals(f, self.bare);
        self.behind = behind(&f.body, &self.naturals);
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        let mut list = String::new();
        let mut before = String::new();
        let block = sig.yields.as_ref().map(|y| (y.kind, self.block_type(y, sig.waits)));
        let mut code = self.body(sig.clone(), "depth + 1", |cx| {
            let all: Vec<usize> = (0..sig.params.len()).collect();
            list = cx.receive(&sig.params, &all);
            for (i, view) in sig.params.iter().enumerate().filter_map(|(i, p)| Some((i, p.1.absent_view()?))) {
                let (v, c, name) = (cx.bodies[0].vars[&i].clone(), cx.c(view), cx.name("given"));
                cx.line(format!("{c} {name} = {v}.tag ? {v}.as.v1._0 : ({c}){{0}};"));
                cx.bodies[0].vars.insert(i, name);
                cx.param_types[i] = view.clone();
            }
            if !cx.bare {
                cx.clauses(&requires, "requires", &f.name);
                before = cx.keep_olds(&ensures);
            }
            let v = if f.sig.kind == FnKind::C { cx.foreign(name, f, &sig) } else { cx.block(&f.body, &sig.ret, sig.how) };
            cx.give(&v);
        });
        if !self.bare {
            // Clauses run after everything the body owns is gone.
            self.state.dead = false;
            let ((), after) = self.nested(|cx| {
                cx.scoped(Kind::Statement, |cx| cx.afterwards(f, &ensures, &sig));
                for (name, ty, _) in cx.olds.clone().into_values() {
                    let drop = cx.drop_of(&ty, &name);
                    cx.line(drop);
                }
            });
            code.push_str(&after);
        }
        let body = self.bodies.pop().unwrap();
        before.push_str(&body.ahead);
        // A call of C has to cost what it costs in C.
        let foreign = f.sig.kind == FnKind::C;
        let mut inline = if foreign { "INLINE " } else { "" };
        if let Some((kind, c)) = &block {
            list.push_str(&format!(", {c} block"));
            inline = "INLINE ";
            if *kind == FnKind::Iter {
                before.push_str(&format!("{} = false;\n", self.declare("bool", "stopped")));
            }
        }
        debug_assert!(self.bodies.is_empty() && self.scopes.is_empty() && body.captures.is_empty());
        if let Root::Measured(of) = self.root {
            // One that is opened has no code of its own, and is looked at inside those that open it.
            let opened = of.sig.kind.opens();
            if std::ptr::eq(of, f) {
                self.copies.push(name.into());
            }
            if std::ptr::eq(of, f) && !opened {
                inline = "__attribute__((noinline, used)) ";
            } else if opened && !f.sig.kind.opens() {
                inline = "__attribute__((used)) ";
            }
        }
        let row = format!("  {{{}, {}, {}}},\n", quoted(name), self.at(f.at), quoted(&f.name));
        self.names.push_str(&row);
        let apart = if fills(f) { "__attribute__((noinline)) " } else { "" };
        let head = format!("{inline}static {apart}{ret} {name}({}{list})", self.context());
        let deep = if foreign { "(void)depth;\n".into() } else {
            let (most, ends) = if self.writer.looks { ("WAVE_MOST_CALLS", "wave_deep_or_late(depth, ") } else { ("MAX_CALLS", "trap_depth(") };
            format!("DEEP({most}) {ends}{}, {});\n", quoted(&f.name), self.at(f.at))
        };
        let Some(frame) = body.frame else { return self.function(name, &head, &format!("{deep}{ret} ret;\n{before}{code}return ret;\n")) };
        let head = self.call_head(&sig.params, &ret, false) + &block.map_or(String::new(), |(_, c)| format!(" {c} block;"));
        self.step(Step { name, inline, before: String::new(), head, fixed: &["ret", "block"], top: "int64_t depth = frame->depth;\n".into(), code: format!("{deep}{before}{code}"), ends: ENDS }, frame);
    }

    /// Copies every `old` of the clauses on entry, and returns the declarations of the copies.
    fn keep_olds(&mut self, clauses: &[&'a Ex]) -> String {
        let mut found = vec![];
        clauses.iter().for_each(|c| Self::olds_in(c, &mut found));
        let mut ahead = String::new();
        self.clause = true;
        for e in found {
            let ty = self.real(&e.ty);
            let v = self.value(e, &ty, How::Lend(false));
            let got = self.copied(&v, &ty);
            self.take(&got.c);
            let (name, c) = (self.name("old"), self.variable_type(&got.ty, How::Own));
            ahead.push_str(&format!("{};\n", self.declare(&c, &name)));
            self.line(format!("{name} = {};", got.c));
            self.olds.insert(e, (name, got.ty, c));
        }
        self.clause = false;
        ahead
    }

    /// The contracts and invariants that hold once the function is done.
    fn afterwards(&mut self, f: &'a Func, ensures: &[&'a Ex], sig: &Signature) {
        let fails = sig.err != Ty::Never;
        let ok = if fails { "ret.ok" } else { "ret" };
        let result = if sig.how == How::Own && self.by_pointer(&sig.ret, false) { format!("(&{ok})") } else { ok.into() };
        self.bodies[0].vars.insert(f.result, result);
        if !ensures.is_empty() {
            let ((), checks) = self.nested(|cx| cx.clauses(ensures, "ensures", &f.name));
            let stops = f.sig.kind == FnKind::Iter;
            let when: Vec<&str> = [(self.cuts, "!t->gone"), (fails, "!ret.failed"), (stops, "!stopped")].into_iter().filter(|w| w.0).map(|w| w.1).collect();
            self.line(if when.is_empty() { checks } else { format!("if ({}) {{\n{checks}}}", when.join(" && ")) });
        }
        // Nothing here trusts what a failed call, or one that was cut off, left in its result. What it had as `mut` is
        // looked at all the same.
        let came: Vec<&str> = [(self.cuts, "!t->gone"), (fails, "!ret.failed")].into_iter().filter(|w| w.0).map(|w| w.1).collect();
        let came = if came.is_empty() { "true".to_string() } else { came.join(" && ") };
        let lent = matches!(self.carried(&sig.ret, sig.how), Ty::Named(n, _) if n == "$ref");
        let result = match (lent, peel_maybe(&sig.ret)) {
            (true, _) => format!("({ok})"),
            (false, Some(inner)) => format!("({} ? &{ok}.as.v1._0 : 0)", self.tag(&Ty::of("option", inner.clone()), ok)),
            (false, None) => format!("(&{ok})"),
        };
        let changed = sig.params.iter().enumerate().filter(|(_, p)| p.0 == Mode::Mut).map(|(i, p)| {
            let (v, written) = (&self.bodies[0].vars[&i], f.sig.params[i].2.to_string());
            match &p.1 {
                Ty::Named(n, of) if n == "option" && f.sig.kind == FnKind::C && !of[0].is("cptr") => (format!("({v}->tag ? &{v}->as.v1._0 : 0)"), of[0].clone(), written, "true"),
                // A slice that may be changed is put together from its two parts, so it is no pointer.
                ty if ty.is("slice") => (format!("(&{v})"), ty.clone(), written, "true"),
                ty => (format!("({v})"), ty.clone(), written, "true"),
            }
        });
        let returned = (result, peel_maybe(&sig.ret).unwrap_or(&sig.ret).clone(), f.sig.ret.to_string(), came.as_str());
        for (place, ty, written, when) in changed.chain([returned]).collect::<Vec<_>>() {
            if !f.guarded(self.w, self.p, &ty, self.audit).is_empty() {
                let check = self.invariants_of(f, &ty);
                let message = quoted(&format!("`{}` left a `{written}` that breaks this invariant", f.name));
                self.line(format!("if ({when} && {place}) {check}({place}, {message}, {});", self.passed("depth + 1")));
            }
        }
    }

    /// The function that traps with its message where an invariant is false that `f` answers for, in a `ty` or in what
    /// that holds.
    fn invariants_of(&mut self, f: &Func, ty: &Ty) -> String {
        let key = format!("invariants {} {ty:?}", self.w.source.module(f.at));
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let name = known("invariants", &key);
        self.instances.insert(key, name.clone());
        let head = format!("static void {name}(const {} *x, const char *message, {})", self.c(ty), self.context());
        let body = self.writing(&name, None, |cx| cx.invariants_body(f, ty));
        let down = self.goes_down(ty);
        self.function(&name, &head, &format!("(void)x; (void)message; (void)depth;\n{down}{body}\n"));
        name
    }

    fn invariants_body(&mut self, f: &Func, ty: &Ty) -> String {
        let (mut out, passed) = (String::new(), self.passed("depth"));
        for (which, (of, _, clause)) in self.p.invariants.iter().enumerate().filter(|(_, i)| ty.is(&i.0) && f.guards(self.w, &i.0)) {
            let key = format!("invariant {which} {ty:?}");
            let name = known(&hint(&format!("invariant_{of}")), &key);
            if self.instances.insert(key, name.clone()).is_none() {
                self.jobs.push_back(Job::Invariant { name: name.clone(), which, ty: ty.clone() });
            }
            out.push_str(&format!("if (UNLIKELY(!{name}(x, {passed}))) trap_false(message, {});\n", self.at(clause.at)));
        }
        out + &self.held_invariants(f, ty)
    }

    fn clauses(&mut self, clauses: &[&'a Ex], word: &str, name: &str) {
        for c in clauses {
            self.scoped(Kind::Statement, |cx| {
                cx.clause = true;
                cx.demand(c, c.at, &format!("this `{word}` of `{name}` is false"));
                cx.clause = false;
            });
        }
    }

    fn olds_in(e: &'a Ex, out: &mut Vec<&'a Ex>) {
        if let ExKind::Old(inner) = &e.kind {
            return out.push(inner);
        }
        let mut parts = Vec::new();
        e.parts(&mut parts);
        parts.into_iter().for_each(|p| Self::olds_in(p, out));
    }

    // ---- lines and scopes

    fn line(&mut self, s: String) {
        if !self.state.dead && !s.is_empty() {
            self.out.push_str(&s);
            if !s.ends_with('\n') {
                self.out.push('\n');
            }
        }
    }

    /// What `run` writes, apart from the rest.
    fn nested<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> (T, String) {
        let outer = std::mem::take(&mut self.out);
        let got = run(self);
        (got, std::mem::replace(&mut self.out, outer))
    }

    /// Runs `run` in a scope of its own and frees what is left in it.
    fn scoped<T>(&mut self, kind: Kind, run: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(Scope { kind, slots: vec![], defers: vec![], held: None, ahead: String::new() });
        let (got, code) = self.nested(|cx| {
            let got = run(cx);
            if !cx.state.dead {
                cx.clean(cx.scopes.len() - 1, Exit::Normal);
            }
            got
        });
        let ahead = self.scopes.pop().unwrap().ahead;
        if !code.is_empty() {
            self.out.push_str(&ahead);
            self.out.push_str(&code);
        }
        got
    }

    /// Ends scope `i`: its deferred statements, last first, and then what it still owns.
    fn clean(&mut self, i: usize, how: Exit) {
        let inner = self.scopes.split_off(i + 1);
        let defers = std::mem::take(&mut self.scopes[i].defers);
        for (takes, s) in defers.iter().rev() {
            // Moving a value that an `errdefer` would use up switches that `errdefer` off.
            if takes.as_ref().is_none_or(|t| how != Exit::Normal && t.iter().all(|i| self.state.live[*i])) {
                self.deferred(s);
            }
        }
        self.scopes[i].defers = defers;
        for k in (0..self.scopes[i].slots.len()).rev() {
            let Slot { c, ty, live } = &self.scopes[i].slots[k];
            if live.is_none_or(|l| self.state.live[l]) {
                let (c, ty) = (c.clone(), ty.clone());
                let drop = self.drop_of(&ty, &c);
                self.line(drop);
            }
        }
        if let Some(give) = self.scopes[i].held.clone() {
            self.line(give);
        }
        self.scopes.extend(inner);
    }

    /// Runs a deferred statement. One that may pause does so under a shield.
    fn deferred(&mut self, s: &'a St) {
        if !(self.p.tasks && s.waits()) {
            return self.stmt(s);
        }
        let shield = self.shield();
        self.scoped(Kind::Deferred, |cx| cx.stmt(s));
        self.line(format!("wave_leave(&{shield});"));
    }

    /// Opens a scope that nothing outside cancels, and returns its name.
    fn shield(&mut self) -> String {
        let shield = self.name("shield");
        let declared = self.declare("scope", &shield);
        self.line(format!("{declared}; wave_shield(t, &{shield});"));
        shield
    }

    /// Leaves every scope from `depth` inwards, and then does `jump`.
    fn exit(&mut self, how: Exit, depth: usize, jump: &str) {
        if self.state.dead {
            return;
        }
        let state = self.state.clone();
        let base = self.bodies.last().unwrap().base;
        // The rest of the way is written where the nursery ends, or where the block was called.
        let gate = self.gate(depth.max(base));
        for i in (gate.map_or(depth.max(base), |g| g + 1)..self.scopes.len()).rev() {
            self.clean(i, how);
        }
        let way = Way { how, depth, jump: jump.into(), state: self.state.clone() };
        if let Some(g) = gate {
            let Kind::Nursery(gate) = &mut self.scopes[g].kind else { unreachable!("found as one") };
            gate.failed.get_or_insert_with(|| way.state.clone());
            let (left, k, id) = (gate.ways.left.clone(), gate.ways.add(way), gate.id);
            self.line(format!("{left} = {k}; goto joined${id};"));
        } else if depth < base {
            self.cross(way);
        } else {
            if let Some(Scope { kind: Kind::Nursery(gate), .. }) = depth.checked_sub(1).and_then(|i| self.scopes.get_mut(i)) {
                gate.failed.get_or_insert(way.state);
            }
            self.line(jump.into());
        }
        self.state = State { dead: true, ..state };
    }

    /// Leaves a block that is called for a place outside.
    fn cross(&mut self, way: Way) {
        let b = self.bodies.len() - 1;
        let around = self.bodies[b].around.as_mut().expect("only a block is left for outside");
        let (left, k) = (around.left.clone(), around.add(way));
        let left = self.reach(b, b - 1, &left, "int");
        self.line(format!("{left} = {k};\n{}", CALLED[0]));
    }

    /// The innermost nursery among the scopes from `depth` on.
    fn gate(&self, depth: usize) -> Option<usize> {
        self.scopes[depth..].iter().rposition(|s| matches!(s.kind, Kind::Nursery(_))).map(|i| depth + i)
    }

    /// Whether anything can cut the code off here: the end of its task, or of a nursery around it.
    fn cancellable(&self) -> bool {
        self.scopes.iter().rev().find_map(|s| match s.kind {
            Kind::Nursery(_) => Some(true),
            Kind::Deferred => Some(false),
            Kind::Statement | Kind::Block => None,
        }).unwrap_or(true)
    }

    /// Follows whatever may have been cut off. Then there is no result, and this function ends the same way.
    fn cut(&mut self, when: &str) {
        if self.state.dead || !self.cancellable() {
            return;
        }
        self.cuts = true;
        let before = self.state.clone();
        // What still runs here is not cut off.
        let ((), code) = self.nested(|cx| {
            cx.line("t->gone = false;".into());
            cx.go_home(Exit::Gone, GONE);
        });
        self.state = before;
        self.line(format!("if (UNLIKELY({when})) {{\n{code}}}"));
    }

    /// The Wave function or closure being written, whatever block of it the walk is in.
    fn home(&self) -> usize {
        self.bodies.iter().rposition(|b| b.around.is_none()).unwrap()
    }

    // ---- variables

    /// The C variable of a local, seen from body `b`.
    fn var(&mut self, b: usize, i: usize) -> String {
        if let Some(v) = self.bodies[b].vars.get(&i) {
            return v.clone();
        }
        // A closure points at what the function around it owns, and copies what that only refers to: the variable that
        // holds a reference may end before the closure does.
        let outer = self.var(b - 1, i);
        let ty = self.local_type(i);
        let field = format!("{}_{i}", self.locals[i].name);
        let (seen, declared, value) = match self.locals[i].origin {
            Origin::Owned { .. } => (format!("(*env->{field})"), format!("{} *{field};", self.c(&ty)), format!("&{outer}")),
            Origin::Ref { mutable } => (format!("env->{field}"), format!("{} {field};", self.variable_type(&ty, How::Lend(mutable))), outer),
        };
        let small = !self.by_pointer(&ty, false) || ty.is("vec") || ty.is("string");
        let seen = if self.bodies[b].copies && small {
            // `value` leads to it, unless it is what a small thing lent is.
            let c = self.c(&ty);
            let (from, points) = match self.locals[i].origin {
                Origin::Owned { .. } => (seen, false),
                Origin::Ref { mutable } if self.by_pointer(&ty, mutable) => (format!("*{seen}"), true),
                Origin::Ref { .. } => (seen, false),
            };
            self.bodies[b].ahead.push_str(&format!("{c} {field}$own = {from};\n"));
            if points { format!("(&{field}$own)") } else { format!("{field}$own") }
        } else {
            seen
        };
        self.bodies[b].captures.push((declared, value));
        self.bodies[b].vars.insert(i, seen.clone());
        seen
    }

    /// The variable `name` of body `owner`, which is no local of the program, seen from body `b`.
    fn reach(&mut self, b: usize, owner: usize, name: &str, c: &str) -> String {
        if b == owner {
            return name.into();
        }
        let field = (format!("{c} *{name};"), format!("&{}", self.reach(b - 1, owner, name, c)));
        if !self.bodies[b].captures.contains(&field) {
            self.bodies[b].captures.push(field);
        }
        format!("(*env->{name})")
    }

    /// The variable of the function being written that holds its result, and its type.
    fn returned(&mut self) -> (String, String) {
        let out = self.out_type(&self.bodies.last().unwrap().sig);
        let c = self.c(&out);
        (self.reach(self.bodies.len() - 1, self.home(), "ret", &c), c)
    }

    /// What declares the variable `name` of type `c`. Every variable that may be needed after a pause is declared by this.
    fn declare(&mut self, c: &str, name: &str) -> String {
        self.declared.insert(name.into(), c.into());
        format!("{c} {name}")
    }

    /// The place a local stands for.
    fn local(&mut self, i: usize) -> String {
        let var = self.var(self.bodies.len() - 1, i);
        match self.locals[i].origin {
            Origin::Ref { mutable } if self.by_pointer(&self.local_type(i), mutable) => format!("(*{var})"),
            Origin::Ref { .. } | Origin::Owned { .. } => var,
        }
    }

    /// Makes a local out of a value, in the scope with this number.
    fn bind(&mut self, i: usize, value: &str, scope: usize) {
        let (ty, how) = (self.local_type(i), self.bound(i));
        let var = format!("{}_{i}", self.locals[i].name);
        let (c, value) = match how {
            How::Own if self.clause && int_range(&ty).is_some() => (self.c(&ty), format!("fit_{}({value}, {})", number(&ty), self.at(self.locals[i].at))),
            How::Own | How::Lend(_) => (self.variable_type(&ty, how), value.to_string()),
        };
        let declared = self.declare(&c, &var);
        self.line(format!("{declared} = {value};"));
        self.born(i, var, scope);
    }

    /// Makes `T name = x;` out of `T v = x; T name = v;`, the last two lines, since nobody else knows `v`.
    fn name_at_once(&mut self, v: &str) {
        let Some(rest) = self.out.strip_suffix(&format!(" = {v};\n")) else { return };
        let Some((before, declared)) = rest.rsplit_once('\n') else { return };
        let start = before.rfind('\n').map_or(0, |n| n + 1);
        let Some((ty, _)) = declared.rsplit_once(' ') else { return };
        if let Some(x) = before[start..].strip_prefix(&format!("{ty} {v} = ")) {
            let line = format!("{declared} = {x}\n");
            self.out.truncate(start);
            self.out.push_str(&line);
        }
    }

    fn bound(&self, i: usize) -> How {
        match self.locals[i].origin {
            Origin::Owned { .. } => How::Own,
            Origin::Ref { mutable } => How::Lend(mutable),
        }
    }

    fn born(&mut self, i: usize, var: String, scope: usize) {
        self.bodies.last_mut().unwrap().vars.insert(i, var.clone());
        self.state.live[i] = true;
        let ty = self.local_type(i);
        if self.bound(i) == How::Own && self.needs_drop(&ty) {
            self.scopes[scope].slots.push(Slot { c: var, ty, live: Some(i) });
        }
    }

    // ---- blocks and statements

    /// Writes a block between braces of its own. Its value is in the variable that is returned.
    fn block(&mut self, b: &'a Block, want: &Ty, how: How) -> String {
        let result = self.result(want, how);
        let ((), code) = self.nested(|cx| cx.inside(b, want, how, &result));
        self.braces("", code);
        self.arrived(result, want, how)
    }

    fn inside(&mut self, b: &'a Block, want: &Ty, how: How, result: &str) {
        self.scoped(Kind::Block, |cx| {
            b.stmts.iter().for_each(|s| cx.stmt(s));
            if let Some(v) = &b.value {
                cx.arm(v, want, how, result);
            }
        });
    }

    /// The final expression of a path. Temporaries end here when a value leaves, and with the whole statement when a
    /// reference does.
    fn arm(&mut self, e: &'a Ex, want: &Ty, how: How, result: &str) {
        self.scoped(if how == How::Own { Kind::Statement } else { Kind::Block }, |cx| {
            let v = cx.value(e, want, how);
            cx.fill(result, &v);
        });
    }

    /// Drops what this arm of the one at `at` still has and another one gave away.
    fn let_go(&mut self, at: Span, arm: usize) {
        if !self.state.dead {
            self.p.let_go(at, arm).iter().for_each(|s| self.stmt(s));
        }
    }

    fn fill(&mut self, result: &str, v: &str) {
        self.take(v);
        if !result.is_empty() {
            self.line(format!("{result} = {v};"));
        }
    }

    /// A variable that several paths fill in, or nothing for a value of no interest.
    fn result(&mut self, want: &Ty, how: How) -> String {
        if want.is("unit") || *want == Ty::Never {
            return String::new();
        }
        let name = self.name("r");
        let c = self.variable_type(want, how);
        let declared = self.declare(&c, &name);
        self.line(format!("{declared};"));
        name
    }

    /// The value of a filled variable, owned from here on.
    fn arrived(&mut self, result: String, want: &Ty, how: How) -> String {
        if result.is_empty() {
            return "0".into();
        }
        if how == How::Own {
            self.own(&result, want);
        }
        result
    }

    /// The type of a variable, where whole numbers are wide inside a clause.
    fn variable_type(&mut self, ty: &Ty, how: How) -> String {
        if self.clause && int_range(ty).is_some() && how != How::Lend(true) {
            return "big".into();
        }
        let carried = self.carried(ty, how);
        self.c(&carried)
    }

    fn braces(&mut self, head: &str, code: String) {
        if !self.state.dead || !code.is_empty() {
            let gap = if code.is_empty() || code.ends_with('\n') { "" } else { "\n" };
            self.out.push_str(&format!("{head}{{\n{code}{gap}}}\n"));
        }
    }

    /// Two paths that start alike and meet again.
    fn either(&mut self, cond: &str, yes: impl FnOnce(&mut Self), no: impl FnOnce(&mut Self)) {
        let before = self.state.clone();
        if before.dead {
            return;
        }
        let ((), a) = self.nested(yes);
        let after = std::mem::replace(&mut self.state, before.clone());
        let ((), b) = self.nested(no);
        self.out.push_str(&format!("if ({cond}) {{\n{a}}}"));
        self.out.push_str(&if b.is_empty() { "\n".to_string() } else { format!(" else {{\n{b}}}\n") });
        if self.state.dead {
            self.state = after;
        }
        self.state.live.truncate(before.live.len());
    }

    fn give(&mut self, v: &str) {
        self.take(v);
        let ret = self.returned().0;
        // The failure stays unwritten: nothing reads it unless `failed` is set.
        self.line(if self.bodies.last().unwrap().sig.err == Ty::Never { format!("{ret} = {v};") } else { format!("({ret}).ok = {v}; ({ret}).failed = false;") });
    }

    fn fail_with(&mut self, v: &str, from: &Ty) {
        self.take(v);
        if let Some(g) = self.gate(self.bodies[self.home()].base) {
            let Kind::Nursery(Gate { id, owner, err, .. }) = &self.scopes[g].kind else { unreachable!("found as one") };
            let (id, owner, to) = (*id, *owner, err.clone());
            let (err, c) = (self.widened(v, from, &to), self.c(&to));
            let mine = self.reach(self.bodies.len() - 1, owner, &format!("mine${id}"), &c);
            self.line(format!("{mine} = {err};"));
            return self.exit(Exit::Error, g + 1, &format!("left${id} = {FAILED}; goto joined${id};"));
        }
        let to = self.bodies.last().unwrap().sig.err.clone();
        let err = self.widened(v, from, &to);
        let (ret, out) = self.returned();
        self.line(format!("{ret} = ({out}){{.err = {err}, .failed = true}};"));
        self.go_home(Exit::Error, "goto leave;");
    }

    /// Leaves the whole function.
    fn go_home(&mut self, how: Exit, jump: &str) {
        self.exit(how, self.bodies[self.home()].base, jump);
    }

    /// Stops the program with `what` unless `e` holds.
    fn demand(&mut self, e: &'a Ex, span: Span, what: &str) {
        let sides = match &e.kind {
            ExKind::Binary(op, a, b) if compares(*op) => Some(self.sides(*op, a, b)),
            _ => None,
        };
        let holds = match &sides {
            Some(s) => s.0.clone(),
            None => self.value(e, &Ty::named("bool"), How::Lend(false)),
        };
        let Some((_, a, b, ty)) = sides else {
            return self.line(format!("if (UNLIKELY(!({holds}))) trap_false({}, {});", quoted(what), self.at(span)));
        };
        if !self.state.dead {
            let trap = if int_range(&ty).is_some() { "trap_sides".into() } else { self.glue(Glue::Sides, &ty) };
            self.line(format!("if (UNLIKELY(!({holds}))) {trap}({}, {a}, {b}, {});", quoted(what), self.at(span)));
        }
    }

    fn stmt(&mut self, s: &'a St) {
        self.scoped(Kind::Statement, |cx| cx.statement(s));
    }

    fn statement(&mut self, s: &'a St) {
        // Lines that nothing reaches are left out one by one, and a loop would be written without those before it.
        if self.state.dead && matches!(s.kind, StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. }) {
            return;
        }
        // The block around this statement, where its names live on.
        let around = self.scopes.len() - 2;
        match &s.kind {
            StKind::Let(i, e) => {
                let ty = self.local_type(*i);
                let v = self.stored(e, &ty, self.bound(*i));
                self.take(&v);
                self.bind(*i, &v, around);
                if !self.needs_drop(&ty) {
                    self.name_at_once(&v);
                }
                if let Some(n) = said_length(e) {
                    self.lengths.insert(*i, n);
                }
            }
            StKind::Destructure(names, e) => {
                // Out of its box, if it is in one, which ends here.
                let ty = peel(&self.real(&e.ty)).clone();
                let v = self.value(e, &ty, How::Own);
                self.take(&v);
                let fields = self.w.fields(&ty).unwrap_or_default();
                for (i, (field, _)) in names.iter().zip(fields) {
                    self.bind(*i, &format!("{v}.f_{field}"), around);
                }
            }
            StKind::Assign(op, place, value) => {
                let mut keys = vec![];
                self.keys(place, true, &mut keys);
                let ty = self.real(&place.ty);
                let new = match op {
                    None => self.stored(value, &ty, How::Own),
                    Some(BinOp::Shl | BinOp::Shr) => self.value(value, &self.real(&value.ty), How::Lend(false)),
                    Some(_) => self.value(value, &ty, How::Lend(false)),
                };
                let (to, _) = self.resolve(place, &mut keys.into_iter());
                if let Some(op) = op {
                    let v = self.arithmetic(*op, &to, &new, &ty, s.at);
                    return self.line(format!("{to} = {v};"));
                }
                self.take(&new);
                let revived = match place.kind {
                    ExKind::Local(i) if !std::mem::replace(&mut self.state.live[i], true) => true,
                    _ => false,
                };
                if !revived {
                    let drop = self.drop_of(&ty, &to);
                    self.line(drop);
                }
                self.line(format!("{to} = {new};"));
            }
            StKind::Do(e) | StKind::Discard(e) => {
                let ty = self.real(&e.ty);
                let how = if e.lends(self.w).is_some() || Interp::is_place(e) { How::Lend(false) } else { How::Own };
                self.value(e, &ty, how);
            }
            StKind::Defer { on_error, stmt } => {
                // Its own locals do not exist yet.
                let takes = on_error.then(|| stmt.takes().into_iter().filter(|i| self.state.live[*i]).collect());
                self.scopes[around].defers.push((takes, stmt));
            }
            StKind::Yield(e) => self.lend(e),
            StKind::Assert(e) => self.demand(e, s.at, "this assertion is false"),
            StKind::Failed(why) => {
                let why = self.value(why, &Ty::named("string"), How::Own);
                self.line(format!("wave_trap_text({}, {why});", self.at(s.at)));
            }
            StKind::For { binds, seq, body, turns: None } => self.each(binds, seq, body),
            StKind::For { binds, seq, body, turns: Some(next) } => self.turns(binds, seq, body, next),
            StKind::Par { seq, item } => self.par(seq, item),
            StKind::AwaitPar { seq, over, next, run } => self.await_par(seq, over, *next, run),
            StKind::While(cond, body) => {
                let ((), code) = self.nested(|cx| {
                    cx.scoped(Kind::Statement, |cx| {
                        let c = cx.value(cond, &Ty::named("bool"), How::Lend(false));
                        // What the condition made is freed before the loop goes on or ends.
                        cx.line(format!("go = {c};"));
                    });
                    cx.line("if (!go) break;".into());
                    for (i, limit) in under(cond, &cx.naturals) {
                        let ((), said) = cx.nested(|cx| cx.scoped(Kind::Statement, |cx| {
                            let most = cx.value(limit, &Ty::named("i64"), How::Lend(false));
                            let (local, at) = (cx.local(i), cx.at(cond.at));
                            cx.line(format!("wave_under({local}, {most}, {at});"));
                        }));
                        cx.line(said);
                    }
                    cx.round(body, LOOP);
                });
                let quick = self.quick_while(cond, body);
                let mark = if quick.is_some() { rest(cond.at) } else { mark(cond.at) };
                self.line(quick.unwrap_or_default());
                self.looped(self.marked(mark), "for (bool go;;) ", code);
                // Every way out of `while true` is a jump or a `break`, and flow.rs found where nothing follows.
                self.state.dead |= matches!(cond.kind, ExKind::Bool(true)) && !leaves(body);
            }
        }
    }

    /// Where work of an isolate can go on for ever, it looks whether that is late.
    fn look(&mut self, how: &str, at: Span) -> String {
        if self.writer.looks { format!("{how}({});\n", self.at(at)) } else { String::new() }
    }

    /// Writes a loop with its mark.
    fn looped(&mut self, mark: String, head: &str, code: String) {
        self.braces(&format!("{mark} {head}"), format!("{code}{mark}\n"));
    }

    /// A loop body, after which every variable of the outside is as it was.
    fn round(&mut self, body: &'a Block, jumps: Jumps) {
        let before = self.state.clone();
        let look = self.look("WAVE_LOOK", body.at);
        self.line(look);
        self.bodies.last_mut().unwrap().loops.push((self.scopes.len(), jumps));
        self.inside(body, &unit(), How::Own, "");
        self.bodies.last_mut().unwrap().loops.pop();
        self.state = before;
    }

    /// The local that a loop body only adds the element to, and where. Such a loop needs one check for each block.
    fn adds_up(&self, element: usize, body: &Block) -> Option<(usize, String)> {
        let ([St { at: place, kind: StKind::Assign(Some(BinOp::Add), to, value) }], None) = (&body.stmts[..], &body.value) else { return None };
        let (ExKind::Local(total), ExKind::Local(x)) = (&to.kind, &value.kind) else { return None };
        let fits = *x == element && total != x && [*total, *x].iter().all(|i| self.local_type(*i).is("i64"));
        fits.then(|| (*total, self.at(*place)))
    }

    fn each(&mut self, binds: &'a [usize], seq: &'a Ex, body: &'a Block) {
        if seq.opens().is_some() {
            self.open_with(binds[0], seq, body, None, true, &unit(), How::Own);
            return;
        }
        let i = self.name("i");
        if let ExKind::Range(from, to) = &seq.kind {
            let ty = self.real(&from.ty);
            let (a, b) = (self.value(from, &ty, How::Own), self.value(to, &ty, How::Own));
            let c = self.c(&ty);
            let under = if matches!(from.kind, ExKind::Int(0..)) { self.length_of(to) } else { None };
            let numbers = Numbers::All { i: &i, from: &a, end: &b };
            let quick = if ty.is("i64") { self.quick(Turn { at: seq.at, bind: binds[0], place: None, list: None, under, numbers, body }) } else { None };
            if quick.is_none() {
                self.make_room(body, binds[0], &format!("WAVE_ROUNDS({a}, {b})"));
            }
            let ((), code) = self.nested(|cx| cx.scoped(Kind::Block, |cx| {
                cx.bind(binds[0], &i, cx.scopes.len() - 1);
                cx.round(body, LOOP);
            }));
            if let Some((quick, end)) = quick {
                self.line(quick);
                let head = format!("for (; {i} < {end}; {i}++) ");
                return self.looped(self.marked(rest(seq.at)), &head, code);
            }
            // Loops share the name `end`, unless it may have to go into a frame.
            let end = if self.machine { self.name("end") } else { "end".into() };
            let behind = self.behind.get(&binds[0]).cloned().unwrap_or_default();
            let at = self.at(seq.at);
            let code = behind.into_iter().map(|(n, start)| format!("wave_behind({}, {}, {i}, {end}, {at});\n", self.local(n), expr::literal(start))).collect::<String>() + &code;
            self.declare(&c, &end);
            let declared = self.declare(&c, &i);
            return self.looped(self.marked(mark(seq.at)), &format!("for ({declared} = {a}, {end} = {b}; {i} < {end}; {i}++) "), code);
        }
        let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
        let ty = peel(&self.real(&seq.ty)).clone();
        let Ty::Named(kind, args) = &ty else { return };
        let list = Ty::of("slice", args[0].clone());
        let v = match kind.as_str() {
            "vec" | "slice" | "array" | "buf" => self.value(seq, &list, How::Lend(mutable)),
            "items" | "map" => self.value(seq, &ty, How::Lend(mutable)),
            _ => return drop(self.refuse(seq.at, format!("a loop over a `{ty}` that is not written out"))),
        };
        let (place, own) = binds.split_at(usize::from(place_of(binds, seq).is_some()));
        // Its own copy: `items` is used up on the way, and C may not see that the others stay as they are.
        let (over, mut number, mut quick) = (self.name("over"), i.clone(), None);
        let (head, places) = match kind.as_str() {
            "items" => {
                let (c, piece) = (self.c(&ty), self.c(&args[0]));
                let declared = self.declare(&c, &over);
                self.line(format!("{declared} = {v};"));
                self.declare(&piece, &i);
                let next = if args[0].is("str") { format!("next_piece(&{over}, &{i})") } else { format!("WAVE_NEXT_CHUNK({over}, {i})") };
                let mut count = String::new();
                if let [_] = place {
                    number = self.name("at");
                    let declared = self.declare("int64_t", &number);
                    self.line(format!("{declared} = 0;"));
                    count = format!("{number}++");
                }
                (format!("for ({piece} {i}; {next}; {count}) "), vec![i.clone()])
            }
            "map" => (format!("for ({} = 0; {i} < {v}->len; {i}++) if ({v}->data[{i}].live) ", self.declare("int64_t", &i)), vec![format!("{v}->data[{i}].key"), format!("{v}->data[{i}].value")]),
            _ => {
                let c = self.c(&list);
                let declared = self.declare(&c, &over);
                self.line(format!("{declared} = {v};"));
                if let Some((total, at)) = self.adds_up(own[0], body) {
                    let total = self.local(total);
                    return self.line(format!("{} {total} = total_i64({total}, {over}.data, {over}.len, {at});", self.marked(mark(seq.at))));
                }
                let (data, end) = (format!("{over}.data"), format!("{over}.len"));
                let numbers = Numbers::All { i: &i, from: "0", end: &end };
                quick = self.quick(Turn { at: seq.at, bind: own[0], place: place.first().copied(), list: Some((seq, &data)), under: Some(seq), numbers, body });
                if quick.is_none() {
                    self.make_room(body, binds[0], &format!("(uint64_t){end}"));
                }
                (format!("for ({} = 0; {i} < {over}.len; {i}++) ", self.declare("int64_t", &i)), vec![format!("{over}.data[{i}]")])
            }
        };
        let ((), code) = self.nested(|cx| cx.scoped(Kind::Block, |cx| {
            place.iter().for_each(|b| cx.bind(*b, &number, cx.scopes.len() - 1));
            for (b, place) in own.iter().zip(&places) {
                let ty = cx.local_type(*b);
                let How::Lend(mutable) = cx.bound(*b) else { unreachable!("a loop lends its elements") };
                let v = if cx.by_pointer(&ty, mutable) { format!("&{place}") } else { place.clone() };
                cx.bind(*b, &v, cx.scopes.len() - 1);
            }
            cx.round(body, LOOP);
        }));
        match quick {
            Some((quick, end)) => {
                self.line(quick);
                let head = format!("for (; {i} < {end}; {i}++) ");
                self.looped(self.marked(rest(seq.at)), &head, code);
            }
            None => self.looped(self.marked(mark(seq.at)), &head, code),
        }
    }
}

/// Whether `e` cannot be below zero when none of `known` is. A sum that does not fit traps, so it never wraps to there.
fn natural(e: &Ex, known: &HashSet<usize>) -> bool {
    let all = |b: &Block| b.value.as_deref().is_some_and(|v| natural(v, known));
    match &e.kind {
        _ if int_range(&e.ty).is_some_and(|(least, _)| least == 0) => true,
        ExKind::Int(n) => *n >= 0,
        ExKind::Local(i) => known.contains(i),
        ExKind::Call { callee: Callee::Fn(module, name, _), args, .. } if library::row(module, name, Some(&e.ty), false).is_some() => match (module.as_str(), name.as_str()) {
            (_, "len") | ("core", "abs") => true,
            ("core", "min") => args.iter().all(|a| natural(&a.1, known)),
            ("core", "max") => args.iter().any(|a| natural(&a.1, known)),
            _ => false,
        },
        ExKind::Binary(BinOp::Add | BinOp::Mul | BinOp::Div | BinOp::BitOr | BinOp::BitXor, a, b) => natural(a, known) && natural(b, known),
        // The sign of what is divided or shifted stays, and `&` keeps only what both have.
        ExKind::Binary(BinOp::Rem | BinOp::Shr, a, _) => natural(a, known),
        ExKind::Binary(BinOp::BitAnd, a, b) => natural(a, known) || natural(b, known),
        // It keeps the value or traps.
        ExKind::Convert(a) => int_range(&a.ty).is_some() && natural(a, known),
        ExKind::Block(b) => all(b),
        ExKind::If(_, then, other) => all(then) && other.as_deref().is_some_and(|e| natural(e, known)),
        _ => false,
    }
}

/// How many elements `v[at..at + 8]` has.
fn said_length(e: &Ex) -> Option<i128> {
    let ExKind::Index(_, k) = &e.kind else { return None };
    let ExKind::Range(from, to) = &k.kind else { return None };
    let ExKind::Binary(BinOp::Add, start, n) = &to.kind else { return None };
    let ExKind::Int(n) = n.kind else { return None };
    (e.ty.is("slice") && room::same(start, from)).then_some(n)
}

/// Whether a clause that holds says that the local `i` is not below zero.
fn asks_natural(clause: &Ex, i: usize) -> bool {
    let (is_it, zero) = (|e: &Ex| matches!(e.kind, ExKind::Local(l) if l == i), |e: &Ex| matches!(e.kind, ExKind::Int(n) if n >= 0));
    match &clause.kind {
        ExKind::Binary(BinOp::And, a, b) => asks_natural(a, i) || asks_natural(b, i),
        ExKind::Binary(BinOp::Le | BinOp::Lt, a, b) => zero(a) && is_it(b),
        ExKind::Binary(BinOp::Ge | BinOp::Gt, a, b) => is_it(a) && zero(b),
        _ => false,
    }
}

/// The locals that a true condition shows to be below what is on its right, and that. `2 * i + 1 < len(v)` shows it for `i`:
/// of numbers that are not below zero, neither a sum nor a product with at least one is less than `i`, and one that does
/// not fit has trapped. The condition calls nothing but `len`, so all is still as it was when the block begins.
fn under<'a>(condition: &'a Ex, naturals: &HashSet<usize>) -> Vec<(usize, &'a Ex)> {
    fn holds_up(e: &Ex, naturals: &HashSet<usize>, out: &mut Vec<usize>) {
        match &e.kind {
            ExKind::Local(i) if naturals.contains(i) => out.push(*i),
            ExKind::Binary(BinOp::Add, a, b) if natural(a, naturals) && natural(b, naturals) => [a, b].into_iter().for_each(|e| holds_up(e, naturals, out)),
            ExKind::Binary(BinOp::Mul, a, b) => match (&a.kind, &b.kind) {
                (ExKind::Int(1..), _) => holds_up(b, naturals, out),
                (_, ExKind::Int(1..)) => holds_up(a, naturals, out),
                _ => {}
            },
            _ => {}
        }
    }
    fn parts<'a>(e: &'a Ex, naturals: &HashSet<usize>, out: &mut Vec<(usize, &'a Ex)>) {
        let (less, more) = match &e.kind {
            ExKind::Binary(BinOp::And, a, b) => return [a, b].into_iter().for_each(|e| parts(e, naturals, out)),
            ExKind::Binary(BinOp::Lt, a, b) => (a, b),
            ExKind::Binary(BinOp::Gt, a, b) => (b, a),
            _ => return,
        };
        let mut found = vec![];
        holds_up(less, naturals, &mut found);
        // Clang knows the comparison itself.
        if !matches!(less.kind, ExKind::Local(_)) && less.ty.is("i64") && matches!(more.kind, ExKind::Local(_) | ExKind::Int(_) | ExKind::Call { .. }) {
            out.extend(found.into_iter().map(|i| (i, &**more)));
        }
    }
    let mut quiet = true;
    condition.walk(&mut |e| quiet &= match &e.kind {
        ExKind::Call { callee: Callee::Fn(module, name, _), .. } => name == "len" && library::row(module, name, None, false).is_some(),
        ExKind::Int(_) | ExKind::Bool(_) | ExKind::Local(_) | ExKind::Field(..) | ExKind::Binary(..) | ExKind::Not(_) => true,
        _ => false,
    });
    let mut out = vec![];
    if quiet {
        parts(condition, naturals, &mut out);
    }
    out
}

/// The locals of a function that are never below zero. An index that is one needs no check after `i < len(v)`.
///
/// Why it holds: take the first moment at which one of them is below zero. Something wrote it just then. It was no `mut`
/// loan, since a local that is lent so is left out. So it was a parameter, of which a clause that is checked before the
/// body says that it is not; or the number of a loop over a range, which only grows from where the range starts; or a
/// `let`, `=` or `+=` of a value that `natural` accepts. That value was made of others that were not yet below zero, and
/// so it is not either.
fn naturals(f: &Func, bare: bool) -> HashSet<usize> {
    let body = &f.body;
    let (mut all, mut writes, mut lent) = (HashSet::new(), Vec::new(), Vec::<&Ex>::new());
    for s in body.statements() {
        match &s.kind {
            StKind::Let(i, e) => {
                all.insert(*i);
                writes.push((*i, e));
            }
            StKind::Assign(None | Some(BinOp::Add), Ex { kind: ExKind::Local(i), .. }, e) => writes.push((*i, e)),
            StKind::For { binds, seq: Ex { kind: ExKind::Range(from, _), .. }, turns: None, .. } => {
                all.insert(binds[0]);
                writes.push((binds[0], from));
            }
            StKind::Par { seq, item } => {
                let ExKind::Closure { params, .. } = &item.kind else { unreachable!("the checker made one") };
                all.extend(place_of(params, seq));
                lent.push(seq);
            }
            StKind::For { binds, seq, .. } => {
                all.extend(place_of(binds, seq));
                lent.push(seq);
            }
            StKind::Assign(_, e, _) | StKind::AwaitPar { seq: e, .. } => lent.push(e),
            StKind::Destructure(..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::While(..) | StKind::Yield(_) => {}
        }
    }
    if !bare {
        let taken = f.sig.params.iter().enumerate().filter(|(_, p)| p.1 != Mode::Mut).map(|(i, _)| i);
        all.extend(taken.filter(|i| f.requires.iter().any(|c| asks_natural(c, *i))));
    }
    for e in body.exprs() {
        match &e.kind {
            ExKind::Call { args, .. } => lent.extend(args.iter().filter(|a| a.0 == Mode::Mut).map(|a| &a.1)),
            ExKind::Lock(all) => lent.extend(all),
            ExKind::MutRef(e) | ExKind::SomeRef(e) | ExKind::With { value: e, .. } | ExKind::Match { value: e, .. } => lent.push(e),
            // These read their parts, or hold statements, which are looked at above.
            ExKind::Bad | ExKind::End | ExKind::Int(_) | ExKind::Float(_) | ExKind::Bool(_) | ExKind::Str(_) | ExKind::File(_) | ExKind::Join(_) | ExKind::Local(_)
            | ExKind::Const(_) | ExKind::FnName(_) | ExKind::Field(..) | ExKind::Index(..) | ExKind::Range(..) | ExKind::Struct(_) | ExKind::Variant(..)
            | ExKind::NoRef | ExKind::Array(_) | ExKind::Neg(_) | ExKind::Not(_) | ExKind::BitNot(_) | ExKind::Binary(..) | ExKind::Convert(_)
            | ExKind::Truncate(_) | ExKind::Box(_) | ExKind::Dyn(_) | ExKind::Copy(_) | ExKind::Move(_) | ExKind::Old(_) | ExKind::Try(_)
            | ExKind::CatchResult(_) | ExKind::CatchBlock(..) | ExKind::Block(_) | ExKind::If(..) | ExKind::Quant { .. } | ExKind::Return(_)
            | ExKind::Fail(_) | ExKind::Closure { .. } | ExKind::Nursery { .. } | ExKind::Spawn { .. } | ExKind::Break | ExKind::Continue => {}
        }
    }
    all.retain(|i| !lent.iter().any(|e| matches!(e.kind, ExKind::Local(l) if l == *i)));
    while let Some((i, _)) = writes.iter().find(|(i, e)| all.contains(i) && !natural(e, &all)) {
        all.remove(i);
    }
    all
}

/// The variables that are never past the number of a loop when one of its turns begins, by the local of that number.
///
/// Such a one starts from a number that is written there, and the loop from one that is no smaller. All that happens to it
/// after that is one `+= 1` inside the loop, which is in no further loop and in no closure, so once in a turn at most. A
/// loop or closure around this one has the start inside as well. So after some turns it has grown by no more than the
/// number of the loop. It is no `mut` loan, since it is one of `naturals`.
fn behind(body: &Block, naturals: &HashSet<usize>) -> HashMap<usize, Vec<(usize, i128)>> {
    let all = body.statements();
    let mut writes: HashMap<usize, Vec<&St>> = HashMap::new();
    for s in &all {
        if let StKind::Let(i, _) | StKind::Assign(_, Ex { kind: ExKind::Local(i), .. }, _) = &s.kind {
            writes.entry(*i).or_default().push(s);
        }
    }
    // What may run many times: the inside of each loop and of each closure.
    let mut many: Vec<(*const Block, Vec<&St>)> = Vec::new();
    for s in &all {
        match &s.kind {
            StKind::For { body, .. } => many.push((body, body.statements())),
            StKind::While(until, body) => {
                many.push((body, body.statements()));
                until.walk(&mut |e| many.extend(e.blocks().into_iter().map(|b| (std::ptr::from_ref(b), b.statements()))));
            }
            _ => {}
        }
    }
    for e in body.exprs() {
        if let ExKind::Closure { body, .. } = &e.kind {
            many.push((body, body.statements()));
        }
    }
    let holds = |inside: &[&St], s: &St| inside.iter().any(|x| std::ptr::eq(*x, s));
    let mut found: HashMap<usize, Vec<(usize, i128)>> = HashMap::new();
    for s in &all {
        let StKind::For { binds, seq: Ex { kind: ExKind::Range(from, _), .. }, body, turns: None } = &s.kind else { continue };
        let ExKind::Int(first) = from.kind else { continue };
        let inside = body.statements();
        for (n, done) in &writes {
            let [St { kind: StKind::Let(_, Ex { kind: ExKind::Int(start), .. }), .. }, grows] = done[..] else { continue };
            let by_one = matches!(&grows.kind, StKind::Assign(Some(BinOp::Add), _, Ex { kind: ExKind::Int(1), .. }));
            let once = many.iter().all(|(b, inner)| std::ptr::eq(*b, body) || !holds(inner, grows) || holds(inner, done[0]));
            if by_one && once && holds(&inside, grows) && !holds(&inside, done[0]) && *start <= first && naturals.contains(n) {
                found.entry(binds[0]).or_default().push((*n, *start));
            }
        }
    }
    // In one order, so that the same program gives the same C.
    found.values_mut().for_each(|v| v.sort());
    found
}

fn compares(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

fn peel_maybe(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Named(n, args) if n == "maybe" => Some(&args[0]),
        _ => None,
    }
}

/// Whether `f` makes a room and fills it. That is slow by itself, and a copy of it in its caller is in the way of the rest.
/// So is the address of a variable that it changes: C would keep that in memory in every round of a loop.
fn fills(f: &Func) -> bool {
    let all = f.body.exprs();
    let calls = |name: &str| all.iter().any(|e| matches!(&e.kind, ExKind::Call { callee: Callee::Fn(m, n, _), .. } if (m == "buf" || m == "ringbuf") && n == name));
    calls("new") && (f.body.loops() || calls("drain"))
}

/// Whether a `break` in here leaves the loop around it.
fn leaves(body: &Block) -> bool {
    fn within(e: &Ex) -> bool {
        let mut blocks: Vec<&Block> = vec![];
        match &e.kind {
            ExKind::Break => return true,
            ExKind::Block(b) | ExKind::CatchBlock(_, _, b) | ExKind::If(_, b, _) => blocks.push(b),
            ExKind::With { body, other, .. } => blocks.extend([body].into_iter().chain(other)),
            _ => {}
        }
        let mut parts = Vec::new();
        e.parts(&mut parts);
        parts.into_iter().any(within) || blocks.into_iter().any(leaves)
    }
    body.stmts.iter().any(|s| match &s.kind {
        // A loop inside keeps its own breaks.
        StKind::For { seq: e, .. } | StKind::While(e, _) | StKind::Par { seq: e, .. } | StKind::AwaitPar { seq: e, .. } => within(e),
        StKind::Let(_, e) | StKind::Destructure(_, e) | StKind::Do(e) | StKind::Discard(e) | StKind::Assert(e) | StKind::Failed(e) | StKind::Yield(e) => within(e),
        StKind::Assign(_, a, b) => within(a) || within(b),
        StKind::Defer { .. } => false,
    }) || body.value.as_deref().is_some_and(within)
}
