//! Runs the typed tree. A reference is a path to a value and is followed on every use, so a hole in the checker shows
//! up as an internal error here, never as a read of dead memory.

use crate::ast::{BinOp, FnKind, Mode, Span};
use crate::check::impl_types;
use crate::crew::Turn;
use crate::embed::Embedded;
use crate::hir::*;
use crate::types::{Class, DOWN, INTS, ShapeTy, Ty, World, bind_args, impl_module, int_range, width};
use crate::memory::held;
use crate::size::Sizes;
use crate::source::{apart, by_name};
use crate::table::Table;
use crate::unseen;
use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{LazyLock, OnceLock};
use std::time::Instant;

mod disk;
mod files;
pub mod inputs;
mod library;
mod loopback;
mod net;
#[cfg_attr(unix, path = "interp/os_unix.rs")]
#[cfg_attr(windows, path = "interp/os_windows.rs")]
mod os;
mod proc;
pub mod rand;
mod stack;
mod par;
pub mod tasks;
mod under;
mod wishes;

pub use files::Files;
pub use os::open_at_once;
use stack::Stack;
use tasks::{End, Tasks};

/// What `ExKind::End` is until the slice that it stands in knows its length.
const THE_END: i128 = i128::MAX;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Unit,
    /// The second part is the type's row in `INTS`.
    Int(i128, usize),
    /// Set when it is an `f32`.
    Float(f64, bool),
    Bool(bool),
    Str(String),
    /// A file that a constant holds. Whoever reads it sees a text or a list of bytes, and no copy is made until `copy`.
    Embedded(Embedded),
    /// Also what a nursery is known by while it is open.
    Id(usize),
    Handle(usize, u32),
    File(usize),
    Signal(usize),
    /// A place in `Interp::atomics`.
    Atomic(usize),
    /// A `rand.repeatable`.
    Numbers(rand::Numbers),
    End(End),
    /// Also arrays, stores and blobs. A box is not seen here at all.
    List(Vec<Value>),
    /// What a `buf` or a `ringbuf` holds, and how much it can hold.
    Buf(Vec<Value>, usize),
    Struct(Rc<str>, Vec<Value>),
    /// Its number is that of the variant. It is this short to keep all values short, as a long list has very many.
    Variant(Rc<str>, u32, Vec<Value>),
    /// An error that does not know the name of its type, such as an id, with that name. Any of several types may be there.
    OneOf(Rc<str>, Box<Value>),
    Map(Box<Map>),
    Pool(Vec<(u32, Option<Value>)>),
    Range(i128, i128, usize),
    Ref(Place),
    /// Two elements lent at once.
    Two(Box<(Place, Place)>),
    /// A reference that turned out absent.
    Nothing,
    Fn(String),
    /// Where the function around it keeps its locals, the closure itself, and what was moved into it.
    Closure(usize, *const Ex, Vec<Value>),
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Map {
    index: HashMap<String, usize>,
    /// In insertion order; removed entries leave a gap.
    entries: Vec<Option<(Value, Value)>>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    /// A field of a struct or a part of a variant.
    Part(usize),
    Element(usize),
    Slice(usize, usize),
    /// A text as a list of its bytes.
    Bytes,
    Key(usize),
    Entry(usize),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    slot: usize,
    steps: Vec<Step>,
}

impl Place {
    fn then(&self, step: Step) -> Place {
        let mut steps = self.steps.clone();
        steps.push(step);
        Place { slot: self.slot, steps }
    }
}

/// What is at the end of a path.
enum Look<'a> {
    Value(&'a Value),
    Text(&'a str),
    /// Of a text, so they are not values of their own.
    Bytes(&'a [u8]),
    List(&'a [Value]),
}

#[derive(Debug, Clone)]
pub struct Trap {
    pub at: Span,
    pub message: String,
    /// The calls that led there, innermost first.
    pub calls: Vec<String>,
    pub cause: Cause,
    /// The contract clause that was being checked, and how many calls deep.
    pub clause: Option<(Span, usize)>,
}

/// What a trap is about.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Cause {
    Program,
    /// No room for another call.
    Stack,
    /// The isolate with this number is full, or late.
    Full(usize),
    Late(usize),
    /// Out of steps or memory, or something that only a compiled program can do.
    Machine,
}

impl Trap {
    /// Prints it as a compiled program does, and the calls that led there.
    pub fn tell(&self, source: &crate::Source) {
        eprintln!("{}:{}:{}: trap: {}", source.path(self.at), self.at.line, self.at.col, self.message);
        self.calls.iter().for_each(|c| eprintln!("    in `{c}`"));
    }

    /// Whether this is about clause `c` of the function that was called first.
    pub fn broke(&self, c: &Ex) -> bool {
        self.clause == Some((c.at, 2))
    }
}

enum Leave {
    Return(Value),
    Fail(Value),
    /// The task was called back. `defer` and `errdefer` run, and nothing catches it.
    Cancel,
    /// The loop that ran this `iter fn` ended before it did.
    Stop,
    Break,
    Continue,
    Trap(Box<Trap>),
}

type Run<T> = Result<T, Leave>;

/// A deferred statement. An `errdefer` comes with what it takes from outside, and runs only while that is all there.
type Deferred<'s> = (Option<Vec<usize>>, &'s St);

enum Open {
    Reading(files::Source),
    Writing(Vec<u8>),
    Appending(files::Appended),
    Listener(std::net::TcpListener),
    Conn(std::net::TcpStream, net::Sends),
    /// A listener on simulated time: its port, and the connections that nobody accepted yet.
    Port(u16, std::collections::VecDeque<usize>),
    /// A connection on simulated time.
    End(loopback::End),
    Child(Box<proc::Child>),
    Closed,
}

/// Whether the code that runs now is part of a contract.
#[derive(Clone, Copy, PartialEq)]
enum Contracts {
    Checked,
    /// A clause itself, where sums are done in 128 bits.
    Clause,
    /// What a clause calls, however deep. Contracts rest there, so one may mention its own function.
    Resting,
}

/// The block that a `yield` runs, in the function that called this one.
struct Resume {
    base: usize,
    contracts: Contracts,
    binds: *const [usize],
    /// `None` in a trial, where nobody waits for the place.
    body: Option<*const Block>,
    /// A loop comes back for more, and a `with` ends however its block did.
    loops: bool,
    left: Option<Run<Value>>,
}

/// What an isolate may do, and what goes with it. While its task waits, `most` and `frames` say how much more than others
/// hold.
struct Isolate {
    most: isize,
    frames: usize,
    due: i128,
    /// For so long it may go on, and where its work `waits`, for so long without doing that.
    within: i128,
    waits: bool,
    /// What was opened in it or taken along, by its place in `Interp::open`. Some may be closed again.
    open: Vec<usize>,
}

impl Isolate {
    /// Others hold what they like meanwhile. `frames` is what the task has open now.
    fn stands(&mut self, frames: usize) {
        (self.most, self.frames) = (self.most.saturating_sub(held()), frames - self.frames);
    }

    fn goes_on(&mut self, frames: usize) {
        (self.most, self.frames) = (self.most.saturating_add(held()), frames - self.frames);
    }
}

pub struct Interp<'a> {
    w: &'a World,
    p: &'a Program,
    slots: Stack,
    base: usize,
    calls: Vec<&'a str>,
    /// Where the frame of each running generic function starts, and what its type parameters stand for.
    types: Vec<(usize, HashMap<String, Ty>)>,
    /// Who waits for a `yield`, innermost last.
    resumes: Vec<Resume>,
    /// What `slice.lift` took out: of which list, the place that is free now, and the element.
    lifted: Vec<(Place, usize, Value)>,
    olds: HashMap<*const Ex, Value>,
    consts: HashMap<&'a str, Value>,
    contracts: Contracts,
    steps_left: Cell<u64>,
    /// How much this thread may hold while the program is only checked.
    whole: isize,
    /// Those that the task is in, innermost last.
    isolates: Vec<Isolate>,
    /// How much this thread may hold now, and what it means if that is over.
    most: isize,
    full: Cause,
    /// When the first isolate has to end, and what it means if that is over. The clock is not asked at every step.
    due: (i128, Cause),
    looks: Cell<u32>,
    /// How many steps the last isolate had before it was cut off, and how many this one has. See `WAVE_CUT` in alloc.h.
    cut: (u64, Cell<u64>),
    /// What the frames of all calls that run hold by their types, and what one of each function does.
    frames: usize,
    frame_sizes: Table<*const Func, Vec<(Vec<Ty>, usize)>>,
    sizes: Sizes<'a>,
    files: Files,
    open: Vec<Open>,
    /// Where secret numbers come from on simulated time. Otherwise the system has them.
    secrets: Option<rand::Numbers>,
    /// The variables of the environment that a `test` has made up.
    variables: HashMap<String, String>,
    /// The date where simulated time began, in nanoseconds since 1970.
    began: i128,
    /// The programs that it has.
    roles: Vec<proc::Role>,
    tasks: Tasks<'a>,
    /// What each `atomic` and each `mutex` holds: what can change through a read reference.
    atomics: Vec<Value>,
    /// Whether the program uses tasks or channels. Then it matters when a value ends, and not only that it does.
    shares: bool,
    /// Why the first of what was printed did not arrive.
    lost: Option<std::io::Error>,
    /// Whether it came to a call of C, which it cannot make.
    pub needs_c: bool,
    /// Of the example or test that runs, when others run beside it.
    turn: Option<Turn>,
}

/// The numbers of what is open in `v`, and not only lent to it.
fn opened(v: &Value) -> Vec<usize> {
    match v {
        Value::File(i) => vec![*i],
        Value::Struct(_, vs) | Value::Closure(_, _, vs) => vs.iter().flat_map(opened).collect(),
        _ => vec![],
    }
}

const NO_VALUE: &str = "internal error: a byte of a text was asked for as a value";
/// Enough for any example, and a stop for one that never ends.
const CHECK_STEPS: u64 = 50_000_000;
/// What one of them counts for in an isolate, in nanoseconds: about what it takes when the program is run.
const STEP: i128 = 50;
const LOOK_EVERY: u32 = 256;
/// The same for memory, in MiB. `check` runs code that nobody asked it to, with inputs that nobody chose.
const CHECK_MEMORY: isize = 512;
/// What the frames may hold, as in a compiled program, where it is `WAVE_STACK`. Values are larger here.
const FRAMES: usize = 1 << 30;

impl<'a> Interp<'a> {
    pub fn new(w: &'a World, p: &'a Program, files: Files) -> Interp<'a> {
        let (steps_left, whole) = if matches!(files, Files::Real) { (u64::MAX, isize::MAX) } else { (CHECK_STEPS, held() + (memory() << 20)) };
        Interp { steps_left: steps_left.into(), whole, most: whole, files, tasks: Tasks::new(), turn: Turn::mine(), ..Interp::hollow(w, p) }
    }

    /// What is left in a thread that gave the interpreter away.
    fn hollow(w: &'a World, p: &'a Program) -> Interp<'a> {
        Interp { w, p, slots: Stack::default(), base: 0, calls: vec![], types: vec![], resumes: vec![], lifted: vec![], olds: HashMap::new(), consts: HashMap::new(), contracts: Contracts::Checked, steps_left: 0.into(), whole: 0, isolates: vec![], most: 0, full: Cause::Machine, due: (i128::MAX, Cause::Machine), looks: 0.into(), cut: (0, 0.into()), frames: 0, frame_sizes: Table::default(), sizes: Sizes::of_values(w, size_of::<Value>()), files: Files::Real, open: vec![], secrets: None, variables: HashMap::new(), began: 0, roles: vec![], tasks: Tasks::default(), atomics: vec![], shares: p.tasks, lost: None, needs_c: false, turn: None }
    }

    /// One that the checker saw.
    fn fun(&self, module: &str, name: &str) -> &'a Func {
        self.p.find(module, name).expect("internal error: a function that is not there was called")
    }

    /// Runs `main` and returns the exit code.
    pub fn main(&mut self, args: Vec<String>) -> Result<u8, Box<Trap>> {
        let f = self.fun("", "main");
        let args = match f.sig.params.len() {
            0 => vec![],
            _ => vec![Value::List(args.into_iter().map(Value::Str).collect())],
        };
        match self.enter(f, vec![], args) {
            Ok(Ok(Value::Int(n, _))) => Ok(n as u8),
            Ok(Ok(_)) => Ok(0),
            Ok(Err(_)) => unreachable!("main does not fail"),
            Err(Leave::Trap(t)) => {
                self.stop(&t);
                Err(t)
            }
            Err(_) => unreachable!("a call ends its own exits"),
        }
    }

    /// What `main` gave is the exit code, unless something that was printed got lost and it does not know.
    pub fn over(&mut self, path: &str, code: u8) -> u8 {
        self.printed(std::io::Write::flush(&mut std::io::stdout()));
        let Some(why) = &self.lost else { return code };
        let why = why.to_string();
        eprintln!("{path}: not all that was printed has arrived: {}", why.split(" (os error").next().unwrap());
        if code == 0 { crate::LOST } else { code }
    }

    /// That nobody reads it any more is not this program's mistake. The library of Rust says nothing if there is no output.
    fn printed(&mut self, done: std::io::Result<()>) {
        if self.lost.is_none() {
            self.lost = done.err().filter(|e| e.kind() != std::io::ErrorKind::BrokenPipe);
        }
    }

    /// Runs a block or an expression that has locals of its own, outside any function.
    pub fn alone(&mut self, locals: usize, name: &'a str, run: impl FnOnce(&mut Self) -> Result<Value, Option<Box<Trap>>>) -> Result<Value, Option<Box<Trap>>> {
        self.slots = Stack::new(vec![None; locals]);
        self.base = 0;
        self.calls = vec![name];
        self.frames = 0;
        self.types.clear();
        let out = run(self);
        if let Err(Some(trap)) = &out {
            self.stop(trap);
        }
        out
    }

    pub fn test(&mut self, body: &Block) -> Result<Value, Option<Box<Trap>>> {
        self.block(body).map_err(trap_only)
    }

    /// Evaluates an example. `None` as an error means it left some other way.
    pub fn example(&mut self, e: &Ex) -> Result<Value, Option<Box<Trap>>> {
        self.contracts = Contracts::Checked;
        self.eval(e).map_err(trap_only)
    }

    /// Whether a condition holds. When a comparison does not, also what its sides were, so nothing has to run twice.
    fn judged(&mut self, e: &Ex) -> Run<(bool, String)> {
        let ExKind::Binary(op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), a, b) = &e.kind else {
            return Ok((self.truth(e)?, String::new()));
        };
        let a = self.eval(a)?;
        let b = self.eval(b)?;
        let holds = self.binary(*op, &a, &b, e.at)? == Value::Bool(true);
        if holds {
            return Ok((true, String::new()));
        }
        let (a, b) = (self.show(&a), self.show(&b));
        // Two sides that look alike, one with a line end where the other has `\n`, are told with both written out.
        let flat = |s: &str| s.replace('\n', "\\n");
        let alike = a != b && flat(&a) == flat(&b);
        let told = |s: String| if alike { flat(&s.replace('\\', "\\\\")) } else { s };
        Ok((false, format!(": the sides are {} and {}", told(a), told(b)).replace('\0', "\\0")))
    }

    /// The same for an example, which has no effects and so may run again.
    pub fn sides(&mut self, e: &Ex) -> String {
        self.judged(e).map_or(String::new(), |j| j.1)
    }

    fn trap<T>(&self, at: Span, message: String) -> Run<T> {
        let calls = self.calls.iter().rev().take(16).map(|c| c.to_string()).collect();
        Err(Leave::Trap(Box::new(Trap { at, message, calls, cause: Cause::Program, clause: None })))
    }

    fn exhausted<T>(&self, cause: Cause, at: Span, message: String) -> Run<T> {
        self.trap(at, message).map_err(|l| match l {
            Leave::Trap(t) => Leave::Trap(Box::new(Trap { cause, ..*t })),
            other => other,
        })
    }

    /// Counts work. Building something big counts for its size.
    fn spend(&mut self, steps: usize, at: Span) -> Run<()> {
        self.pay(steps);
        self.room(0, at)?;
        if cfg!(debug_assertions) && !self.isolates.is_empty() && self.cut.1.get() > 0 {
            self.cut.1.set(self.cut.1.get() - 1);
            if self.cut.1.get() == 0 {
                return self.trap(at, "cut off".into());
            }
        }
        self.looks.set(self.looks.get().wrapping_add(1));
        if !self.isolates.is_empty() && self.looks.get().is_multiple_of(LOOK_EVERY) && self.moment() >= self.due.0 {
            let waits = matches!(self.due.1, Cause::Late(number) if self.isolates[number - 1].waits);
            let what = if waits { "the isolate went on for longer than it was given without waiting" } else { "the isolate took longer than it was given" };
            return self.exhausted(self.due.1, at, what.into());
        }
        if self.steps_left.get() == 0 { self.exhausted(Cause::Machine, at, "still running after all the steps it was given".into()) } else { Ok(()) }
    }

    /// The time as isolates see it, which is real wherever the program really runs. In a check it only goes on in sleep, so
    /// there each step takes a little.
    fn moment(&self) -> i128 {
        static FROM: LazyLock<Instant> = LazyLock::new(Instant::now);
        if matches!(self.files, Files::Real) { FROM.elapsed().as_nanos() as i128 } else { self.now() - i128::from(self.steps_left.get()) * STEP }
    }

    /// Asks for `bytes` more, before something takes them at once.
    fn room(&self, bytes: usize, at: Span) -> Run<()> {
        if held().saturating_add_unsigned(bytes) <= self.most {
            return Ok(());
        }
        if self.full != Cause::Machine {
            return self.exhausted(self.full, at, "out of memory: the isolate has no more than it was given".into());
        }
        let most = memory();
        self.exhausted(Cause::Machine, at, format!("out of memory: this holds more than {most} MiB, and `WAVE_MEMORY={}` would allow more", 2 * most))
    }

    /// For work that grows with a value, where it is done. If nothing is left after it, the next expression stops.
    fn pay(&self, steps: usize) {
        self.steps_left.set(self.steps_left.get().saturating_sub(steps as u64));
    }

    // ---- places

    /// What is there, with text and lists seen as such however they are stored.
    fn look(&self, p: &Place) -> Look<'_> {
        self.look_for(p).expect(NO_VALUE)
    }

    /// The same, or `None` for a byte of a text.
    fn look_for(&self, p: &Place) -> Option<Look<'_>> {
        match self.there(p)? {
            Look::Value(Value::Ref(p)) => self.look_for(p),
            Look::Value(v) => Some(plain(v)),
            other => Some(other),
        }
    }

    fn follow(&self, p: &Place) -> Look<'_> {
        self.there(p).expect(NO_VALUE)
    }

    /// What is at the end of a path, unless that is a byte of a text, which is stored as no value of its own.
    fn there(&self, p: &Place) -> Option<Look<'_>> {
        let mut now = match &self.slots[p.slot] {
            Some(v @ Value::Embedded(_)) => plain(v),
            Some(v) => Look::Value(v),
            None => panic!("internal error: slot {} was moved, and the checker let it be read", p.slot),
        };
        for s in &p.steps {
            now = match (now, *s) {
                (Look::Value(Value::Struct(_, vs) | Value::Variant(_, _, vs)), Step::Part(i)) => Look::Value(&vs[i]),
                (Look::Value(Value::OneOf(_, v)), Step::Part(0)) => Look::Value(v),
                (Look::Value(Value::List(vs) | Value::Buf(vs, _)), Step::Element(i)) => Look::Value(&vs[i]),
                (Look::List(vs), Step::Element(i)) => Look::Value(&vs[i]),
                (Look::Value(Value::Pool(vs)), Step::Element(i)) => Look::Value(vs[i].1.as_ref().expect("internal error: a stale element was read")),
                (Look::Value(Value::List(vs) | Value::Buf(vs, _)), Step::Slice(a, b)) => Look::List(&vs[a..b]),
                (Look::List(vs), Step::Slice(a, b)) => Look::List(&vs[a..b]),
                (Look::Value(Value::Str(s)), Step::Slice(a, b)) => Look::Text(&s[a..b]),
                (Look::Text(s), Step::Slice(a, b)) => Look::Text(&s[a..b]),
                (Look::Value(Value::Str(s)), Step::Bytes) => Look::Bytes(s.as_bytes()),
                (Look::Text(s), Step::Bytes) => Look::Bytes(s.as_bytes()),
                (Look::Bytes(s), Step::Slice(a, b)) => Look::Bytes(&s[a..b]),
                (Look::Value(Value::Map(m)), Step::Key(i)) => Look::Value(&m.entries[i].as_ref().unwrap().0),
                (Look::Value(Value::Map(m)), Step::Entry(i)) => Look::Value(&m.entries[i].as_ref().unwrap().1),
                (Look::Value(Value::Str(_)) | Look::Text(_) | Look::Bytes(_), Step::Element(_)) => return None,
                _ => panic!("internal error: a path that does not fit its value"),
            };
            // A table of texts may hold one.
            if let Look::Value(v @ Value::Embedded(_)) = now {
                now = plain(v);
            }
        }
        Some(now)
    }

    /// Follows a reference kept in a local, so that every path starts at the owner.
    fn direct(&self, slot: usize) -> Place {
        match &self.slots[slot] {
            Some(Value::Ref(p)) => p.clone(),
            _ => Place { slot, steps: vec![] },
        }
    }

    fn at_mut(&mut self, p: &Place) -> &mut Value {
        let mut now = self.slots[p.slot].as_mut().expect("internal error: a moved value was changed");
        let mut shift = 0;
        for s in &p.steps {
            now = match (now, *s) {
                (v, Step::Slice(a, _)) => {
                    shift += a;
                    v
                }
                (Value::Struct(_, vs) | Value::Variant(_, _, vs), Step::Part(i)) => &mut vs[i],
                (Value::OneOf(_, v), Step::Part(0)) => v,
                (Value::List(vs) | Value::Buf(vs, _), Step::Element(i)) => &mut vs[std::mem::take(&mut shift) + i],
                (Value::Pool(vs), Step::Element(i)) => vs[i].1.as_mut().expect("internal error: a stale element was changed"),
                (Value::Map(m), Step::Entry(i)) => &mut m.entries[i].as_mut().unwrap().1,
                _ => panic!("internal error: a path that does not fit its value"),
            };
        }
        now
    }

    /// The list behind a `mut` slice, as the whole list and the part that is lent.
    fn list_mut(&mut self, p: &Place) -> &mut [Value] {
        let (mut from, mut to) = (0, usize::MAX);
        let slices = p.steps.iter().rev().take_while(|s| matches!(s, Step::Slice(..))).count();
        let (path, tail) = p.steps.split_at(p.steps.len() - slices);
        for s in tail {
            if let Step::Slice(a, b) = s {
                to = from + b;
                from += a;
            }
        }
        match self.at_mut(&Place { slot: p.slot, steps: path.to_vec() }) {
            Value::List(v) | Value::Buf(v, _) => {
                let to = to.min(v.len());
                &mut v[from..to]
            }
            _ => panic!("internal error: not a list"),
        }
    }

    /// Follows references and copies what is there.
    fn own(&self, v: Value) -> Value {
        match v {
            Value::Ref(p) => match self.follow(&p) {
                Look::Value(Value::Ref(p)) => self.own(Value::Ref(p.clone())),
                Look::Value(v) => {
                    self.pay(weight(v));
                    v.clone()
                }
                Look::Text(s) => {
                    self.pay(s.len() / BYTES);
                    Value::Str(s.into())
                }
                Look::Bytes(s) => {
                    self.pay(s.len());
                    Value::List(byte_values(s))
                }
                Look::List(vs) => {
                    self.pay(weights(vs));
                    Value::List(vs.to_vec())
                }
            },
            v => v,
        }
    }

    /// What `v` is or refers to, without a copy.
    fn seen<'v>(&'v self, v: &'v Value) -> Look<'v> {
        match v {
            Value::Ref(p) => match self.follow(p) {
                Look::Value(v @ Value::Ref(_)) => self.seen(v),
                other => other,
            },
            v @ Value::Embedded(_) => plain(v),
            v => Look::Value(v),
        }
    }

    fn keep(&mut self, v: Value) -> Place {
        match v {
            Value::Ref(p) => p,
            v => {
                self.slots.push(Some(v));
                Place { slot: self.slots.len() - 1, steps: vec![] }
            }
        }
    }

    pub fn is_place(e: &Ex) -> bool {
        match &e.kind {
            ExKind::Local(_) => true,
            ExKind::Field(b, _) | ExKind::Index(b, _) => Self::is_place(b),
            _ => false,
        }
    }

    /// The value operands inside a place, in order. They are evaluated before the place itself is looked at.
    fn keys(&mut self, e: &Ex, out: &mut Vec<Value>) -> Run<()> {
        match &e.kind {
            ExKind::Field(b, _) => self.keys(b, out),
            ExKind::Index(b, k) => {
                self.keys(b, out)?;
                let k = self.eval(k)?;
                out.push(self.own(k));
                Ok(())
            }
            ExKind::Local(_) => Ok(()),
            _ => {
                let v = self.eval(e)?;
                out.push(v);
                Ok(())
            }
        }
    }

    fn resolve(&mut self, e: &Ex, keys: &mut std::vec::IntoIter<Value>) -> Run<Place> {
        match &e.kind {
            ExKind::Local(i) => Ok(self.direct(self.base + i)),
            ExKind::Field(b, i) => Ok(self.resolve(b, keys)?.then(Step::Part(*i))),
            ExKind::Index(b, _) => {
                let base = self.resolve(b, keys)?;
                let key = keys.next().unwrap();
                match self.element(&base, &key, e.at)? {
                    Some(step) => Ok(base.then(step)),
                    None => self.trap(e.at, "this handle is stale: its element was removed".into()),
                }
            }
            _ => {
                let v = keys.next().unwrap();
                Ok(self.keep(v))
            }
        }
    }

    /// The step to one element, or `None` for a stale handle.
    fn element(&self, base: &Place, key: &Value, at: Span) -> Run<Option<Step>> {
        let len = match self.look(base) {
            Look::List(v) => v.len(),
            Look::Text(s) => s.len(),
            Look::Bytes(s) => s.len(),
            Look::Value(Value::Pool(slots)) => {
                let Value::Handle(i, generation) = key else { panic!("internal error: a pool without a handle") };
                return Ok(slots.get(*i).filter(|s| s.0 == *generation && s.1.is_some()).map(|_| Step::Element(*i)));
            }
            Look::Value(_) => panic!("internal error: this has no elements"),
        };
        match *key {
            Value::Int(i, _) if i >= 0 && (i as usize) < len => Ok(Some(Step::Element(i as usize))),
            Value::Id(i) if i < len => Ok(Some(Step::Element(i))),
            Value::Int(i, _) => self.trap(at, format!("index {i} is outside a length of {len}")),
            Value::Id(i) => self.trap(at, format!("id {i} is outside a store of {len}")),
            Value::Range(a, b, _) => {
                let b = if b == THE_END { len as i128 } else { b };
                if !(0 <= a && a <= b && b as usize <= len) {
                    return self.trap(at, format!("{a}..{b} is outside a length of {len}"));
                }
                let cuts = |i: i128| matches!(self.look(base), Look::Text(s) if !s.is_char_boundary(i as usize));
                if cuts(a) || cuts(b) {
                    return self.trap(at, format!("{a}..{b} cuts a character in half"));
                }
                Ok(Some(Step::Slice(a as usize, b as usize)))
            }
            _ => panic!("internal error: not an index"),
        }
    }

    /// Evaluates `e` to a place, giving a value without a name a slot of its own.
    fn lent(&mut self, e: &Ex) -> Run<Place> {
        // `resolve` gives a nameless value at the bottom, as in `"ab"[1]`, a slot of its own.
        if matches!(e.kind, ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..)) {
            let mut keys = vec![];
            self.keys(e, &mut keys)?;
            return self.resolve(e, &mut keys.into_iter());
        }
        let v = self.reach(e)?;
        Ok(self.keep(v))
    }

    /// What is in a variable or in fields of one, without a path to it. Most of what runs only looks at a number there.
    fn glance(&self, e: &Ex) -> Option<Look<'_>> {
        let v = match &e.kind {
            ExKind::Local(i) => self.slots[self.base + i].as_ref()?,
            ExKind::Field(b, i) => match self.glance(b)? {
                Look::Value(Value::Struct(_, vs) | Value::Variant(_, _, vs)) => &vs[*i],
                Look::Value(_) | Look::Text(_) | Look::Bytes(_) | Look::List(_) => return None,
            },
            _ => return None,
        };
        if let Value::Ref(p) = v { self.look_for(p) } else { Some(plain(v)) }
    }

    /// The same for a number in a list or text, if it has an element there.
    fn glance_at(&self, base: &Ex, key: &Value) -> Option<Value> {
        let Value::Int(i, _) = *key else { return None };
        let i = usize::try_from(i).ok()?;
        match self.glance(base)? {
            Look::Text(s) => s.as_bytes().get(i).map(|b| byte_value(*b)),
            Look::Bytes(s) => s.get(i).map(|b| byte_value(*b)),
            Look::List(vs) => small(Look::Value(vs.get(i)?)),
            Look::Value(_) => None,
        }
    }

    fn read(&self, p: Place, ty: &Ty) -> Value {
        let Some(there) = self.look_for(&p) else {
            let Some((Step::Element(i), before)) = p.steps.split_last() else { unreachable!("a byte is an element") };
            return byte_value(match self.look(&Place { slot: p.slot, steps: before.to_vec() }) {
                Look::Text(s) => s.as_bytes()[*i],
                Look::Bytes(s) => s[*i],
                Look::Value(_) | Look::List(_) => unreachable!("bytes are in a text"),
            });
        };
        match there {
            Look::Value(v @ (Value::Struct(..) | Value::Variant(..) | Value::OneOf(..))) if self.w.class(ty) == Class::Copy => v.clone(),
            Look::Value(Value::Struct(..) | Value::Variant(..) | Value::OneOf(..) | Value::Map(_) | Value::Pool(_) | Value::End(_)) => Value::Ref(p),
            Look::Text(_) | Look::Bytes(_) | Look::List(_) => Value::Ref(p),
            Look::Value(v) => v.clone(),
        }
    }

    // ---- expressions

    /// A small value that a call lends is read at once, before anything can change it.
    fn eval(&mut self, e: &Ex) -> Run<Value> {
        let v = self.reach(e)?;
        let read = matches!(v, Value::Ref(_)) && matches!(e.kind, ExKind::Call { .. } | ExKind::Try(_) | ExKind::CatchBlock(..)) && self.w.class(&e.ty) == Class::Copy;
        Ok(if read { self.own(v) } else { v })
    }

    /// The value that a block ends with or that `return` takes away. A copy is made here, as in the C: what is deferred,
    /// and what an `access fn` does afterwards, comes too late to change it.
    fn leaving(&mut self, e: &Ex) -> Run<Value> {
        let v = self.eval(e)?;
        let copied = self.w.class(&e.ty) == Class::Copy && e.lends(self.w).is_none() && !matches!(e.kind, ExKind::MutRef(_));
        Ok(if copied { self.own(v) } else { v })
    }

    /// Like `eval`, and keeps what a call lends as a reference.
    fn reach(&mut self, e: &Ex) -> Run<Value> {
        self.spend(1, e.at)?;
        Ok(match &e.kind {
            ExKind::Bad => unreachable!("only checked programs run"),
            ExKind::Int(n) => Value::Int(*n, kind_of(&e.ty)),
            ExKind::Float(x) => float(*x, e.ty.is("f32")),
            ExKind::Bool(b) => Value::Bool(*b),
            ExKind::Str(s) => Value::Str(s.clone()),
            ExKind::File(held) => Value::Embedded(held.clone()),
            ExKind::Join(parts) => {
                let mut out = String::new();
                for p in parts {
                    let v = self.eval(p)?;
                    let text = self.spelled(v, &p.ty, p.at)?;
                    out.push_str(&text);
                    self.spend(out.len(), e.at)?;
                }
                Value::Str(out)
            }
            ExKind::Index(b, k) if self.glance(b).is_some() => {
                let k = self.eval(k)?;
                let k = self.own(k);
                match self.glance_at(b, &k) {
                    Some(v) => v,
                    None => {
                        let p = self.resolve(e, &mut vec![k].into_iter())?;
                        self.read(p, &e.ty)
                    }
                }
            }
            ExKind::Local(_) | ExKind::Field(..) | ExKind::Index(..) => match self.glance(e).and_then(small) {
                Some(v) => v,
                None => {
                    let p = self.lent(e)?;
                    self.read(p, &e.ty)
                }
            },
            ExKind::Const(name) => self.constant(name)?,
            ExKind::FnName(n) => Value::Fn(n.clone()),
            // Far beyond any length, until the slice that it stands in knows its own.
            ExKind::End => Value::Int(THE_END, 0),
            ExKind::Range(a, b) => match (self.number(a)?, self.number(b)?) {
                (Value::Int(a, k), Value::Int(b, _)) => Value::Range(a, b, k),
                _ => unreachable!("a range has whole ends"),
            },
            ExKind::Call { callee, args, .. } => match self.call(callee, args, e)? {
                Ok(v) => v,
                // Only an unmarked call in a contract could get here, and those cannot fail.
                Err(_) => unreachable!("a failing call is marked"),
            },
            ExKind::Try(call) => match self.failing(call)? {
                Ok(v) => v,
                Err(error) => return Err(Leave::Fail(error)),
            },
            ExKind::CatchResult(call) => match self.failing(call)? {
                Ok(v) => Value::Variant("result".into(), 0, vec![self.own(v)]),
                Err(error) => Value::Variant("result".into(), 1, vec![self.caught(error, call)]),
            },
            ExKind::CatchBlock(call, name, body) => match self.failing(call)? {
                Ok(v) => v,
                Err(error) => {
                    self.slots[self.base + name] = Some(self.caught(error, call));
                    let out = self.block(body);
                    self.gone([name], out)?
                }
            },
            ExKind::Quant { all, bind, range, body } => {
                let Value::Range(a, b, k) = self.eval(range)? else { unreachable!() };
                for i in a..b {
                    self.slots[self.base + bind] = Some(Value::Int(i, k));
                    // The first one that decides ends it.
                    if matches!(self.block(body)?, Value::Bool(found) if found != *all) {
                        return Ok(Value::Bool(!*all));
                    }
                }
                Value::Bool(*all)
            }
            ExKind::Struct(parts) => {
                let Ty::Named(n, _) = &e.ty else { unreachable!() };
                Value::Struct(n.as_str().into(), self.owned(parts)?)
            }
            ExKind::Variant(i, parts) => {
                let Ty::Named(n, _) = &e.ty else { unreachable!() };
                Value::Variant(n.as_str().into(), *i as u32, self.owned(parts)?)
            }
            ExKind::Array(parts) => Value::List(self.owned(parts)?),
            ExKind::SomeRef(p) | ExKind::MutRef(p) => Value::Ref(self.lent(p)?),
            ExKind::NoRef => Value::Nothing,
            ExKind::Neg(a) => match self.number(a)? {
                Value::Int(n, k) => self.fit(-n, k, e.at, || format!("-({n})"))?,
                Value::Float(x, k) => Value::Float(-x, k),
                _ => unreachable!(),
            },
            ExKind::Not(a) => Value::Bool(!self.truth(a)?),
            ExKind::BitNot(a) => match self.number(a)? {
                Value::Int(n, k) => Value::Int(wrap(!n, k), k),
                Value::Bool(b) => Value::Bool(!b),
                _ => unreachable!(),
            },
            ExKind::Binary(BinOp::And, a, b) => Value::Bool(self.truth(a)? && self.truth(b)?),
            ExKind::Binary(BinOp::Or, a, b) => Value::Bool(self.truth(a)? || self.truth(b)?),
            ExKind::Binary(op, a, b) => {
                let a = self.eval(a)?;
                let b = self.eval(b)?;
                self.binary(*op, &a, &b, e.at)?
            }
            ExKind::Convert(a) => {
                match (self.number(a)?, int_range(&e.ty)) {
                    (Value::Int(n, _), Some(_)) => {
                        let k = kind_of(&e.ty);
                        let (_, lo, hi) = INTS[k];
                        if n < lo || n > hi {
                            return self.trap(e.at, format!("{n} does not fit in `{}`", e.ty));
                        }
                        Value::Int(n, k)
                    }
                    (Value::Int(n, _), None) => float(n as f64, e.ty.is("f32")),
                    (Value::Float(x, _), Some((lo, hi))) => {
                        if x.fract() != 0.0 || !x.is_finite() || (x as i128) < lo || (x as i128) > hi {
                            return self.trap(e.at, format!("{x} is not a whole number that fits in `{}`; use `floor` or `round` first", e.ty));
                        }
                        Value::Int(x as i128, kind_of(&e.ty))
                    }
                    (Value::Float(x, _), None) => float(x, e.ty.is("f32")),
                    _ => unreachable!(),
                }
            }
            ExKind::Truncate(a) => match self.number(a)? {
                Value::Int(n, _) => Value::Int(wrap(n, kind_of(&e.ty)), kind_of(&e.ty)),
                _ => unreachable!(),
            },
            // A box is where a value lives, not another value.
            ExKind::Box(a) | ExKind::Dyn(a) => {
                let v = self.eval(a)?;
                self.own(v)
            }
            ExKind::Copy(a) => {
                let v = self.eval(a)?;
                match self.own(v) {
                    // What is copied may be changed.
                    Value::Embedded(Embedded::Text(s)) => Value::Str(s.to_string()),
                    Value::Embedded(Embedded::Bytes(b)) => Value::List(byte_values(&b)),
                    v => v,
                }
            }
            ExKind::Move(a) => match &a.kind {
                ExKind::Local(i) => {
                    let v = self.slots[self.base + i].take().expect("internal error: moved twice");
                    self.own(v)
                }
                _ => unreachable!("only a local is moved"),
            },
            ExKind::Old(a) => self.olds.get(&(&**a as *const Ex)).cloned().expect("kept on entry"),
            ExKind::Block(b) => self.block(b)?,
            ExKind::If(c, then, other) => {
                let (arm, out) = if self.truth(c)? { (0, self.block(then)?) } else { (1, other.as_ref().map_or(Ok(Value::Unit), |o| self.eval(o))?) };
                self.let_go(e, arm)?;
                out
            }
            ExKind::With { binds, value, body, other } if let ExKind::Lock(all) = &value.kind => {
                let (arm, out) = match self.locked(all, binds, body)? {
                    Some(v) => (0, v),
                    None => (1, self.block(other.as_ref().expect("two may be one, so there is an `else`"))?),
                };
                self.let_go(e, arm)?;
                out
            }
            ExKind::Lock(_) => unreachable!("only `with` has it"),
            ExKind::With { binds, value, body, other } if value.opens().is_some() => {
                let (arm, out) = match self.open(value, binds, body, false)? {
                    Some(v) => (0, v),
                    None => (1, self.block(other.as_ref().expect("absent without `else`"))?),
                };
                self.let_go(e, arm)?;
                out
            }
            ExKind::With { binds, value, body, other } => {
                let lent = self.opened(value, other.is_some())?;
                let (arm, out) = match lent {
                    Some(places) => {
                        for (b, p) in binds.iter().zip(places) {
                            self.slots[self.base + b] = Some(Value::Ref(p));
                        }
                        (0, self.block(body)?)
                    }
                    None => (1, self.block(other.as_ref().expect("absent without `else`"))?),
                };
                self.let_go(e, arm)?;
                out
            }
            ExKind::Match { mode, value, arms } => {
                let p = if *mode == Mode::Mut {
                    self.lent(value)?
                } else {
                    let v = self.eval(value)?;
                    self.keep(v)
                };
                let hit = arms.iter().enumerate().find_map(|(i, a)| a.patterns.iter().find(|q| self.matches(q, &p)).map(|q| (i, q, &a.body)));
                let (arm, pattern, body) = hit.expect("internal error: no arm matches");
                self.bind(pattern, &p, *mode);
                let out = self.eval(body);
                let mut names = Vec::new();
                if self.shares {
                    pattern.names(&mut names);
                }
                let out = self.gone(names, out)?;
                self.let_go(e, arm)?;
                out
            }
            ExKind::Nursery { .. } => match self.failing(e)? {
                Ok(v) => v,
                Err(_) => unreachable!("a nursery that fails is marked"),
            },
            ExKind::Spawn { nursery, task, wait, times } => {
                for _ in 0..*times {
                    self.spawn(*nursery, task, *wait != crate::ast::Wait::No, e.at)?;
                }
                Value::Unit
            }
            ExKind::Closure { captures, .. } => {
                let moved = captures.iter().filter(|c| c.0 == Mode::Move).map(|(_, i)| self.slots[self.base + i].take().expect("internal error: moved twice"));
                Value::Closure(self.base, e, moved.collect())
            }
            ExKind::Return(v) => {
                let v = match v {
                    Some(v) => self.leaving(v)?,
                    None => Value::Unit,
                };
                return Err(Leave::Return(v));
            }
            ExKind::Fail(x) => {
                let v = self.eval(x)?;
                let v = self.own(v);
                return Err(Leave::Fail(self.thrown(v, &x.ty)));
            }
            ExKind::Break => return Err(Leave::Break),
            ExKind::Continue => return Err(Leave::Continue),
        })
    }

    /// An error of type `ty` as it goes up to who catches it, where it may be one of several.
    fn thrown(&self, v: Value, ty: &Ty) -> Value {
        match (&v, self.real(ty)) {
            (Value::OneOf(..), _) => v,
            (Value::Struct(n, _) | Value::Variant(n, ..), Ty::Named(name, _)) if name == "one_of" || **n == *name => v,
            (_, Ty::Named(name, _)) => Value::OneOf(name.into(), Box::new(v)),
            (_, Ty::Param(_) | Ty::Fn(_) | Ty::Int(_) | Ty::Never) => v,
        }
    }

    /// The same where `call` is what failed and somebody handles it. Where only one type can be there, its name is of no use.
    fn caught(&self, error: Value, call: &Ex) -> Value {
        let (ExKind::Call { fails, .. } | ExKind::Nursery { fails, .. }) = &call.kind else { unreachable!("`catch` marks a call or a nursery") };
        let several = |all: &[Ty]| all.iter().any(|t| t.is("one_of") || *t != all[0]);
        match error {
            Value::OneOf(_, v) if !several(&fails.iter().map(|t| self.real(t)).filter(|t| *t != Ty::Never).collect::<Vec<_>>()) => *v,
            error => error,
        }
    }

    fn owned(&mut self, parts: &[Ex]) -> Run<Vec<Value>> {
        parts.iter().map(|p| self.stored(p)).collect()
    }

    /// Only arithmetic in a clause has 128 bits. A number that is stored or passed on has to fit its type.
    fn stored(&mut self, e: &Ex) -> Run<Value> {
        let v = self.eval(e)?;
        let v = self.own(v);
        self.fits(&v, e.at)?;
        Ok(v)
    }

    fn fits(&self, v: &Value, at: Span) -> Run<()> {
        match v {
            Value::Int(n, k) if *n < INTS[*k].1 || *n > INTS[*k].2 => self.trap(at, format!("{n} does not fit in `{}`", INTS[*k].0)),
            _ => Ok(()),
        }
    }

    /// A small value, even when a call lent it.
    fn number(&mut self, e: &Ex) -> Run<Value> {
        let v = self.eval(e)?;
        Ok(self.own(v))
    }

    fn truth(&mut self, e: &Ex) -> Run<bool> {
        let v = self.eval(e)?;
        match self.own(v) {
            Value::Bool(b) => Ok(b),
            _ => unreachable!("a condition is a bool"),
        }
    }

    /// What a constant is, for the backend.
    pub fn known(&mut self, name: &str) -> Result<Value, Option<Box<Trap>>> {
        self.constant(name).map_err(trap_only)
    }

    fn constant(&mut self, name: &str) -> Run<Value> {
        if let Some(v) = self.consts.get(name) {
            return Ok(v.clone());
        }
        let (name, locals, e) = self.p.consts.iter().find(|c| c.0 == name).expect("a checked name");
        if self.calls.contains(&name.as_str()) {
            return self.trap(e.at, format!("`{name}` is defined by itself"));
        }
        // It is computed as `check` computes it, whoever reads it first: the value lies in the program, so the calls and
        // frames of the reader do not count. A constant that another one needs does count those of the other.
        let inside = self.calls.first().is_some_and(|c| self.p.consts.iter().any(|k| k.0 == *c));
        let reader = (!inside).then(|| (std::mem::take(&mut self.calls), std::mem::take(&mut self.frames)));
        self.calls.push(name);
        let outer = (self.base, self.slots.len(), std::mem::replace(&mut self.contracts, Contracts::Checked));
        self.base = self.slots.len();
        self.slots.resize(self.base + locals.len());
        let found = self.eval(e).map(|v| self.own(v));
        // Also after a trap: an isolate that it ends goes on with the calls of the reader.
        (self.base, self.contracts) = (outer.0, outer.2);
        self.slots.truncate(outer.1);
        self.calls.pop();
        if let Some(reader) = reader {
            (self.calls, self.frames) = reader;
        }
        let v = found?;
        self.consts.insert(name, v.clone());
        Ok(v)
    }

    /// Runs the block of a `lock`, or nothing when one mutex is there twice. No other hand takes a turn meanwhile, so nobody
    /// can want one of them.
    fn locked(&mut self, all: &[Ex], binds: &[usize], body: &Block) -> Run<Option<Value>> {
        let mut cells = Vec::new();
        for m in all {
            let v = self.eval(m)?;
            let Value::Atomic(cell) = self.own(v) else { unreachable!("a mutex") };
            if cells.contains(&cell) {
                return Ok(None);
            }
            cells.push(cell);
        }
        let mut lent = Vec::new();
        for (b, cell) in binds.iter().zip(&cells) {
            let v = std::mem::replace(&mut self.atomics[*cell], Value::Unit);
            let place = self.keep(v);
            self.slots[self.base + b] = Some(Value::Ref(place.clone()));
            lent.push(place);
        }
        self.tasks.locked += 1;
        let out = self.block(body);
        self.tasks.locked -= 1;
        for (cell, place) in cells.into_iter().zip(lent) {
            self.atomics[cell] = std::mem::replace(self.at_mut(&place), Value::Unit);
        }
        out.map(Some)
    }

    /// The places a `with` opens, or `None` when its `else` runs.
    fn opened(&mut self, e: &Ex, has_else: bool) -> Run<Option<Vec<Place>>> {
        if let (ExKind::Index(base, key), true) = (&e.kind, has_else) {
            let mut keys = vec![];
            self.keys(base, &mut keys)?;
            let key = self.eval(key)?;
            let base = self.resolve(base, &mut keys.into_iter())?;
            return Ok(self.element(&base, &key, e.at)?.map(|s| vec![base.then(s)]));
        }
        if Self::is_place(e) {
            return Ok(Some(vec![self.lent(e)?]));
        }
        match self.reach(e)? {
            Value::Nothing if has_else => Ok(None),
            Value::Nothing => self.trap(e.at, "`pair` was given the same element twice".into()),
            Value::Two(both) => Ok(Some(vec![both.0, both.1])),
            v => Ok(Some(vec![self.keep(v)])),
        }
    }

    /// Runs an `access fn` or an `iter fn` with `body` as what each `yield` runs. `None` means it lent nothing.
    fn open(&mut self, value: &Ex, binds: &[usize], body: &Block, loops: bool) -> Run<Option<Value>> {
        let (call, handler) = match &value.kind {
            ExKind::Try(call) => (&**call, None),
            ExKind::CatchBlock(call, name, handler) => (&**call, Some((name, handler))),
            _ => (value, None),
        };
        let ExKind::Call { callee, args, .. } = &call.kind else { unreachable!("`opens` found a call") };
        let resume = Resume { base: self.base, contracts: self.contracts, binds, body: Some(body), loops, left: None };
        let (out, resume) = self.call_open(callee, args, call, Some(resume))?;
        if let Some(left) = resume.and_then(|r| r.left) {
            return left.map(Some);
        }
        match (out, handler) {
            (Ok(Value::Nothing), _) => Ok(None),
            (Ok(_), _) => Ok(Some(Value::Unit)),
            (Err(error), None) => Err(Leave::Fail(error)),
            (Err(error), Some((name, handler))) => {
                self.slots[self.base + name] = Some(self.caught(error, call));
                self.block(handler).map(Some)
            }
        }
    }

    /// Runs the caller's block in the caller's frame, on top of this one, with `v` under the name it has there.
    fn lend(&mut self, v: Value) -> Run<()> {
        let mut resume = self.resumes.pop().expect("somebody waits for each `yield`");
        let here = (self.base, self.slots.len(), self.contracts);
        if let Some(body) = resume.body {
            // SAFETY: as in `apply`, both point into the program.
            let (body, binds) = unsafe { (&*body, &*resume.binds) };
            (self.base, self.contracts) = (resume.base, resume.contracts);
            binds.iter().for_each(|b| self.slots[self.base + b] = Some(v.clone()));
            // One clone fewer: a slot in a channel counts.
            drop(v);
            let out = self.block(body);
            let out = match self.gone(binds, out) {
                Ok(v) => Ok(self.out_of(v, here.0)),
                Err(Leave::Return(v)) => Err(Leave::Return(self.out_of(v, here.0))),
                out => out,
            };
            (self.base, self.contracts) = (here.0, here.2);
            match out {
                Err(Leave::Trap(t)) => return Err(Leave::Trap(t)),
                Ok(_) | Err(Leave::Continue) if resume.loops => {}
                out => resume.left = Some(out),
            }
        }
        self.slots.truncate(here.1);
        let ends = resume.loops && resume.left.is_some();
        self.resumes.push(resume);
        if ends { Err(Leave::Stop) } else { Ok(()) }
    }

    /// A reference to a literal in a frame that ends leaves as what it refers to.
    fn out_of(&self, v: Value, frame: usize) -> Value {
        match v {
            Value::Ref(p) if p.slot >= frame => self.own(Value::Ref(p)),
            // `words` gives a list of references.
            Value::List(vs) => Value::List(vs.into_iter().map(|v| self.out_of(v, frame)).collect()),
            v => v,
        }
    }

    fn matches(&self, pattern: &Pat, p: &Place) -> bool {
        match (pattern, self.look(p)) {
            (Pat::Any | Pat::Bind(_) | Pat::Copied(_), _) => true,
            (Pat::Int(n), Look::Value(Value::Int(m, _))) => n == m,
            (Pat::Bool(b), Look::Value(Value::Bool(c))) => b == c,
            (Pat::Str(s), Look::Text(t)) => s == t,
            (Pat::Variant(owner, i, parts), Look::Value(Value::Variant(n, j, _))) => {
                **owner == **n && *i == *j as usize && parts.iter().enumerate().all(|(k, q)| self.matches(q, &p.then(Step::Part(k))))
            }
            _ => false,
        }
    }

    fn bind(&mut self, pattern: &Pat, p: &Place, mode: Mode) {
        match pattern {
            Pat::Bind(i) => {
                // What is moved was evaluated for this, so nobody else has it.
                let v = if mode == Mode::Move { std::mem::replace(self.at_mut(p), Value::Unit) } else { Value::Ref(p.clone()) };
                self.slots[self.base + i] = Some(v);
            }
            Pat::Copied(i) => self.slots[self.base + i] = Some(self.own(Value::Ref(p.clone()))),
            Pat::Variant(_, _, parts) => parts.iter().enumerate().for_each(|(k, q)| self.bind(q, &p.then(Step::Part(k)), mode)),
            Pat::Any | Pat::Int(_) | Pat::Bool(_) | Pat::Str(_) => {}
        }
    }

    fn fit(&self, n: i128, kind: usize, at: Span, what: impl Fn() -> String) -> Run<Value> {
        let (name, lo, hi) = INTS[kind];
        if self.contracts != Contracts::Clause && (n < lo || n > hi) {
            return self.trap(at, format!("{} does not fit in `{name}`", what()));
        }
        Ok(Value::Int(n, kind))
    }

    fn binary(&self, op: BinOp, a: &Value, b: &Value, at: Span) -> Run<Value> {
        let sign = match op {
            BinOp::Add | BinOp::AddWrap => "+",
            BinOp::Sub | BinOp::SubWrap => "-",
            BinOp::Mul | BinOp::MulWrap => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::And | BinOp::Or | BinOp::Range => "",
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let order = match (self.small(a), self.small(b)) {
                    (Some(Value::Float(x, _)), Some(Value::Float(y, _))) => x.partial_cmp(&y),
                    _ => Some(self.order(a, b)),
                };
                return Ok(Value::Bool(match op {
                    BinOp::Eq => order == Some(Ordering::Equal),
                    BinOp::Ne => order != Some(Ordering::Equal),
                    BinOp::Lt => order == Some(Ordering::Less),
                    BinOp::Le => matches!(order, Some(Ordering::Less | Ordering::Equal)),
                    BinOp::Gt => order == Some(Ordering::Greater),
                    _ => matches!(order, Some(Ordering::Greater | Ordering::Equal)),
                }));
            }
        };
        match (&self.own(a.clone()), &self.own(b.clone())) {
            (Value::Int(x, k), Value::Int(y, _)) => {
                let (x, y, k) = (*x, *y, *k);
                let what = || format!("{x} {sign} {y}");
                let bits = bits(k);
                let exact = match op {
                    BinOp::Add => x.checked_add(y),
                    BinOp::Sub => x.checked_sub(y),
                    BinOp::Mul => x.checked_mul(y),
                    BinOp::Div | BinOp::Rem if y == 0 => return self.trap(at, format!("{} divides by zero", what())),
                    BinOp::Div => x.checked_div(y),
                    // The smallest number divided by -1 has no quotient, so it has no remainder either.
                    BinOp::Rem if y == -1 && x == INTS[k].1 && x < 0 => None,
                    BinOp::Rem => x.checked_rem(y),
                    BinOp::Shl | BinOp::Shr if y < 0 || y >= bits => return self.trap(at, format!("{} shifts a {bits}-bit number too far", what())),
                    BinOp::Shl => return Ok(Value::Int(wrap(x << y, k), k)),
                    BinOp::Shr => Some(x >> y),
                    BinOp::AddWrap => return Ok(Value::Int(wrap(x + y, k), k)),
                    BinOp::SubWrap => return Ok(Value::Int(wrap(x - y, k), k)),
                    BinOp::MulWrap => return Ok(Value::Int(wrap(x.wrapping_mul(y), k), k)),
                    BinOp::BitAnd => Some(x & y),
                    BinOp::BitOr => Some(x | y),
                    BinOp::BitXor => Some(x ^ y),
                    BinOp::And | BinOp::Or | BinOp::Range | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => unreachable!("handled above"),
                };
                match exact {
                    Some(n) => self.fit(n, k, at, what),
                    None => self.trap(at, format!("{} does not fit in `{}`", what(), if self.contracts == Contracts::Clause { "128 bits" } else { INTS[k].0 })),
                }
            }
            (Value::Float(x, single), Value::Float(y, _)) => Ok(float(match op {
                BinOp::Add => x + y,
                BinOp::Sub => x - y,
                BinOp::Mul => x * y,
                BinOp::Div => x / y,
                _ => unreachable!("not for fractions"),
            }, *single)),
            (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(match op {
                BinOp::BitAnd => x & y,
                BinOp::BitOr => x | y,
                _ => x ^ y,
            })),
            _ => unreachable!("the checker matched the sides"),
        }
    }

    fn small(&self, v: &Value) -> Option<Value> {
        match v {
            Value::Ref(p) => match self.look(p) {
                Look::Value(v @ Value::Float(..)) => Some(v.clone()),
                Look::Value(_) | Look::Text(_) | Look::Bytes(_) | Look::List(_) => None,
            },
            v @ Value::Float(..) => Some(v.clone()),
            _ => None,
        }
    }

    fn order(&self, a: &Value, b: &Value) -> Ordering {
        let seen = |v: &Value| match v {
            Value::Ref(p) => Some(p.clone()),
            _ => None,
        };
        let (pa, pb) = (seen(a), seen(b));
        let look = |v, p: &Option<Place>| match p {
            Some(p) => self.look(p),
            None => plain(v),
        };
        match (look(a, &pa), look(b, &pb)) {
            (Look::Text(x), Look::Text(y)) => {
                self.pay(x.len().min(y.len()) / BYTES);
                x.cmp(y)
            }
            (Look::Bytes(x), Look::Bytes(y)) => {
                self.pay(x.len().min(y.len()) / BYTES);
                x.cmp(y)
            }
            (Look::List(x), Look::Bytes(y)) => {
                self.pay(y.len());
                self.order_all(x, &byte_values(y))
            }
            (Look::Bytes(x), Look::List(y)) => {
                self.pay(x.len());
                self.order_all(&byte_values(x), y)
            }
            (Look::List(x), Look::List(y)) => self.order_all(x, y),
            // Only errors of a union can be of different types.
            (Look::Value(Value::OneOf(m, x)), Look::Value(Value::OneOf(n, y))) => by_name(m, n).then_with(|| self.order(x, y)),
            (Look::Value(Value::OneOf(m, _)), Look::Value(Value::Struct(n, _) | Value::Variant(n, ..))) => by_name(m, n),
            (Look::Value(Value::Struct(m, _) | Value::Variant(m, ..)), Look::Value(Value::OneOf(n, _))) => by_name(m, n),
            (Look::Value(x), Look::Value(y)) => match (x, y) {
                (Value::Unit, Value::Unit) => Ordering::Equal,
                (Value::Int(x, _), Value::Int(y, _)) => x.cmp(y),
                (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
                // The parts of an `ordered.float`.
                (Value::Float(x, _), Value::Float(y, _)) => library::total(*x, *y),
                (Value::Id(x), Value::Id(y)) => x.cmp(y),
                (Value::Handle(x, g), Value::Handle(y, h)) => (x, g).cmp(&(y, h)),
                (Value::Struct(m, x), Value::Struct(n, y)) if **m == *DOWN && m == n => self.order_all(y, x),
                (Value::Struct(m, x), Value::Struct(n, y)) => by_name(m, n).then_with(|| self.order_all(x, y)),
                (Value::Struct(m, _), Value::Variant(n, ..)) | (Value::Variant(m, ..), Value::Struct(n, _)) => by_name(m, n),
                (Value::Variant(m, i, x), Value::Variant(n, j, y)) => by_name(m, n).then_with(|| i.cmp(j)).then_with(|| self.order_all(x, y)),
                _ => unreachable!("the checker asked for an order"),
            },
            _ => unreachable!("the checker matched the sides"),
        }
    }

    fn order_all(&self, a: &[Value], b: &[Value]) -> Ordering {
        a.iter().zip(b).inspect(|_| self.pay(1)).map(|(x, y)| self.order(x, y)).find(|o| o.is_ne()).unwrap_or(a.len().cmp(&b.len()))
    }

    /// What `"{x}"` makes of a value. The program may say so itself, for the value or for a part of it.
    fn spelled(&mut self, v: Value, ty: &Ty, at: Span) -> Run<String> {
        let ty = self.real(ty);
        if self.w.shown(&ty).is_empty() {
            return Ok(self.show(&v));
        }
        let mark = self.slots.len();
        let place = self.keep(v);
        let text = self.spelled_at(place, &ty, at)?;
        self.slots.truncate(mark);
        Ok(text)
    }

    fn spelled_at(&mut self, mut p: Place, ty: &Ty, at: Span) -> Run<String> {
        while let Look::Value(Value::Ref(to)) = self.follow(&p) {
            p = to.clone();
        }
        let (Ty::Named(name, args), false) = (ty, self.w.shown(ty).is_empty()) else { return Ok(self.show(&Value::Ref(p))) };
        if self.w.shows_itself(ty) {
            let f: &'a Func = self.fun(&impl_module("show", name), "show");
            let types = impl_types(&self.w.interfaces["show"][0], std::slice::from_ref(ty), &f.sig).unwrap_or_default();
            let out = self.keep(Value::Str(String::new()));
            let x = self.read(p, ty);
            self.enter(f, types, vec![x, Value::Ref(out.clone())])?.expect("a `show` cannot fail");
            let Value::Str(text) = self.own(Value::Ref(out)) else { unreachable!("a text") };
            return Ok(text);
        }
        if name == "box" {
            return self.spelled_at(p, &args[0], at);
        }
        // What is around the parts, and each part with what stands before it.
        let (before, parts, after): (String, Vec<(String, Step, Ty)>, &str) = match self.look(&p) {
            Look::List(vs) => ("[".into(), (0..vs.len()).map(|i| (String::new(), Step::Element(i), args[0].clone())).collect(), "]"),
            Look::Value(Value::OneOf(n, _)) => {
                let t = args.iter().find(|t| t.is(n)).expect("the checker listed every error");
                return self.spelled_at(p.then(Step::Part(0)), t, at);
            }
            Look::Value(Value::Struct(n, _) | Value::Variant(n, ..)) if name == "one_of" => {
                let t = args.iter().find(|t| t.is(n)).expect("the checker listed every error");
                return self.spelled_at(p.clone(), t, at);
            }
            Look::Value(Value::Struct(..)) => {
                let fields = self.w.fields(ty).unwrap().into_iter().enumerate();
                (format!("{}(", self.w.outside(name)), fields.map(|(i, (n, t))| (format!("{n}: "), Step::Part(i), t)).collect(), ")")
            }
            Look::Value(Value::Variant(_, i, _)) => {
                let (_, _, name, tys) = self.w.variants(ty).swap_remove(*i as usize);
                let parts: Vec<_> = tys.into_iter().enumerate().map(|(i, t)| (String::new(), Step::Part(i), t)).collect();
                if parts.is_empty() { (name, parts, "") } else { (format!("{name}("), parts, ")") }
            }
            _ => return Ok(self.show(&Value::Ref(p))),
        };
        let mut out = before;
        for (i, (label, step, ty)) in parts.into_iter().enumerate() {
            out.push_str(if i > 0 { ", " } else { "" });
            out.push_str(&label);
            let part = p.then(step);
            let text = match self.quoted(&Value::Ref(part.clone())) {
                Some(text) => text,
                None => self.spelled_at(part, &ty, at)?,
            };
            out.push_str(&text);
        }
        Ok(out + after)
    }

    /// The parts of a value, whatever the program says of its look: what a failure shows runs nothing.
    pub fn show(&self, v: &Value) -> String {
        let all = |vs: &[Value]| vs.iter().map(|v| self.part(v)).collect::<Vec<_>>().join(", ");
        let look = match v {
            Value::Ref(p) => self.look(p),
            v => plain(v),
        };
        match look {
            Look::Text(s) => s.into(),
            Look::Bytes(s) => format!("{s:?}"),
            Look::List(vs) => format!("[{}]", all(vs)),
            Look::Value(v) => match v {
                Value::Unit => "unit".into(),
                Value::Int(n, _) => n.to_string(),
                Value::Float(x, true) => format!("{:?}", *x as f32),
                Value::Float(x, false) => format!("{x:?}"),
                Value::Bool(b) => b.to_string(),
                Value::Id(i) => format!("id {i}"),
                Value::Handle(i, g) => format!("handle {i}.{g}"),
                Value::Struct(n, vs) => {
                    let Some(ShapeTy::Struct(fields)) = self.w.types.get(&**n).map(|t| &t.shape) else { unreachable!() };
                    let fields: Vec<String> = fields.iter().zip(vs).map(|(f, v)| format!("{}: {}", f.0, self.part(v))).collect();
                    format!("{}({})", self.w.outside(n), fields.join(", "))
                }
                Value::Variant(n, i, vs) => {
                    let name = self.variant_name(n, *i as usize);
                    if vs.is_empty() { name } else { format!("{name}({})", all(vs)) }
                }
                Value::OneOf(_, v) => self.show(v),
                Value::File(_) | Value::Signal(_) | Value::Numbers(_) | Value::Atomic(_) | Value::End(_) | Value::List(_) | Value::Buf(..) | Value::Str(_) | Value::Embedded(_) | Value::Map(_) | Value::Pool(_) | Value::Range(..) | Value::Ref(_) | Value::Two(_)
                | Value::Nothing | Value::Fn(_) | Value::Closure(..) => "…".into(),
            },
        }
    }

    /// A value as it stands in another: a text in quotes, so that it cannot be taken for what is around it.
    fn part(&self, v: &Value) -> String {
        self.quoted(v).unwrap_or_else(|| self.show(v))
    }

    /// `v` in quotes, if it is a text.
    fn quoted(&self, v: &Value) -> Option<String> {
        let look = match v {
            Value::Ref(p) => self.follow(p),
            v => plain(v),
        };
        match look {
            Look::Text(s) => Some(unseen::quoted(s)),
            Look::Value(v @ Value::Ref(_)) => self.quoted(v),
            _ => None,
        }
    }

    fn variant_name(&self, owner: &str, i: usize) -> String {
        let args = self.w.types.get(owner).map_or(2, |t| t.generics.len());
        self.w.variants(&Ty::Named(owner.into(), vec![Ty::Never; args])).swap_remove(i).2
    }

    // ---- statements

    fn block(&mut self, b: &Block) -> Run<Value> {
        let mut defers: Vec<Deferred> = Vec::new();
        let out = self.stmts(b, &mut defers);
        if matches!(out, Err(Leave::Trap(_))) {
            return out;
        }
        for (takes, s) in defers.into_iter().rev() {
            if takes.is_some_and(|takes| !matches!(out, Err(Leave::Fail(_) | Leave::Cancel)) || takes.iter().any(|i| self.slots[self.base + i].is_none())) {
                continue;
            }
            self.shielded(|cx| cx.stmt(s, &mut vec![]))?;
        }
        let mut names: Vec<&usize> = Vec::new();
        if self.shares {
            b.stmts.iter().for_each(|s| match &s.kind {
                StKind::Let(i, _) => names.push(i),
                StKind::Destructure(more, _) => names.extend(more),
                StKind::Assign(..) | StKind::Do(_) | StKind::Discard(_) | StKind::Defer { .. } | StKind::Assert(_) | StKind::Failed(_) | StKind::For { .. } | StKind::While(..) | StKind::Par { .. } | StKind::AwaitPar { .. } | StKind::Yield(_) => {}
            });
        }
        self.gone(names, out)
    }

    /// Drops what this arm of `e` still has and another one gave away.
    fn let_go(&mut self, e: &Ex, arm: usize) -> Run<()> {
        let p = self.p;
        p.let_go(e.at, arm).iter().try_for_each(|s| self.stmt(s, &mut vec![]))
    }

    /// Ends the ends of channels in some locals here and not with their function, the last one first. The rest need not
    /// go yet, and may not: a literal in a local outlives it. After a trap everything ends anyway.
    fn gone<'i>(&mut self, names: impl IntoIterator<Item = &'i usize, IntoIter: DoubleEndedIterator>, out: Run<Value>) -> Run<Value> {
        if self.shares && !matches!(out, Err(Leave::Trap(_))) {
            for i in names.into_iter().rev() {
                let slot = &mut self.slots[self.base + i];
                slot.take_if(|v| tasks::holds(v, &|_| true));
            }
        }
        out
    }

    fn stmts<'s>(&mut self, b: &'s Block, defers: &mut Vec<Deferred<'s>>) -> Run<Value> {
        for s in &b.stmts {
            self.stmt(s, defers)?;
        }
        let mark = self.slots.len();
        let out = b.value.as_ref().map_or(Ok(Value::Unit), |v| self.leaving(v));
        self.ended(out, mark)
    }

    /// Ends what a statement made for itself, once it is left with a value or in another way.
    fn ended(&mut self, out: Run<Value>, mark: usize) -> Run<Value> {
        if !self.shares || matches!(out, Err(Leave::Trap(_))) {
            return out;
        }
        let out = match out {
            Ok(v) => Ok(self.out_of(v, mark)),
            Err(Leave::Return(v)) => Err(Leave::Return(self.out_of(v, mark))),
            out => out,
        };
        self.slots.truncate(mark);
        out
    }

    fn stmt<'s>(&mut self, s: &'s St, defers: &mut Vec<Deferred<'s>>) -> Run<()> {
        let mark = self.slots.len();
        match self.act(s, defers, mark) {
            Ok(()) => Ok(()),
            Err(left) => self.ended(Err(left), mark).map(drop),
        }
    }

    fn act<'s>(&mut self, s: &'s St, defers: &mut Vec<Deferred<'s>>, mark: usize) -> Run<()> {
        match &s.kind {
            StKind::Let(i, e) => {
                let v = self.reach(e)?;
                self.fits(&v, e.at)?;
                // A whole value that is not moved is named where it is.
                let named = Self::is_place(e) && self.w.class(&e.ty) >= Class::Owned;
                let reference = matches!(v, Value::Ref(_)) && self.w.class(&e.ty) == Class::View || e.lends(self.w).is_some() || named;
                self.slots[self.base + i] = Some(if reference { v } else { self.own(v) });
                if reference {
                    // It may point at a literal, which has to live on.
                    return Ok(());
                }
            }
            StKind::Destructure(names, e) => {
                let v = self.eval(e)?;
                let Value::Struct(_, parts) = self.own(v) else { unreachable!() };
                for (i, v) in names.iter().zip(parts) {
                    self.slots[self.base + i] = Some(v);
                }
            }
            StKind::Assign(op, place, value) => {
                let mut keys = vec![];
                self.keys(place, &mut keys)?;
                let new = self.stored(value)?;
                if let (ExKind::Local(i), None) = (&place.kind, op) {
                    let slot = self.base + i;
                    if !matches!(self.slots[slot], Some(Value::Ref(_))) {
                        self.slots[slot] = Some(new);
                        self.slots.truncate(mark);
                        return Ok(());
                    }
                }
                let p = self.resolve(place, &mut keys.into_iter())?;
                let new = match op {
                    Some(op) => {
                        let now = self.own(Value::Ref(p.clone()));
                        self.binary(*op, &now, &new, s.at)?
                    }
                    None => new,
                };
                *self.at_mut(&p) = new;
            }
            StKind::Do(e) | StKind::Discard(e) => drop(self.eval(e)?),
            StKind::Yield(e) => {
                let place = self.lent(e)?;
                self.lend(Value::Ref(place))?;
            }
            // Its own locals are still empty here.
            StKind::Defer { on_error, stmt } => {
                let here = |i: &usize| self.slots[self.base + i].is_some();
                defers.push((on_error.then(|| stmt.takes().into_iter().filter(here).collect()), stmt));
            }
            StKind::Assert(e) => {
                let (holds, sides) = self.judged(e)?;
                if !holds {
                    return self.trap(s.at, format!("this assertion is false{sides}"));
                }
            }
            StKind::Failed(why) => {
                let Value::Str(why) = self.eval(why)? else { unreachable!("it is made as a text") };
                return self.trap(s.at, why);
            }
            StKind::For { binds, seq, body, turns: Some(next) } => self.turns(binds, seq, body, next)?,
            StKind::For { binds, seq, body, turns: None } => {
                if let ExKind::Range(..) = &seq.kind {
                    let Value::Range(a, b, k) = self.eval(seq)? else { unreachable!() };
                    let mut i = a;
                    while i < b {
                        // The body may do nothing, and then nothing else would end so long a loop.
                        self.spend(1, seq.at)?;
                        self.slots[self.base + binds[0]] = Some(Value::Int(i, k));
                        if self.round(body)? {
                            break;
                        }
                        i += 1;
                    }
                } else if seq.opens().is_some() {
                    match self.open(seq, binds, body, true) {
                        Ok(_) | Err(Leave::Break) => {}
                        Err(other) => return Err(other),
                    }
                } else {
                    self.each(binds, seq, body)?;
                }
            }
            StKind::Par { seq, item } => self.par(seq, item)?,
            StKind::AwaitPar { seq, over, next, run } => self.await_par(seq, over, *next, run)?,
            StKind::While(cond, body) => {
                while self.truth(cond)? {
                    if self.round(body)? {
                        break;
                    }
                    self.slots.truncate(mark);
                }
            }
        }
        self.slots.truncate(mark);
        Ok(())
    }

    /// Runs a loop body once, and says whether it left the loop.
    fn round(&mut self, body: &Block) -> Run<bool> {
        match self.block(body) {
            Ok(_) | Err(Leave::Continue) => Ok(false),
            Err(Leave::Break) => Ok(true),
            Err(other) => Err(other),
        }
    }

    /// What a loop binds for the first element of anything but a range from `i` on, and where the next one may be.
    fn element_from(&self, p: &Place, i: usize) -> Option<(Vec<Value>, usize)> {
        let (i, bound) = match self.look(p) {
            Look::List(vs) => (i, vec![if let Value::Ref(p) = vs.get(i)? { Value::Ref(p.clone()) } else { Value::Ref(p.then(Step::Element(i))) }]),
            Look::Bytes(s) => (i, vec![byte_value(*s.get(i)?)]),
            Look::Value(Value::Map(m)) => {
                let Some(i) = (i..m.entries.len()).find(|i| m.entries[*i].is_some()) else {
                    self.pay(m.entries.len() - i);
                    return None;
                };
                (i, vec![Value::Ref(p.then(Step::Key(i))), Value::Ref(p.then(Step::Entry(i)))])
            }
            _ => unreachable!("the checker allows no other loop"),
        };
        Some((bound, i + 1))
    }

    fn elements(&mut self, seq: &Ex) -> Run<Vec<Vec<Value>>> {
        let p = self.lent(seq)?;
        let mut from = 0;
        Ok(std::iter::from_fn(|| self.element_from(&p, from).map(|(bound, next)| (bound, from = next).0)).collect())
    }

    fn each(&mut self, binds: &[usize], seq: &Ex, body: &Block) -> Run<()> {
        let p = self.lent(seq)?;
        let (mark, mut from) = (self.slots.len(), 0);
        let (place, own) = binds.split_at(usize::from(place_of(binds, seq).is_some()));
        for i in 0.. {
            let Some((bound, next)) = self.element_from(&p, from) else { break };
            // Entries that were removed from a map are passed over here.
            self.spend(next - from, seq.at)?;
            from = next;
            for (b, v) in place.iter().zip([library::whole(i)]).chain(own.iter().zip(bound)) {
                self.slots[self.base + b] = Some(v);
            }
            if self.round(body)? {
                break;
            }
            self.slots.truncate(mark);
        }
        Ok(())
    }

    // ---- calls

    fn failing(&mut self, e: &Ex) -> Run<Result<Value, Value>> {
        match &e.kind {
            ExKind::Call { callee, args, .. } => self.call(callee, args, e),
            ExKind::Nursery { name, size, within, body, .. } => self.nursery(*name, *size, within.as_deref(), body, e.at),
            _ => unreachable!("`try` and `catch` mark a call or a nursery"),
        }
    }

    fn call(&mut self, callee: &Callee, args: &[(Mode, Ex)], e: &Ex) -> Run<Result<Value, Value>> {
        self.call_open(callee, args, e, None).map(|out| out.0)
    }

    /// Calls a function that may `yield` to `resume`, and gives that back with what became of it.
    fn call_open(&mut self, callee: &Callee, args: &[(Mode, Ex)], e: &Ex, resume: Option<Resume>) -> Run<(Result<Value, Value>, Option<Resume>)> {
        // Value operands first, then places: the same order the checker assumes.
        let mut early: Vec<(Vec<Value>, Option<Value>)> = Vec::new();
        for (mode, a) in args {
            let mut keys = vec![];
            let waits = *mode != Mode::Move && Self::is_place(a) && (*mode == Mode::Mut || self.glance(a).and_then(small).is_none() && !self.w.copied(&a.ty));
            early.push(if waits {
                self.keys(a, &mut keys)?;
                (keys, None)
            } else {
                let v = self.eval(a)?;
                (keys, Some(if *mode == Mode::Move { self.own(v) } else { v }))
            });
        }
        let callee_value = match callee {
            Callee::Value(f) => Some(self.eval(f)?),
            Callee::Fn(..) | Callee::Method(..) => None,
        };
        let mut values = Vec::new();
        for ((keys, v), (mode, a)) in early.into_iter().zip(args) {
            values.push(match v {
                Some(v @ (Value::Closure(..) | Value::Fn(_) | Value::Ref(_) | Value::Int(..) | Value::Float(..) | Value::Bool(_))) => v,
                Some(v) if *mode == Mode::Move => v,
                Some(v) if self.w.copied(&a.ty) => v,
                Some(v) => Value::Ref(self.keep(v)),
                None => {
                    let p = self.resolve(a, &mut keys.into_iter())?;
                    match self.look(&p) {
                        // Functions are called where they were made, so they are passed on as they are.
                        Look::Value(v @ Value::Closure(..)) => v.clone(),
                        Look::Value(v @ Value::Fn(_)) if *mode != Mode::Mut => v.clone(),
                        _ if *mode == Mode::Mut => Value::Ref(p),
                        _ => self.read(p, &a.ty),
                    }
                }
            });
        }
        // `min`, `max` and `abs` work on the wide numbers of a clause. Everything else gets what its signature says.
        let wide = matches!(callee, Callee::Fn(m, n, _) if m == "core" && ["min", "max", "abs"].contains(&n.as_str()));
        if !wide {
            values.iter().zip(args).try_for_each(|(v, (_, a))| self.fits(v, a.at))?;
        }
        let opens = resume.is_some();
        self.resumes.extend(resume);
        let out = match callee {
            Callee::Fn(module, name, _) => match self.p.find(module, name) {
                Some(f) => self.enter(f, self.given(e), values),
                None => {
                    let contracts = self.contracts;
                    if contracts == Contracts::Clause && !wide {
                        self.contracts = Contracts::Resting;
                    }
                    let out = library::call(self, module, name, values, e);
                    self.contracts = contracts;
                    out
                }
            },
            Callee::Method(interface, name, sig) => {
                let given = self.given(e);
                let this = self.own(values[0].clone());
                let owners = self.w.impls.iter().filter(|i| i.0 == *interface).filter(|i| match given.last() {
                    Some(Ty::Named(own, _)) if own != "dyn" => *own == i.1,
                    _ => self.may_be(&this, &i.1),
                });
                let fns: Vec<&'a Func> = owners.map(|i| self.fun(&impl_module(interface, &i.1), name)).collect();
                match fns[..] {
                    // What is inside a `dyn` has forgotten its type.
                    [f] => self.enter(f, impl_types(sig, &given, &f.sig).unwrap_or_default(), values),
                    [] => panic!("internal error: `{name}` was called on a type without it"),
                    _ => self.exhausted(Cause::Machine, e.at, format!("the interpreter cannot tell which `{name}` this is: two types with it look the same when they run")),
                }
            }
            Callee::Value(_) => self.apply(&callee_value.unwrap(), values),
        };
        let resume = if opens { self.resumes.pop() } else { None };
        Ok((out?, resume))
    }

    /// A type as it is where the program runs now.
    fn real(&self, ty: &Ty) -> Ty {
        self.types_at(self.base).map_or_else(|| ty.clone(), |t| ty.with(t))
    }

    /// The type arguments of a call.
    fn given(&self, e: &Ex) -> Vec<Ty> {
        let ExKind::Call { types, .. } = &e.kind else { unreachable!("a call") };
        types.iter().map(|t| self.real(t)).collect()
    }

    /// Whether a value can be of the type called `name`. Lists and ids do not know their type.
    fn may_be(&self, v: &Value, name: &str) -> bool {
        match v {
            Value::Struct(n, _) | Value::Variant(n, _, _) | Value::OneOf(n, _) => &**n == name,
            Value::Int(_, k) => INTS[*k].0 == name,
            Value::Float(_, single) => name == if *single { "f32" } else { "f64" },
            Value::Bool(_) => name == "bool",
            Value::Unit => name == "unit",
            Value::Str(_) => ["string", "str"].contains(&name),
            Value::Embedded(Embedded::Text(_)) => name == "str",
            Value::Embedded(Embedded::Bytes(_)) => name == "slice",
            Value::List(_) => ["vec", "array", "store", "slice", "blob", "simd.u8x16"].contains(&name),
            Value::Buf(..) => name == "buf" || name == "ringbuf",
            Value::Map(_) => name == "map",
            Value::Pool(_) => name == "pool",
            Value::Handle(..) => name == "handle",
            Value::File(_) => ["fs.file", "fs.temp_file", "fs.appended", "net.reading", "net.writing", "net.listener", "proc.child"].contains(&name),
            Value::Signal(_) => name == "signal",
            Value::Atomic(_) => name == "atomic",
            Value::Numbers(_) => name == "rand.repeatable",
            Value::End(end) => end.name() == name,
            Value::Id(_) => matches!(self.w.types.get(name), Some(t) if matches!(t.shape, ShapeTy::Id)),
            Value::Range(..) | Value::Ref(_) | Value::Two(_) | Value::Nothing | Value::Fn(_) | Value::Closure(..) => false,
        }
    }

    /// Calls a function held in a value.
    fn apply(&mut self, f: &Value, args: Vec<Value>) -> Run<Result<Value, Value>> {
        let (base, closure, moved) = match f {
            Value::Fn(name) => return {
                let (module, name) = apart(name);
                self.enter(self.fun(module, name), vec![], args)
            },
            Value::Closure(base, closure, moved) => (*base, *closure, moved.clone()),
            // Handed on with `mut`.
            Value::Ref(_) => return self.apply(&self.own(f.clone()), args),
            _ => unreachable!("only functions are called"),
        };
        // SAFETY: closures point into the program, which outlives the interpreter and never changes.
        let closure = unsafe { &*closure };
        let ExKind::Closure { params, locals, body, .. } = &closure.kind else { unreachable!() };
        let before = self.base;
        let mine = base + locals.0..base + locals.1;
        if !self.slots.owns(base) || mine.clone().any(|i| self.slots[i].is_some()) {
            // Another task may be running it too, or it runs already, further out, and tasks may refer to its locals there.
            let (first, given) = (self.slots.len(), args.into_iter().chain(moved).collect());
            let frame = self.frame(base, closure, given);
            self.slots.extend(frame);
            let types = self.types_at(base).cloned().map(|t| (first, t));
            let mark = self.types.len();
            self.types.extend(types);
            self.base = first;
            let out = self.block(body);
            let out = self.finish(out, false);
            if !matches!(out, Err(Leave::Trap(_))) {
                self.base = before;
                self.types.truncate(mark);
                self.slots.truncate(first);
            }
            return out;
        }
        self.base = base;
        for (p, v) in params.iter().zip(args.into_iter().chain(moved)) {
            self.slots[base + p] = Some(v);
        }
        let out = self.block(body);
        let out = self.finish(out, false);
        mine.rev().for_each(|i| self.slots[i] = None);
        self.base = before;
        out
    }

    /// Runs `work` with so many bytes, rounded up as in C, for so many nanoseconds, and goes on behind it if it traps. A
    /// value here takes as much as the largest in C or more, so whatever has room there has it here.
    fn isolate(&mut self, bytes: usize, within: i128, work: &Value, waits: bool) -> Run<Result<Value, Value>> {
        if cfg!(debug_assertions) && std::env::var_os("WAVE_CUT").is_some() {
            self.cut.0 += 1 + self.cut.0 / 16;
            self.cut.1.set(self.cut.0);
        }
        let most = held().saturating_add_unsigned(bytes.next_multiple_of(1 << 16).saturating_mul(size_of::<Value>()));
        self.isolates.push(Isolate { most, frames: self.frames, due: self.moment() + within, within, waits, open: opened(work) });
        self.tighten();
        let (base, contracts, scopes) = (self.base, self.contracts, self.tasks.stands());
        let marks = (self.slots.len(), self.calls.len(), self.types.len(), self.resumes.len());
        let number = self.isolates.len();
        let out = self.apply(work, vec![]);
        if self.isolates.len() < number {
            // What it asked trapped, and that is a trap of the caller.
            return out;
        }
        let ends = [Cause::Program, Cause::Stack, Cause::Full(number), Cause::Late(number)];
        let own = self.isolates.pop().expect("it was put there");
        self.tighten();
        let trap = match out {
            // What ends all tasks ends this one too.
            Err(Leave::Trap(t)) if ends.contains(&t.cause) && !self.tasks.ends() => t,
            out => return out,
        };
        own.open.into_iter().for_each(|i| self.shut(i));
        self.tasks.back_to(scopes);
        (self.base, self.contracts, self.frames) = (base, contracts, own.frames);
        self.slots.truncate(marks.0);
        self.calls.truncate(marks.1);
        self.types.truncate(marks.2);
        self.resumes.truncate(marks.3);
        // Checks print nothing.
        if matches!(self.files, Files::Real) {
            let _ = std::io::Write::flush(&mut std::io::stdout());
            trap.tell(&self.w.source);
        }
        // The variant of `isolate.ended`.
        let why = match trap.cause {
            Cause::Program | Cause::Stack | Cause::Machine => 0,
            Cause::Full(_) => 1,
            Cause::Late(_) => 2,
        };
        Ok(Err(Value::Variant("isolate.ended".into(), why, vec![])))
    }

    /// Work that waits asks `f`, which runs outside of its isolate. The answer counts for the isolate as a copy would.
    fn asks(&mut self, f: &Value, question: Vec<Value>, at: Span) -> Run<Result<Value, Value>> {
        let mut own = self.isolates.pop().expect("only work asks");
        let (left, waited) = (own.due - self.moment(), self.waited());
        own.stands(self.frames);
        // It goes with the call, and the isolate gets its room back.
        let before = held();
        let copy = question.clone();
        let asked = held() - before;
        drop(copy);
        self.tighten();
        let out = self.apply(f, question);
        if let Err(Leave::Trap(_)) = out {
            own.open.into_iter().for_each(|i| self.shut(i));
            return out;
        }
        let before = held();
        let copy = out.as_ref().ok().cloned();
        let answer = held() - before;
        drop(copy);
        own.goes_on(self.frames);
        own.most += asked - answer;
        own.due = self.moment() + if self.waited() == waited { left } else { own.within };
        self.isolates.push(own);
        self.tighten();
        let out = out?;
        let (Ok(v) | Err(v)) = &out;
        self.spend(weight(v), at)?;
        Ok(out)
    }

    /// Looks up which limits hold now.
    fn tighten(&mut self) {
        (self.most, self.full, self.due) = (self.whole, Cause::Machine, (i128::MAX, Cause::Machine));
        for (i, own) in self.isolates.iter().enumerate() {
            if own.most < self.most {
                (self.most, self.full) = (own.most, Cause::Full(i + 1));
            }
            if own.due < self.due.0 {
                self.due = (own.due, Cause::Late(i + 1));
            }
        }
    }

    /// The task lets others go on, whose memory and time are not those of its isolates.
    fn steps_out(&mut self) -> Vec<Isolate> {
        let mut all = std::mem::take(&mut self.isolates);
        all.iter_mut().for_each(|i| i.stands(self.frames));
        self.tighten();
        all
    }

    /// It goes on, and what limits its time begins again.
    fn steps_in(&mut self, all: Vec<Isolate>) {
        self.isolates = all;
        self.isolates.iter_mut().for_each(|i| i.goes_on(self.frames));
        self.rests(false);
    }

    /// The task awaits work that a helper would do, or goes on. Its time stands still until then, and begins again.
    fn rests(&mut self, awaits: bool) {
        let now = self.moment();
        for i in &mut self.isolates {
            i.due = if awaits { i128::MAX } else { now + i.within };
        }
        self.tighten();
    }

    /// `v` came from outside of the program. It goes with the isolate that has it, if any.
    fn takes_over(&mut self, v: &Value) {
        if let Some(own) = self.isolates.last_mut() {
            own.open.extend(opened(v));
        }
    }

    /// Closes what a trap left open.
    fn shut(&mut self, i: usize) {
        match &self.open[i] {
            Open::Port(..) | Open::End(_) | Open::Listener(_) | Open::Conn(..) => self.hang_up(i),
            Open::Reading(_) | Open::Writing(_) | Open::Appending(_) | Open::Child(_) => self.open[i] = Open::Closed,
            Open::Closed => {}
        }
    }

    /// The slots of a closure that runs apart from the function around it: references to what it uses there, and then
    /// its own locals, of which `given` are the first.
    fn frame(&self, base: usize, closure: &Ex, given: Vec<Value>) -> Vec<Option<Value>> {
        let ExKind::Closure { params, locals, .. } = &closure.kind else { unreachable!("a closure") };
        let mut frame = vec![None; locals.1];
        for i in closure.outside() {
            frame[i] = self.slots[base + i].is_some().then(|| Value::Ref(self.direct(base + i)));
        }
        params.iter().zip(given).for_each(|(p, v)| frame[*p] = Some(v));
        frame
    }

    /// What the type parameters stand for in the frame at `base`, which may be another task's.
    fn types_at(&self, base: usize) -> Option<&HashMap<String, Ty>> {
        self.types_of(base).iter().rfind(|t| t.0 == base).map(|t| &t.1)
    }

    fn finish(&self, out: Run<Value>, lends: bool) -> Run<Result<Value, Value>> {
        match out {
            Err(Leave::Stop) => Ok(Ok(Value::Unit)),
            Ok(v) | Err(Leave::Return(v)) => Ok(Ok(if lends { v } else { self.own(v) })),
            Err(Leave::Fail(error)) => Ok(Err(error)),
            Err(Leave::Trap(t)) => Err(Leave::Trap(t)),
            Err(Leave::Cancel) => Err(Leave::Cancel),
            Err(Leave::Break | Leave::Continue) => unreachable!("the checker keeps these in loops"),
        }
    }

    fn frame_size(&mut self, f: &'a Func, types: &[Ty]) -> usize {
        if let Some((_, size)) = self.frame_sizes.get(&(f as *const Func)).and_then(|known| known.iter().find(|k| k.0 == types)) {
            return *size;
        }
        let bound = bind_args(&f.sig.generics, types);
        let size = f.locals.iter().map(|l| self.sizes.layout(&l.ty.with(&bound)).0).fold(0, u128::saturating_add);
        let size = size.min(FRAMES as u128 + 1) as usize;
        self.frame_sizes.entry(f).or_default().push((types.to_vec(), size));
        size
    }

    fn enter(&mut self, f: &'a Func, types: Vec<Ty>, args: Vec<Value>) -> Run<Result<Value, Value>> {
        let most = self.w.source.project.calls;
        if self.calls.len() >= most {
            return self.exhausted(Cause::Stack, f.at, format!("the stack is full: {most} calls deep, in `{}`; `calls` in wave.toml sets how many", f.name));
        }
        let frame = self.frame_size(f, &types);
        // The interpreter's own calls are larger than those of Wave, and a deep `calls` may let them run into the end of
        // the stack first.
        if self.frames + frame > FRAMES || stack::is_low() {
            return self.exhausted(Cause::Stack, f.at, format!("the stack is full, in `{}`", f.name));
        }
        self.frames += frame;
        let outer = (self.base, self.slots.len());
        self.base = self.slots.len();
        self.slots.resize(self.base + f.locals.len());
        for (i, v) in args.into_iter().enumerate() {
            self.slots[self.base + i] = Some(v);
        }
        self.calls.push(&f.name);
        if !types.is_empty() {
            self.types.push((self.base, f.sig.generics.iter().map(|g| g.name.text.clone()).zip(types.iter().cloned()).collect()));
        }
        let out = self.body(f);
        if matches!(out, Err(Leave::Trap(_))) {
            return out;
        }
        self.calls.pop();
        self.frames -= frame;
        if !types.is_empty() {
            self.types.pop();
        }
        // A lent literal lives in this frame, so it leaves as a value.
        let out = out.map(|r| r.map(|v| self.out_of(v, self.base)));
        self.base = outer.0;
        self.slots.truncate(outer.1);
        out
    }

    fn inside(&mut self, f: &'a Func) -> Run<Value> {
        if f.sig.kind == FnKind::C {
            self.needs_c = true;
            return self.trap(f.at, format!("`{}` is a C function, and only compiled programs can call C", f.name));
        }
        self.block(&f.body)
    }

    fn body(&mut self, f: &'a Func) -> Run<Result<Value, Value>> {
        let contracts = self.contracts;
        if contracts != Contracts::Checked {
            self.contracts = Contracts::Resting;
            let out = self.inside(f);
            let out = self.finish(out, f.sig.lends.is_some());
            self.contracts = contracts;
            return out;
        }
        let audits = self.audits();
        let ensures: Vec<&Ex> = f.ensures.iter().chain(f.audit_ensures.iter().filter(|_| audits)).collect();
        self.clauses(f.requires.iter().chain(f.audit_requires.iter().filter(|_| audits)), "requires", &f.name)?;
        let mut olds = Vec::new();
        for c in &ensures {
            c.walk(&mut |x| {
                if let ExKind::Old(inner) = &x.kind {
                    olds.push(&**inner as *const Ex);
                }
            });
        }
        let mut kept = Vec::new();
        self.contracts = Contracts::Clause;
        for old in olds {
            // SAFETY: as in `apply`, this points into the program.
            let v = self.eval(unsafe { &*old })?;
            kept.push((old, self.own(v)));
        }
        self.contracts = Contracts::Checked;
        let out = self.inside(f);
        // A call that was cut off promises nothing of its result, and still leaves what it had as `mut` whole.
        if matches!(out, Err(Leave::Cancel)) {
            self.invariants(f, None)?;
        }
        let stopped = matches!(out, Err(Leave::Stop));
        let mut out = self.finish(out, f.sig.lends.is_some())?;
        if let Ok(v) = &out {
            if !ensures.is_empty() && !stopped {
                self.olds.extend(kept);
                self.slots[self.base + f.result] = Some(v.clone());
                self.clauses(ensures, "ensures", &f.name)?;
            }
        }
        self.invariants(f, out.as_mut().ok())?;
        Ok(out)
    }

    fn clauses<'e>(&mut self, clauses: impl IntoIterator<Item = &'e Ex>, word: &str, name: &str) -> Run<()> {
        for c in clauses {
            self.contracts = Contracts::Clause;
            let clause = Some((c.at, self.calls.len()));
            let (holds, sides) = self.judged(c).map_err(|l| in_clause(l, clause))?;
            self.contracts = Contracts::Checked;
            if !holds {
                return self.trap(c.at, format!("this `{word}` of `{name}` is false{sides}")).map_err(|l| in_clause(l, clause));
            }
        }
        Ok(())
    }

    /// A real run is a release build, where `audit` clauses rest.
    fn audits(&self) -> bool {
        matches!(self.files, Files::Memory(_))
    }

    /// Checks the types of its module that a public function hands back or had `mut` access to.
    fn invariants(&mut self, f: &Func, result: Option<&mut Value>) -> Run<()> {
        let mark = self.slots.len();
        // The result lies in a slot meanwhile, where a clause can refer to it.
        let held = result.map(|r| (self.keep(std::mem::replace(r, Value::Unit)), r));
        let changed = f.sig.params.iter().enumerate().filter(|(_, p)| p.1 == Mode::Mut).map(|(i, p)| (self.direct(self.base + i), &p.2));
        let checked: Vec<(Place, &Ty)> = changed.chain(held.as_ref().map(|(p, _)| (p.clone(), &f.sig.ret))).collect();
        for (p, ty) in checked {
            if let Some(clause) = self.broken(f, p, self.real(ty))? {
                return self.trap(clause.at, format!("`{}` left a `{ty}` that breaks this invariant", f.name));
            }
        }
        if let Some((p, r)) = held {
            *r = if p.slot >= mark { self.slots[p.slot].take().expect("it was put there") } else { Value::Ref(p) };
            self.slots.truncate(mark);
        }
        Ok(())
    }

    /// The first invariant that `f` answers for and that is false, of what is at `p` or of anything that this holds.
    fn broken(&mut self, f: &Func, p: Place, ty: Ty) -> Run<Option<&'a Ex>> {
        let heap = self.audits();
        let mut todo = vec![(p, ty)];
        while let Some((mut p, ty)) = todo.pop() {
            if f.guarded(self.w, self.p, &ty, heap).is_empty() {
                continue;
            }
            while let Look::Value(Value::Ref(to)) = self.follow(&p) {
                p = to.clone();
            }
            if matches!(&ty, Ty::Named(name, _) if f.guards(self.w, name))
                && let Some(clause) = self.breaks(p.clone(), &ty)?
            {
                return Ok(Some(clause));
            }
            todo.extend(self.parts(&p, &ty, heap).into_iter().rev());
        }
        Ok(None)
    }

    /// Where the values lie that the one at `p` holds, with their types, in the order in which compiled code has them.
    fn parts(&self, p: &Place, ty: &Ty, heap: bool) -> Vec<(Place, Ty)> {
        let held = self.w.contents(ty, heap);
        // A box is not seen here: its value lies where it does.
        if held.is_empty() || ty.is("box") {
            return held.into_iter().map(|t| (p.clone(), t)).collect();
        }
        let each = |places: Vec<usize>, step: fn(usize) -> Step, ty: &Ty| places.into_iter().map(|i| (p.then(step(i)), ty.clone())).collect::<Vec<_>>();
        let parts = |tys: Vec<Ty>| tys.into_iter().enumerate().map(|(i, t)| (p.then(Step::Part(i)), self.real(&t))).collect();
        match self.follow(p) {
            Look::Value(Value::Struct(..)) => parts(self.w.fields(ty).unwrap_or_default().into_iter().map(|f| f.1).collect()),
            Look::Value(Value::Variant(_, i, _)) => parts(self.w.variants(ty).into_iter().find(|v| v.1 == *i as usize).map_or(vec![], |v| v.3)),
            Look::Value(Value::OneOf(name, _)) => held.iter().filter(|t| matches!(t, Ty::Named(n, _) if **n == **name)).map(|t| (p.then(Step::Part(0)), t.clone())).collect(),
            Look::Value(Value::List(vs) | Value::Buf(vs, _)) => each((0..vs.len()).collect(), Step::Element, &held[0]),
            Look::List(vs) => each((0..vs.len()).collect(), Step::Element, &held[0]),
            Look::Value(Value::Pool(vs)) => each(vs.iter().enumerate().filter(|v| v.1.1.is_some()).map(|v| v.0).collect(), Step::Element, &held[0]),
            Look::Value(Value::Map(m)) => {
                let live = m.entries.iter().enumerate().filter(|e| e.1.is_some()).map(|e| e.0);
                live.flat_map(|i| [(p.then(Step::Key(i)), held[0].clone()), (p.then(Step::Entry(i)), held[1].clone())]).collect()
            }
            _ => vec![],
        }
    }

    /// The first invariant of `ty` that is false for what is at `p`.
    fn breaks(&mut self, mut p: Place, ty: &Ty) -> Run<Option<&'a Ex>> {
        for (_, locals, clause) in self.p.invariants.iter().filter(|i| ty.is(&i.0)) {
            while let Look::Value(Value::Ref(to)) = self.follow(&p) {
                p = to.clone();
            }
            let Look::Value(Value::Struct(_, fields)) = self.follow(&p) else { continue };
            let fields = fields.len();
            let outer = (self.base, self.slots.len());
            self.base = self.slots.len();
            self.slots.push(None);
            (0..fields).for_each(|i| self.slots.push(Some(Value::Ref(p.then(Step::Part(i))))));
            self.slots.resize(self.base + locals.len());
            self.contracts = Contracts::Clause;
            let ok = self.truth(clause)?;
            self.contracts = Contracts::Checked;
            self.base = outer.0;
            self.slots.truncate(outer.1);
            if !ok {
                return Ok(Some(clause));
            }
        }
        Ok(None)
    }
}

fn in_clause(l: Leave, clause: Option<(Span, usize)>) -> Leave {
    match l {
        Leave::Trap(t) => Leave::Trap(Box::new(Trap { clause, ..*t })),
        other => other,
    }
}

/// How much what is only checked may hold, in MiB.
fn memory() -> isize {
    static MOST: OnceLock<isize> = OnceLock::new();
    *MOST.get_or_init(|| std::env::var("WAVE_MEMORY").ok().and_then(|m| m.parse().ok()).filter(|m| (1..=1 << 30).contains(m)).unwrap_or(CHECK_MEMORY))
}

/// One step goes through so many bytes of a text, or through one element of anything else.
const BYTES: usize = 16;

/// The steps of a copy.
fn weight(v: &Value) -> usize {
    match v {
        Value::Str(s) => s.len() / BYTES,
        Value::Embedded(_) => 0,
        Value::List(vs) | Value::Buf(vs, _) | Value::Struct(_, vs) | Value::Variant(_, _, vs) | Value::Closure(_, _, vs) => weights(vs),
        Value::OneOf(_, v) => weight(v),
        Value::Map(m) => m.entries.len() + m.entries.iter().flatten().map(|(k, v)| weight(k) + weight(v)).sum::<usize>(),
        Value::Pool(vs) => vs.len() + vs.iter().filter_map(|s| s.1.as_ref()).map(weight).sum::<usize>(),
        Value::Unit | Value::Int(..) | Value::Float(..) | Value::Bool(_) | Value::Id(_) | Value::Handle(..) | Value::File(_) | Value::Signal(_) => 0,
        Value::Atomic(_) | Value::Numbers(_) | Value::End(_) | Value::Range(..) | Value::Ref(_) | Value::Two(_) | Value::Nothing | Value::Fn(_) => 0,
    }
}

fn weights(vs: &[Value]) -> usize {
    vs.len() + vs.iter().map(weight).sum::<usize>()
}

fn trap_only(l: Leave) -> Option<Box<Trap>> {
    match l {
        Leave::Trap(t) => Some(t),
        Leave::Return(_) | Leave::Fail(_) | Leave::Cancel | Leave::Stop | Leave::Break | Leave::Continue => None,
    }
}

fn plain(v: &Value) -> Look<'_> {
    match v {
        Value::Str(s) => Look::Text(s),
        Value::Embedded(Embedded::Text(s)) => Look::Text(s),
        Value::Embedded(Embedded::Bytes(b)) => Look::Bytes(b),
        Value::List(v) | Value::Buf(v, _) => Look::List(v),
        v => Look::Value(v),
    }
}

/// A value that is copied wherever it is read.
fn small(there: Look) -> Option<Value> {
    if let Look::Value(v @ (Value::Int(..) | Value::Float(..) | Value::Bool(_))) = there { Some(v.clone()) } else { None }
}

fn byte_value(b: u8) -> Value {
    Value::Int(b.into(), int_kind("u8"))
}

fn byte_values(s: &[u8]) -> Vec<Value> {
    s.iter().map(|b| byte_value(*b)).collect()
}

fn int_kind(name: &str) -> usize {
    INTS.iter().position(|i| i.0 == name).unwrap()
}

fn kind_of(ty: &Ty) -> usize {
    INTS.iter().position(|i| ty.is(i.0)).expect("a whole number type")
}

fn float(x: f64, single: bool) -> Value {
    Value::Float(if single { (x as f32).into() } else { x }, single)
}

fn bits(kind: usize) -> i128 {
    let (_, lo, hi) = INTS[kind];
    width((lo, hi)).into()
}

/// Keeps the low bits, as wrapping arithmetic does.
fn wrap(n: i128, kind: usize) -> i128 {
    let (_, lo, _) = INTS[kind];
    let size = 1i128 << bits(kind);
    (n - lo).rem_euclid(size) + lo
}
