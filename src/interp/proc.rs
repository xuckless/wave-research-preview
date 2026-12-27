//! Children of `proc`, as `src/proc.h` has them for compiled programs. Their pipes never block, and `poll` waits for them
//! beside the sockets. A thread says when a child has ended, and leaves it to this file to collect it, so that its number
//! stays its own until then.
//!
//! In a `test` no process starts: what `proc.pretend` made up is played on simulated time.

use super::net::{Asked, Doing};
use super::os::{self, POLLIN, POLLOUT};
use super::tasks::{Given, Wait};
use super::*;
use std::collections::BTreeMap;
use std::ffi::c_int;
use std::fs::File;
use std::io::{Error, ErrorKind, Read, Write};
use std::path::PathBuf;
use std::process::Stdio;

/// Too many processes for now.
const TRY_AGAIN: i32 = if cfg!(target_os = "macos") { 35 } else { 11 };

/// As much as is read at once.
const READS: usize = 64 << 10;

/// Why no child starts, or why `run` gives nothing.
pub enum Why {
    NotFound,
    Denied,
    NoDirectory,
    BadText,
    TooMuch,
    System(Error),
}

/// The variants of `proc_err` in `std.wave`, in order.
fn proc_error(why: Why) -> Value {
    let (i, parts) = match why {
        Why::NotFound => (0, vec![]),
        Why::Denied => (1, vec![]),
        Why::NoDirectory => (2, vec![]),
        Why::BadText => (3, vec![]),
        Why::TooMuch => (5, vec![]),
        Why::System(e) => match (e.kind(), e.raw_os_error()) {
            (ErrorKind::NotFound | ErrorKind::NotADirectory, _) => (0, vec![]),
            (ErrorKind::PermissionDenied, _) => (1, vec![]),
            (ErrorKind::OutOfMemory, _) | (_, Some(TRY_AGAIN | net::FULL_PROCESS | net::FULL_SYSTEM)) => (4, vec![]),
            (_, n) => (6, vec![Value::Int(n.unwrap_or(0).into(), int_kind("i64"))]),
        },
    };
    Value::Variant("proc_err".into(), i, parts)
}

#[derive(Clone, Copy, PartialEq)]
enum Stream {
    Nothing,
    Inherit,
    Pipe,
}

/// A `command`. Two are equal if all of this is.
#[derive(PartialEq)]
struct Order {
    program: String,
    args: Vec<String>,
    dir: Option<String>,
    clean: bool,
    env: BTreeMap<String, String>,
    input: Vec<u8>,
    streams: [Stream; 2],
    most: usize,
}

impl Order {
    /// Whether no system could be told this.
    fn is_bad(&self) -> bool {
        let mut all = [&self.program].into_iter().chain(&self.args).chain(&self.dir).chain(self.env.values());
        all.any(|s| s.contains('\0')) || self.env.keys().any(|name| !library::could_be_named(name))
    }

    fn start(&self) -> Result<Child, Why> {
        if let Some(dir) = &self.dir {
            match std::fs::metadata(dir) {
                Err(e) if e.kind() == ErrorKind::PermissionDenied => return Err(Why::Denied),
                Ok(m) if m.is_dir() => {}
                Ok(_) | Err(_) => return Err(Why::NoDirectory),
            }
        }
        os::only_ours();
        let goes = |s: Stream| match s {
            Stream::Nothing => Stdio::null(),
            Stream::Inherit => Stdio::inherit(),
            Stream::Pipe => Stdio::piped(),
        };
        let mut command = std::process::Command::new(program_at(&self.program)?);
        os::named(&mut command, &self.program);
        command.args(&self.args).stdin(if self.input.is_empty() { Stdio::null() } else { Stdio::piped() });
        command.stdout(goes(self.streams[0])).stderr(goes(self.streams[1]));
        if self.clean {
            command.env_clear();
        }
        command.envs(&self.env);
        if let Some(dir) = &self.dir {
            command.current_dir(dir);
        }
        // First all that can run out. A program that has started must not fail for that, or whoever tries again runs it twice.
        let (ours, theirs) = os::pair().map_err(Why::System)?;
        let (tell, started) = std::sync::mpsc::channel::<c_int>();
        let waits = move || {
            let Ok(pid) = started.recv() else { return };
            os::until_ended(pid);
            drop(theirs);
        };
        std::thread::Builder::new().spawn(waits).map_err(Why::System)?;
        let mut process = command.spawn().map_err(Why::System)?;
        let [input, out, error] = [process.stdin.take().map(os::piped), process.stdout.take().map(os::piped), process.stderr.take().map(os::piped)];
        tell.send(process.id() as c_int).expect("it waits for this");
        let mut child = Child { runs: Some(process), over: Some(ours), ending: None, input: None, out: [None, None], last: 0, got: Default::default(), due: 0 };
        child.input = input.map(|pipe| (pipe, self.input.clone(), 0));
        child.out = [out, error];
        Ok(child)
    }
}

/// The file that a program's name means. A part of PATH that is empty or not absolute would mean whatever folder one happens
/// to be in, so it is passed over.
fn program_at(name: &str) -> Result<PathBuf, Why> {
    if name.contains('/') {
        return Ok(std::env::current_dir().map_err(Why::System)?.join(name));
    }
    let mut why = Why::NotFound;
    let path = std::env::var_os("PATH").filter(|_| !name.is_empty()).unwrap_or_default();
    for folder in std::env::split_paths(&path).filter(|p| p.is_absolute()) {
        let at = folder.join(name);
        match std::fs::metadata(&at) {
            Ok(m) if m.is_file() => if os::may_run(&at) { return Ok(at) } else { why = Why::Denied },
            Err(e) if e.kind() == ErrorKind::PermissionDenied => why = Why::Denied,
            Ok(_) | Err(_) => {}
        }
    }
    Err(why)
}

/// What a `test` has made up.
pub struct Role {
    order: Order,
    takes: i128,
    ending: (usize, i128),
    out: [Vec<u8>; 2],
}

pub struct Child {
    /// Until it was collected. A made up one has none.
    runs: Option<std::process::Child>,
    /// Its other end is closed when the child has ended.
    over: Option<os::Ear>,
    /// The variant of `ending`, and its number.
    ending: Option<(usize, i128)>,
    /// How much of it went out.
    input: Option<(File, Vec<u8>, usize)>,
    out: [Option<File>; 2],
    /// Which output had a turn.
    last: usize,
    /// What came and nobody has yet.
    got: [Vec<u8>; 2],
    /// When a made up one ends.
    due: i128,
}

/// Nothing leaves a child behind: not a task that is called back, and not a trap.
impl Drop for Child {
    fn drop(&mut self) {
        if let Some(mut process) = self.runs.take() {
            let _ = process.kill();
            let _ = process.wait();
        }
    }
}

impl Child {
    /// The output whose turn it is among those that have something.
    fn says(&self) -> Option<usize> {
        [1 - self.last, self.last].into_iter().find(|i| !self.got[*i].is_empty())
    }

    fn piece(&mut self, which: usize, count: usize) -> Value {
        self.last = which;
        library::option(Some(Value::Variant("proc.piece".into(), which as u32, vec![list(self.got[which].drain(..count).collect())])))
    }

    /// Gives it as much of its input as fits. One that closed it wants no more, and that is no failure.
    fn feed(&mut self) {
        let Some((pipe, bytes, from)) = &mut self.input else { return };
        match pipe.write(&bytes[*from..]) {
            Err(e) if later(&e) => return,
            Ok(n) if *from + n < bytes.len() => return *from += n,
            Ok(_) | Err(_) => {}
        }
        self.input = None;
    }

    /// Takes what an output has now, once.
    fn take(&mut self, which: usize) {
        let Some(pipe) = &mut self.out[which] else { return };
        let mut bytes = vec![0; READS];
        match pipe.read(&mut bytes) {
            Err(e) if later(&e) => {}
            Ok(n) if n > 0 => self.got[which].extend(&bytes[..n]),
            Ok(_) | Err(_) => self.out[which] = None,
        }
    }

    /// Collects it if it has ended. What a grandchild says from then on is not the child's.
    fn look(&mut self) {
        if self.over.as_mut().is_none_or(|over| matches!(over.read(&mut [0]), Err(e) if later(&e))) {
            return;
        }
        let Some(status) = self.runs.take().and_then(|mut p| p.wait().ok()) else { return };
        self.ending = Some(status.code().map_or_else(|| (1, os::signalled(status).unwrap_or(0).into()), |code| (0, code.into())));
        self.over = None;
        self.input = None;
        for (pipe, got) in self.out.iter_mut().zip(&mut self.got) {
            let Some(mut pipe) = pipe.take() else { continue };
            let mut rest = vec![0; os::waiting(&pipe)];
            // They are there, so this does not wait.
            if pipe.read_exact(&mut rest).is_ok() {
                got.extend(rest);
            }
        }
    }
}

fn later(e: &Error) -> bool {
    [ErrorKind::WouldBlock, ErrorKind::Interrupted].contains(&e.kind())
}

fn list(bytes: Vec<u8>) -> Value {
    Value::List(bytes.into_iter().map(|b| Value::Int(b.into(), int_kind("u8"))).collect())
}

fn ending((how, with): (usize, i128)) -> Value {
    Value::Variant("proc.ending".into(), how as u32, vec![Value::Int(with, int_kind("i64"))])
}

/// What a task waits for.
#[derive(Clone, Copy, PartialEq)]
pub enum Act {
    Read,
    Wait,
    /// With `most` of its command.
    Run(usize),
}

/// `off`: the task was cancelled, and goes on once the child has ended.
pub struct Raising {
    pub child: usize,
    pid: c_int,
    act: Act,
    off: bool,
}

impl Raising {
    /// The task was cancelled. Whether it has to wait all the same, for the end of a child that nobody would have any more.
    pub fn leaves(&mut self) -> bool {
        if self.act == Act::Read {
            return false;
        }
        self.off = true;
        // Nobody has collected it while something waits for it, so this number is still its own.
        os::end_now(self.pid);
        true
    }
}

impl Interp<'_> {
    pub(super) fn proc_call(&mut self, name: &str, args: &[Value], at: Span) -> Run<Result<Value, Value>> {
        let number = |cx: &Interp| match cx.own(args[0].clone()) {
            Value::File(i) => i,
            _ => unreachable!("a child"),
        };
        match name {
            "command" => {
                let (program, all) = (self.text(&args[0]).to_string(), self.own(args[1].clone()));
                let pipe = || Value::Variant("proc.stream".into(), 2, vec![]);
                let all = match all {
                    Value::List(all) | Value::Buf(all, _) => all.into_iter().map(|s| Value::Str(self.text_of(s))).collect(),
                    _ => unreachable!("a list"),
                };
                let parts = vec![Value::Str(program), Value::List(all), library::option(None), Value::Bool(false), Value::Map(Box::default()), Value::List(vec![]), pipe(), pipe(), Value::Int(64 << 20, int_kind("i64"))];
                Ok(Ok(Value::Struct("proc.command".into(), parts)))
            }
            "pretend" => {
                let order = self.order_of(&args[0], at)?;
                let (Value::Int(takes, _), Value::Struct(_, gives)) = (self.own(args[1].clone()), self.own(args[2].clone())) else { unreachable!("a duration and a `finished`") };
                let [Value::Variant(_, how, with), out, error] = &gives[..] else { unreachable!("a `finished`") };
                let Value::Int(with, _) = with[0] else { unreachable!("a number") };
                let bytes = |v: &Value| match v {
                    Value::List(all) => all.iter().map(|b| if let Value::Int(b, _) = b { *b as u8 } else { unreachable!("a byte") }).collect(),
                    _ => unreachable!("a list"),
                };
                self.roles.push(Role { order, takes, ending: (*how as usize, with), out: [bytes(out), bytes(error)] });
                Ok(Ok(Value::Unit))
            }
            "asked" => self.asked(at).map(Ok),
            "pretend_asked" => {
                let (Value::Int(after, _), Value::Variant(_, wish, _)) = (self.own(args[0].clone()), self.own(args[1].clone())) else { unreachable!("a duration and a wish") };
                self.tasks.wish_at(self.now() + after.max(0), wish as usize, at);
                Ok(Ok(Value::Unit))
            }
            "start" => {
                let order = self.order_of(&args[0], at)?;
                self.start()?;
                let child = self.raise(&order, at)?;
                self.turn()?;
                Ok(child.map(|c| self.child(c)).map_err(proc_error))
            }
            "run" => {
                let order = self.order_of(&args[0], at)?;
                self.start()?;
                let started = self.raise(&order, at)?;
                let child = match started {
                    Ok(c) if !self.tasks.is_real() && c.got[0].len() + c.got[1].len() > order.most => Err(Why::TooMuch),
                    started => started,
                };
                match child {
                    Err(why) => {
                        self.turn()?;
                        Ok(Err(proc_error(why)))
                    }
                    Ok(child) => {
                        let Value::File(i) = self.child(child) else { unreachable!("it was put there") };
                        self.ends(i, Act::Run(order.most), "proc.run", at)
                    }
                }
            }
            "wait" => {
                let i = number(self);
                // Cancelled before it begins, it ends the child all the same.
                if let Err(cancelled) = self.start() {
                    self.open[i] = Open::Closed;
                    return Err(cancelled);
                }
                self.ends(i, Act::Wait, "proc.wait", at)
            }
            "stop" => {
                let i = number(self);
                self.open[i] = Open::Closed;
                self.turn()?;
                Ok(Ok(Value::Unit))
            }
            "read" => {
                let i = number(self);
                self.start()?;
                let real = self.tasks.is_real();
                let child = self.child_at(i);
                if let Some(which) = child.says() {
                    let len = child.got[which].len();
                    let count = if real { len } else { self.tasks.some_of(len) };
                    let piece = self.child_at(i).piece(which, count);
                    self.turn()?;
                    return Ok(Ok(piece));
                }
                self.waits_for(i, Act::Read, "proc.read", at).map(|given| Ok(match given {
                    Given::Value(piece) => piece,
                    Given::Failed(_) | Given::Closed | Given::Cancelled => unreachable!("`read` does not fail"),
                }))
            }
            _ => unreachable!("proc.{name} is declared in std.wave but not written here"),
        }
    }

    fn order_of(&self, v: &Value, at: Span) -> Run<Order> {
        let Value::Struct(_, parts) = self.own(v.clone()) else { unreachable!("a command") };
        let text = |v: &Value| self.text_of(v.clone());
        let stream = |v: &Value| match v {
            Value::Variant(_, i, _) => [Stream::Nothing, Stream::Inherit, Stream::Pipe][*i as usize],
            _ => unreachable!("a `stream`"),
        };
        let [program, Value::List(args), Value::Variant(_, _, dir), Value::Bool(clean), Value::Map(env), Value::List(input), out, error, Value::Int(most, _)] = &parts[..] else { unreachable!("a command") };
        if *most < 0 {
            return self.trap(at, format!("`most` of a command is {most} bytes"));
        }
        let byte = |v: &Value| if let Value::Int(b, _) = v { *b as u8 } else { unreachable!("a byte") };
        Ok(Order {
            program: text(program),
            args: args.iter().map(text).collect(),
            dir: dir.first().map(text),
            clean: *clean,
            env: env.entries.iter().flatten().map(|(k, v)| (text(k), text(v))).collect(),
            input: input.iter().map(byte).collect(),
            streams: [stream(out), stream(error)],
            most: *most as usize,
        })
    }

    fn text_of(&self, v: Value) -> String {
        match self.own(v) {
            Value::Str(s) => s,
            _ => unreachable!("text"),
        }
    }

    /// Starts a child, or finds the one that was made up.
    fn raise(&mut self, order: &Order, at: Span) -> Run<Result<Child, Why>> {
        if matches!(self.files, Files::Real) && !self.tasks.is_real() && !order.is_bad() {
            return self.trap(at, "a run with a seed starts no programs, as nothing could make them do the same again".into());
        }
        if order.is_bad() {
            return Ok(Err(Why::BadText));
        }
        if self.tasks.is_real() {
            return Ok(order.start());
        }
        let Some(role) = self.roles.iter().rev().find(|r| r.order == *order) else { return Ok(Err(Why::NotFound)) };
        // What does not go through a pipe is never seen.
        let got = [0, 1].map(|i| if order.streams[i] == Stream::Pipe { role.out[i].clone() } else { vec![] });
        let due = self.now() + role.takes.max(0);
        Ok(Ok(Child { runs: None, over: None, ending: Some(role.ending), input: None, out: [None, None], last: 0, got, due }))
    }

    fn child(&mut self, c: Child) -> Value {
        self.open.push(Open::Child(Box::new(c)));
        let child = Value::File(self.open.len() - 1);
        self.takes_over(&child);
        child
    }

    fn child_at(&mut self, i: usize) -> &mut Child {
        let Open::Child(c) = &mut self.open[i] else { unreachable!("an open child") };
        c
    }

    /// What uses up the child, however it ends.
    fn ends(&mut self, i: usize, act: Act, name: &'static str, at: Span) -> Run<Result<Value, Value>> {
        let given = self.waits_for(i, act, name, at);
        self.open[i] = Open::Closed;
        Ok(match given? {
            Given::Value(v) => Ok(v),
            Given::Failed(e) => Err(e),
            Given::Closed | Given::Cancelled => unreachable!("only a channel closes, and `pass` ends a cancelled task"),
        })
    }

    fn waits_for(&mut self, i: usize, act: Act, name: &'static str, at: Span) -> Run<Given> {
        if self.tasks.is_real() {
            let pid = self.child_at(i).runs.as_ref().map_or(0, |p| p.id() as c_int);
            // Nothing can happen to one that has ended, and so nothing would wake the task.
            if pid == 0 {
                self.turn()?;
                return Ok(self.settled(i, act).expect("it has ended"));
            }
            self.tasks.asked.push(Asked { task: self.tasks.me, doing: Doing::Raising(Raising { child: i, pid, act, off: false }) });
            return self.wait(Wait::Proc(name), at);
        }
        let due = self.child_at(i).due;
        if due > self.now() {
            self.tasks.wake_at(due);
            self.wait(Wait::Proc(name), at)?;
        } else {
            self.turn()?;
        }
        Ok(self.settled(i, act).expect("it has ended"))
    }

    /// Whether the operation is over, and what it gives.
    fn settled(&mut self, i: usize, act: Act) -> Option<Given> {
        let c = self.child_at(i);
        match act {
            Act::Read => match c.says() {
                Some(which) => {
                    let count = c.got[which].len();
                    Some(Given::Value(c.piece(which, count)))
                }
                None => c.ending.map(|_| Given::Value(library::option(None))),
            },
            Act::Wait => c.ending.map(|e| Given::Value(ending(e))),
            Act::Run(most) if c.got[0].len() + c.got[1].len() > most => Some(Given::Failed(proc_error(Why::TooMuch))),
            Act::Run(_) => c.ending.map(|e| {
                let [out, error] = std::mem::take(&mut c.got).map(list);
                Given::Value(Value::Struct("proc.finished".into(), vec![ending(e), out, error]))
            }),
        }
    }

    /// What `poll` is to wait for.
    pub(super) fn awaited_of(&self, r: &Raising) -> Vec<(os::Fd, std::ffi::c_short)> {
        let Open::Child(c) = &self.open[r.child] else { unreachable!("an open child") };
        let out = c.out.iter().flatten().map(|p| (os::fd(p), POLLIN));
        let input = c.input.iter().map(|(p, ..)| (os::fd(p), POLLOUT));
        out.chain(input).chain(c.over.iter().map(|o| (os::fd(o), POLLIN))).collect()
    }

    /// Tries all that can be done now.
    pub(super) fn go_on_raising(&mut self, r: Raising) -> Result<Given, Doing> {
        let c = self.child_at(r.child);
        c.feed();
        // Nothing is taken before somebody wants it, so a child that says much has to wait.
        for which in [1 - c.last, c.last] {
            if r.act != Act::Read || c.says().is_none() {
                c.take(which);
            }
        }
        c.look();
        if r.off || r.act == Act::Wait {
            c.got = Default::default();
        }
        if r.off {
            return if c.ending.is_some() { Ok(Given::Cancelled) } else { Err(Doing::Raising(r)) };
        }
        self.settled(r.child, r.act).ok_or(Doing::Raising(r))
    }
}
