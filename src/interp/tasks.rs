//! Whose turn it is, what the other tasks wait for, and the channels, signals and timers that they wait on.
//!
//! The interpreter recurses with the program, so a task that has begun needs a stack of its own, and that is a thread.
//! Only one of them runs at a time: the interpreter itself is the baton, and is moved to the thread whose turn it is. A
//! new task runs on the thread of one that ended, if there is one, so only tasks that wait take up threads.

use super::loopback::Ports;
use super::net::{Asked, Doing};
use super::par::Loop;
use super::wishes::Wishes;
use super::*;
use crate::memory::go_on_from;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::mpsc::{Sender, channel};
use std::thread::{Builder, Scope as Threads};
use std::time::{Duration, Instant};

/// After so many turns the timers get a look, however many tasks are ready.
const TURNS: usize = 64;
/// What a cancelled nursery has for its cleanup. In nanoseconds, as all times here.
const CLEANUP: i128 = 5_000_000_000;
/// So many tasks can wait at once. Each has a thread, and the system's own limit is no kind one to reach.
const THREADS: usize = 500;
/// So many times the `calls` of the program may all waiting tasks be deep together, since their stacks take memory at the
/// same time.
const DEPTH: usize = 3;
/// Another task goes on in another thread, which takes as long as about so many steps.
const SWITCH: usize = 200;
/// How many hands work on a `par for`, and how many may wait for their turn at once.
const HANDS: usize = 4;
/// One step on an atomic in so many gives way to another hand.
const OFTEN: usize = 3;

/// Hands the interpreter to another thread, with what it holds.
struct Baton<'a>(Interp<'a>, isize);

// SAFETY: What keeps an `Interp` from being `Send` are reference counts that are not atomic, and raw pointers into the
// program, which outlives every thread here and never changes. Values on the stacks of waiting threads share such counts
// with what is in the baton. So a thread may touch any of them only while it has the baton. It does: `switch`, `begin`
// and `work` give it away as the last thing before they block, touch nothing until they have it back, and blocking and
// waking go through a channel, which orders all that was done before after it. No thread unwinds without the baton
// either: `alone_or_out` ends the process when one panics, and a trap is carried to one thread after the other.
unsafe impl Send for Baton<'_> {}

impl<'a> Baton<'a> {
    fn taken(self) -> Interp<'a> {
        go_on_from(self.1);
        self.0
    }
}

/// Starts threads that may borrow the program.
pub trait Crew<'a> {
    fn start(&'a self, work: Box<dyn FnOnce() + Send + 'a>) -> bool;
}

impl<'a> Crew<'a> for Threads<'a, '_> {
    fn start(&'a self, work: Box<dyn FnOnce() + Send + 'a>) -> bool {
        Builder::new().stack_size(crate::STACK).spawn_scoped(self, work).is_ok()
    }
}

/// What the clock shows, and who goes on when several are ready.
#[derive(Clone, Copy)]
pub enum Order {
    /// Time is real, and tasks go on in order.
    Real,
    /// Time jumps to the next timer once nothing is ready. A seed picks any of those that are ready; without one, or
    /// with 0, they go on in order.
    Played(u64),
}

/// Runs `run` with an interpreter that can start tasks.
pub fn played<T>(w: &World, p: &Program, files: Files, order: Order, run: impl for<'a> FnOnce(&mut Interp<'a>) -> T) -> T {
    std::thread::scope(|threads| {
        let mut cx = Interp::new(w, p, files);
        cx.tasks.crew = Some(threads);
        match order {
            Order::Real => cx.tasks.clock = Clock::Real(Instant::now()),
            Order::Played(seed) => {
                cx.tasks.seed = (seed > 0).then_some(seed);
                cx.tasks.items = cx.tasks.seed;
                // Of its own, so that asking for one does not change whose turn it is.
                cx.secrets = Some(rand::Numbers::new(seed));
            }
        }
        alone_or_out(|| run(&mut cx))
    })
}

/// A panic is a mistake in `wave`, and has been printed. The threads that wait may not unwind beside this one.
pub fn alone_or_out<T>(run: impl FnOnce() -> T) -> T {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or_else(|_| std::process::exit(2))
}

#[derive(Default)]
enum Clock {
    #[default]
    Virtual,
    Real(Instant),
}

/// Where a task stands, innermost last.
#[derive(Clone, Copy, PartialEq)]
enum Scope {
    Nursery(usize),
    /// Nothing outside of it cancels what is inside.
    Shield,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Wait {
    Sleep,
    Recv(usize),
    Reserve(usize),
    Signal(usize),
    Drain(usize),
    Tasks(usize),
    /// A place in a nursery of a fixed size.
    Place(usize),
    /// A function of `net`.
    Net(&'static str),
    /// One of `proc`, with its module.
    Proc(&'static str),
}

impl Wait {
    fn words(self) -> String {
        match self {
            Wait::Sleep => "`clock.sleep`".into(),
            Wait::Recv(_) => "`recv`".into(),
            Wait::Reserve(_) => "`reserve`".into(),
            Wait::Signal(_) => "`wait`".into(),
            Wait::Drain(_) => "`drain`".into(),
            Wait::Tasks(_) => "a nursery for its tasks".into(),
            Wait::Place(_) => "`spawn` for a place in a nursery".into(),
            Wait::Net(name) => format!("`net.{name}`"),
            Wait::Proc(name) => format!("`{name}`"),
        }
    }
}

enum State {
    /// Its body, which is a part of the program.
    New(*const Block),
    /// A hand of the `par for` with this number, before it took anything.
    Hand(usize),
    Runs,
    /// The span is that of the operation.
    Waits(Wait, Span),
    /// In the queue, with what its wait gave.
    Ready(Given),
    Over,
}

pub(super) enum Given {
    /// The operation happened, and this is its result.
    Value(Value),
    Failed(Value),
    Closed,
    Cancelled,
}

struct Task<'a> {
    at: Span,
    /// The nursery it belongs to. The first task has none.
    nursery: Option<usize>,
    scopes: Vec<Scope>,
    /// How many of them it stood in from the start. The rest it opened itself.
    given: usize,
    state: State,
    /// How often others had their turn while it waited.
    waits: u64,
    /// What the interpreter keeps for it while it does not run.
    kept: Option<Kept<'a>>,
    /// Wakes the thread that waits with it.
    thread: Option<Sender<Baton<'a>>>,
}

struct Kept<'a> {
    base: usize,
    calls: Vec<&'a str>,
    types: Vec<(usize, HashMap<String, Ty>)>,
    resumes: Vec<Resume>,
    contracts: Contracts,
}

struct Nursery {
    at: Span,
    owner: usize,
    /// Its tasks that have not ended.
    live: BTreeSet<usize>,
    /// How many more tasks it has room for. One that grows never runs out.
    free: usize,
    /// What it fails with. It is cancelled from then on.
    error: Option<Value>,
    cleanup: Cleanup,
}

/// How a cancelled nursery stands with the time for its cleanup.
enum Cleanup {
    /// Nobody waited in a shield yet.
    Untimed,
    Timed,
    /// The time ran out while nobody cleaned up.
    Late,
}

/// Those that are at the same time go off in the order in which they were set.
enum Timer {
    Wake(usize),
    Within(usize),
    Cleanup(usize),
    /// A test made up that the program is asked to end.
    Wish(usize, Span),
}

/// How a value takes part in a channel.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Part {
    Sender,
    Receiver,
    /// Room for one item, not used yet.
    Slot,
}

/// What ended since the last `settle`, each with its channel, in that order.
type Lost = VecDeque<(Part, usize)>;

struct Ends {
    channel: usize,
    /// How many of each part there are. One that ended counts until `settle` comes to it.
    live: [Cell<usize>; 3],
    lost: Rc<RefCell<Lost>>,
}

/// One end of a channel, or a slot in it. It counts for as long as the value exists.
pub struct End {
    part: Part,
    ends: Rc<Ends>,
}

impl End {
    fn new(part: Part, ends: &Rc<Ends>) -> End {
        let count = &ends.live[part as usize];
        count.set(count.get() + 1);
        End { part, ends: ends.clone() }
    }

    /// The name of its type.
    pub fn name(&self) -> &'static str {
        match self.part {
            Part::Sender => "channel.sender",
            Part::Receiver => "channel.receiver",
            Part::Slot => "channel.slot",
        }
    }
}

impl Clone for End {
    fn clone(&self) -> End {
        End::new(self.part, &self.ends)
    }
}

impl Drop for End {
    fn drop(&mut self) {
        self.ends.lost.borrow_mut().push_back((self.part, self.ends.channel));
    }
}

impl PartialEq for End {
    fn eq(&self, other: &End) -> bool {
        self.part == other.part && Rc::ptr_eq(&self.ends, &other.ends)
    }
}

impl std::fmt::Debug for End {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?} {}", self.part, self.ends.channel)
    }
}

struct Channel {
    room: usize,
    items: VecDeque<Value>,
    ends: Rc<Ends>,
    /// Set by `drain`. The receiver is still there then, and nothing more is let in.
    closed: bool,
    /// Who waits in `recv`, in `reserve` and in `drain`, in the order they came.
    takers: VecDeque<usize>,
    askers: VecDeque<usize>,
    drainer: Option<usize>,
}

impl Channel {
    fn live(&self, part: Part) -> usize {
        self.ends.live[part as usize].get()
    }

    fn open(&self) -> bool {
        !self.closed && self.live(Part::Receiver) > 0
    }

    fn has_room(&self) -> bool {
        self.open() && self.items.len() + self.live(Part::Slot) < self.room
    }
}

/// `notify` lets one `wait` go on: the oldest there is, or else the next to come. Until then, more of them add nothing.
#[derive(Default)]
struct Signal {
    set: bool,
    waiting: VecDeque<usize>,
}

#[derive(Default)]
pub struct Tasks<'a> {
    /// In the order in which they were started. None is taken out, so a reference to one that is over is noticed.
    all: Vec<Task<'a>>,
    /// Whose turn it is.
    pub(super) me: usize,
    ready: VecDeque<usize>,
    /// Turns since the timers got a look.
    turns: usize,
    seed: Option<u64>,
    /// The one for the items of `par for`s. Compiled they run on threads, and change nothing about whose turn it is.
    items: Option<u64>,
    /// How many `par for`s are inside each other. While there is one, the two seeds have changed places.
    within: usize,
    /// How many `lock` blocks this one is in.
    pub(super) locked: usize,
    clock: Clock,
    now: i128,
    /// By due time and by age.
    timers: BTreeMap<(i128, u64), Timer>,
    set: u64,
    nurseries: Vec<Nursery>,
    channels: Vec<Channel>,
    lost: Rc<RefCell<Lost>>,
    signals: Vec<Signal>,
    /// What tasks wait for in `net`.
    pub(super) asked: Vec<Asked>,
    pub(super) wishes: Wishes,
    /// Who listens on simulated time.
    pub(super) ports: Ports,
    crew: Option<&'a dyn Crew<'a>>,
    threads: usize,
    /// Threads whose task is over.
    idle: Vec<Sender<Baton<'a>>>,
    /// How many calls deep the waiting tasks are together.
    depth: usize,
    pub(super) loops: Vec<Loop>,
    /// The hands of `par for`s that can go on. While there are any, nobody else does.
    hands: Vec<usize>,
    /// Everything ends, one task after the other.
    stopped: Option<Box<Trap>>,
}

impl Tasks<'_> {
    pub fn new() -> Self {
        let first = Task { at: Span::default(), nursery: None, scopes: vec![], given: 0, state: State::Runs, kept: None, waits: 0, thread: None };
        // The first task has had a turn when it does anything.
        Tasks { all: vec![first], turns: 1, ..Tasks::default() }
    }

    /// The time by which new timers are set.
    fn time(&self) -> i128 {
        match self.clock {
            Clock::Virtual => self.now,
            Clock::Real(from) => from.elapsed().as_nanos() as i128,
        }
    }

    /// Whether all tasks end, for a trap.
    pub(super) fn ends(&self) -> bool {
        self.stopped.is_some()
    }

    /// In how many scopes the task stands.
    pub(super) fn stands(&self) -> usize {
        self.all[self.me].scopes.len()
    }

    /// The task leaves all but so many scopes at once. Nothing else is in them.
    pub(super) fn back_to(&mut self, count: usize) {
        for s in self.all[self.me].scopes.split_off(count) {
            if let Scope::Nursery(n) = s {
                self.timers.retain(|_, t| !matches!(t, Timer::Within(m) | Timer::Cleanup(m) if *m == n));
            }
        }
    }

    pub(super) fn is_real(&self) -> bool {
        matches!(self.clock, Clock::Real(_))
    }

    /// Which of `count` things is taken: the first, unless a seed says otherwise.
    fn draw(&mut self, count: usize) -> usize {
        self.seed.as_mut().filter(|_| count > 1).map_or(0, |seed| draw(seed, count))
    }

    /// How many of `count` bytes go at once: all, unless a seed says otherwise.
    pub(super) fn some_of(&mut self, count: usize) -> usize {
        count - self.draw(count)
    }

    fn set_timer(&mut self, due: i128, timer: Timer) {
        self.set += 1;
        self.timers.insert((due, self.set), timer);
    }

    /// Ends the wait that begins now at that time.
    pub(super) fn wake_at(&mut self, due: i128) {
        self.set_timer(due, Timer::Wake(self.me));
    }

    pub(super) fn wish_at(&mut self, due: i128, wish: usize, at: Span) {
        self.set_timer(due, Timer::Wish(wish, at));
    }

    pub(super) fn asks(&mut self, doing: Doing) {
        self.asked.push(Asked { task: self.me, doing });
    }

    /// Whether a task waits for the program to be asked to end.
    pub(super) fn is_asked(&self) -> bool {
        self.asked.iter().any(|a| matches!(a.doing, Doing::Asked))
    }

    /// All who wait get the same.
    pub(super) fn give_wish(&mut self, wish: usize) {
        for a in self.asked.extract_if(.., |a| matches!(a.doing, Doing::Asked)).collect::<Vec<_>>() {
            self.wake(a.task, Given::Value(Value::Variant("proc.wish".into(), wish as _, vec![])));
        }
    }

    pub(super) fn wake(&mut self, task: usize, given: Given) {
        self.all[task].state = State::Ready(given);
        self.ready.push_back(task);
    }

    /// Whether what stands in these scopes is cancelled: by any nursery out to the next shield.
    fn cancelled(&self, scopes: &[Scope]) -> bool {
        scopes.iter().rev().map_while(|s| match s {
            Scope::Nursery(n) => Some(self.nurseries[*n].error.is_some()),
            Scope::Shield => None,
        }).any(|c| c)
    }

    pub(super) fn is_cancelled(&self, task: usize) -> bool {
        self.cancelled(&self.all[task].scopes)
    }

    /// Times the cleanup of each cancelled nursery that `task` keeps waiting in a shield. One that was cancelled with what
    /// is around it needs no time of its own.
    fn limit(&mut self, task: usize) {
        let scopes = &self.all[task].scopes;
        let Some(shield) = scopes.iter().rposition(|s| *s == Scope::Shield) else { return };
        let late = (0..shield).rev().filter_map(|i| match scopes[i] {
            Scope::Nursery(n) if self.nurseries[n].error.is_some() && !self.cancelled(&scopes[..i]) => Some(n),
            Scope::Nursery(_) | Scope::Shield => None,
        });
        for n in late.collect::<Vec<_>>() {
            // All of the five seconds may be used.
            let due = match std::mem::replace(&mut self.nurseries[n].cleanup, Cleanup::Timed) {
                Cleanup::Untimed => self.time() + CLEANUP + 1,
                Cleanup::Late => self.time(),
                Cleanup::Timed => continue,
            };
            self.set_timer(due, Timer::Cleanup(n));
        }
    }

    /// The tasks in what `task` opened from its scope `from` on: each before those of its own nurseries, and otherwise in
    /// the order of their spawn. What a shield covers is left out unless `all`.
    fn below(&self, task: usize, from: usize, all: bool, out: &mut Vec<usize>) {
        for s in &self.all[task].scopes[from..] {
            match s {
                Scope::Nursery(n) => {
                    for t in &self.nurseries[*n].live {
                        out.push(*t);
                        self.below(*t, self.all[*t].given, all, out);
                    }
                }
                Scope::Shield if all => {}
                Scope::Shield => return,
            }
        }
    }

    /// The owner of nursery `n` and the tasks inside it, except for those that a shield covers. `depth` is the place of
    /// `n` among the scopes of its owner.
    fn inside(&self, n: usize) -> (Vec<usize>, usize) {
        let owner = self.nurseries[n].owner;
        let depth = self.all[owner].scopes.iter().position(|s| *s == Scope::Nursery(n)).expect("it is open");
        let mut out = vec![owner];
        self.below(owner, depth, false, &mut out);
        (out, depth)
    }

    /// Whether anyone in nursery `n` stands in a shield there.
    fn cleans(&self, n: usize) -> bool {
        let (tasks, depth) = self.inside(n);
        tasks.iter().any(|t| self.all[*t].scopes[depth..].contains(&Scope::Shield))
    }

    /// The first failure cancels the nursery. Its owner is called back first, and then its tasks.
    fn fail(&mut self, n: usize, error: Value) {
        if self.nurseries[n].error.is_some() {
            return;
        }
        self.nurseries[n].error = Some(error);
        self.timers.retain(|_, t| !matches!(t, Timer::Within(m) if *m == n));
        for task in self.inside(n).0 {
            let State::Waits(wait, _) = self.all[task].state else { continue };
            self.limit(task);
            if !self.is_cancelled(task) {
                continue;
            }
            match wait {
                Wait::Sleep => self.timers.retain(|_, t| !matches!(t, Timer::Wake(i) if *i == task)),
                Wait::Recv(c) => self.channels[c].takers.retain(|t| *t != task),
                Wait::Reserve(c) => self.channels[c].askers.retain(|t| *t != task),
                Wait::Signal(s) => self.signals[s].waiting.retain(|t| *t != task),
                Wait::Drain(_) => unreachable!("`drain` is shielded"),
                // Its tasks are called back themselves, and it still needs them to end.
                Wait::Tasks(_) => continue,
                // Every spawned task starts, so its `spawn` waits for a place under any cancel.
                Wait::Place(_) => continue,
                Wait::Net(_) => self.asked.retain(|a| a.task != task),
                Wait::Proc(_) => {
                    // On simulated time there is only a timer.
                    if self.asked.iter_mut().any(|a| if let Doing::Raising(r) = &mut a.doing { a.task == task && r.leaves() } else { false }) {
                        continue;
                    }
                    self.asked.retain(|a| a.task != task);
                    self.timers.retain(|_, t| !matches!(t, Timer::Wake(i) if *i == task));
                    if !self.is_asked() {
                        self.wishes.leave();
                    }
                }
            }
            self.wake(task, Given::Cancelled);
        }
    }

    /// The last task of `n` has ended, and its block too. That settles what the owner gets, whatever happens until its
    /// turn. A failure of its own counts for more than a cancel from outside.
    fn over(&mut self, n: usize) -> Given {
        self.timers.retain(|_, t| !matches!(t, Timer::Within(m) | Timer::Cleanup(m) if *m == n));
        let owner = self.nurseries[n].owner;
        self.all[owner].scopes.pop();
        if self.nurseries[n].error.is_none() && self.is_cancelled(owner) { Given::Cancelled } else { Given::Value(Value::Unit) }
    }

    /// Takes note of the ends that are gone since the last time, one after the other: what one of them makes possible
    /// happens before the next one counts.
    fn settle(&mut self) {
        while let Some((part, c)) = { let next = self.lost.borrow_mut().pop_front(); next } {
            let count = &self.channels[c].ends.live[part as usize];
            count.set(count.get() - 1);
            self.pass_on(c);
        }
    }

    /// Passes on what became possible in channel `c`.
    fn pass_on(&mut self, c: usize) {
        while let Some((task, given)) = self.next_in(c) {
            self.wake(task, given);
        }
        let channel = &mut self.channels[c];
        if channel.live(Part::Receiver) == 0 {
            // Nobody will take them. They may be ends of channels themselves, and go with the receiver, before what
            // ended after it.
            let later = self.lost.take();
            channel.items.clear();
            self.lost.borrow_mut().extend(later);
        }
    }

    /// Who can go on in channel `c`, and with what.
    fn next_in(&mut self, c: usize) -> Option<(usize, Given)> {
        let channel = &mut self.channels[c];
        if let Some(taker) = channel.takers.front().copied() {
            let item = channel.items.pop_front();
            if item.is_some() || channel.live(Part::Sender) == 0 {
                channel.takers.pop_front();
                return Some((taker, Given::Value(library::option(item))));
            }
        }
        if let Some(asker) = channel.askers.front().copied() {
            if channel.has_room() || !channel.open() {
                channel.askers.pop_front();
                let slot = || Given::Value(Value::End(End::new(Part::Slot, &channel.ends)));
                return Some((asker, if channel.open() { slot() } else { Given::Closed }));
            }
        }
        channel.drainer.take_if(|_| channel.ends.live[Part::Slot as usize].get() == 0).map(|task| (task, Given::Value(Value::Unit)))
    }
}

impl<'a> Interp<'a> {
    // ---- taking turns

    /// An operation of the runtime starts, which is where a cancelled task ends.
    pub(super) fn start(&mut self) -> Run<()> {
        self.tasks.settle();
        if self.tasks.is_cancelled(self.tasks.me) { Err(Leave::Cancel) } else { Ok(()) }
    }

    /// An operation is done without a wait.
    pub(super) fn turn(&mut self) -> Run<()> {
        self.tasks.settle();
        self.tasks.turns += 1;
        if self.tasks.turns < TURNS {
            return Ok(());
        }
        if let Err(trap) = self.check_timers() {
            return Err(self.ends_all(trap));
        }
        self.tasks.wake(self.tasks.me, Given::Value(Value::Unit));
        self.pass().map(drop)
    }

    pub(super) fn wait(&mut self, wait: Wait, at: Span) -> Run<Given> {
        let me = self.tasks.me;
        self.tasks.all[me].state = State::Waits(wait, at);
        self.tasks.limit(me);
        self.pass()
    }

    /// A trap that is no task's own. No isolate ends it.
    fn ends_all(&mut self, trap: Box<Trap>) -> Leave {
        Leave::Trap(self.tasks.stopped.get_or_insert(trap).clone())
    }

    /// How often this task has waited.
    pub(super) fn waited(&self) -> u64 {
        self.tasks.all[self.tasks.me].waits
    }

    /// Lets others go on until it is this task's turn again.
    fn pass(&mut self) -> Run<Given> {
        self.tasks.all[self.tasks.me].waits += 1;
        let isolates = self.steps_out();
        let out = self.passes();
        self.steps_in(isolates);
        out
    }

    fn passes(&mut self) -> Run<Given> {
        let me = self.tasks.me;
        let next = self.next().map_err(|trap| self.ends_all(trap))?;
        if next != me {
            self.switch(next)?;
        }
        if let Some(trap) = &self.tasks.stopped {
            return Err(Leave::Trap(trap.clone()));
        }
        match std::mem::replace(&mut self.tasks.all[me].state, State::Runs) {
            State::Ready(Given::Cancelled) => Err(Leave::Cancel),
            State::Ready(given) => Ok(given),
            State::New(_) | State::Hand(_) | State::Runs | State::Waits(..) | State::Over => unreachable!("only a task that is ready goes on"),
        }
    }

    /// Gives the baton to `next` and waits to get it back.
    fn switch(&mut self, next: usize) -> Run<()> {
        let me = self.tasks.me;
        self.room_for(next).map_err(Leave::Trap)?;
        self.pay(SWITCH);
        let (wake, woken) = channel();
        self.tasks.all[me].thread = Some(wake);
        self.tasks.depth += self.calls.len();
        self.tasks.all[me].kept = Some(Kept {
            base: self.base,
            calls: std::mem::take(&mut self.calls),
            types: std::mem::take(&mut self.types),
            resumes: std::mem::take(&mut self.resumes),
            contracts: self.contracts,
        });
        self.slots.leave(me);
        let hollow = Interp::hollow(self.w, self.p);
        std::mem::replace(self, hollow).go_on(next);
        let Ok(baton) = woken.recv() else { unreachable!("the first task ends last") };
        *self = baton.taken();
        self.tasks.depth -= self.calls.len();
        Ok(())
    }

    /// Whether `next` can have a thread, and what waits enough memory.
    fn room_for(&self, next: usize) -> Result<(), Box<Trap>> {
        let full = |what| Err(self.trap_at(self.tasks.all[next].at, what, Cause::Machine));
        let begins = matches!(self.tasks.all[next].state, State::New(_) | State::Hand(_));
        if begins && self.tasks.idle.is_empty() && self.tasks.threads == THREADS {
            return full(format!("too many tasks wait at once: the interpreter has threads for {THREADS}"));
        }
        let most = DEPTH * self.w.source.project.calls;
        if self.tasks.depth + self.calls.len() > most && self.tasks.stopped.is_none() {
            return full(format!("the stacks are full: the tasks that wait are more than {most} calls deep together"));
        }
        Ok(())
    }

    /// Gives the baton away for good.
    fn go_on(mut self, next: usize) {
        self.load(next);
        let thread = self.tasks.all[next].thread.take().or_else(|| self.tasks.idle.pop());
        let crew = self.tasks.crew.expect("only `played` runs tasks");
        let baton = match thread {
            Some(thread) => return thread.send(Baton(self, held())).unwrap_or_else(|_| unreachable!("it waits for this")),
            None => {
                self.tasks.threads += 1;
                Baton(self, held())
            }
        };
        if !crew.start(Box::new(move || work(baton))) {
            eprintln!("the system has no thread left for another task");
            std::process::exit(2);
        }
    }

    fn load(&mut self, next: usize) {
        let kept = self.tasks.all[next].kept.take().expect("it does not run");
        Kept { base: self.base, calls: self.calls, types: self.types, resumes: self.resumes, contracts: self.contracts } = kept;
        self.slots.come_to(next);
        self.tasks.me = next;
    }

    /// Whose turn is next, or why it is nobody's.
    fn next(&mut self) -> Result<usize, Box<Trap>> {
        if self.tasks.stopped.is_some() {
            // The first task comes last, and with it the end of all that they share.
            return Ok(self.tasks.all.iter().rposition(|t| t.thread.is_some()).unwrap_or(0));
        }
        if !self.tasks.hands.is_empty() {
            let at = self.tasks.draw(self.tasks.hands.len());
            return Ok(self.tasks.hands.swap_remove(at));
        }
        if self.tasks.turns >= TURNS {
            self.check_timers()?;
        }
        while self.tasks.ready.is_empty() {
            // What the network of a test can do takes no time.
            if !self.tasks.is_real() && self.try_all() {
                self.fire()?;
                continue;
            }
            let due = self.tasks.timers.first_key_value().map(|t| t.0.0);
            if due.is_none() && matches!(self.files, Files::Real) && !self.tasks.is_real() && self.tasks.is_asked() {
                // Signals keep real time also with a seed.
                std::thread::sleep(Duration::from_millis(1));
                self.hear();
                continue;
            }
            if due.is_none() && (self.tasks.asked.is_empty() || !self.tasks.is_real()) {
                return Err(self.deadlock());
            }
            match self.tasks.clock {
                Clock::Virtual => self.tasks.now = self.tasks.now.max(due.expect("it is stuck otherwise")),
                Clock::Real(_) => {
                    let left = due.map(|due| Duration::from_nanos((due - self.tasks.time()).clamp(0, u64::MAX.into()) as u64));
                    self.poll(left);
                }
            }
            self.check_timers()?;
        }
        self.tasks.turns += 1;
        let at = self.tasks.draw(self.tasks.ready.len());
        Ok(self.tasks.ready.remove(at).unwrap())
    }

    /// The look at sockets and timers that everyone gets now and then.
    fn check_timers(&mut self) -> Result<(), Box<Trap>> {
        match self.tasks.clock {
            Clock::Virtual => {
                self.try_all();
                self.hear();
            }
            Clock::Real(_) if self.tasks.asked.is_empty() => {}
            Clock::Real(_) => self.poll(Some(Duration::ZERO)),
        }
        self.fire()
    }

    /// Lets every timer go off whose time has come.
    fn fire(&mut self) -> Result<(), Box<Trap>> {
        self.tasks.turns = 0;
        self.tasks.now = self.tasks.time();
        while let Some(first) = self.tasks.timers.first_entry().filter(|t| t.key().0 <= self.tasks.now) {
            match first.remove() {
                Timer::Wake(task) => self.tasks.wake(task, Given::Value(Value::Unit)),
                Timer::Wish(wish, at) => self.wish_due(wish, at)?,
                Timer::Within(n) => self.tasks.fail(n, Value::Variant("timed_out".into(), 0, vec![])),
                Timer::Cleanup(n) if self.tasks.cleans(n) => {
                    let message = format!("this nursery was cancelled, and its cleanup took more than five seconds{}", self.states());
                    return Err(self.trap_at(self.tasks.nurseries[n].at, message, Cause::Program));
                }
                Timer::Cleanup(n) => self.tasks.nurseries[n].cleanup = Cleanup::Late,
            }
        }
        Ok(())
    }

    // ---- what can go wrong

    pub(super) fn trap_at(&self, at: Span, message: String, cause: Cause) -> Box<Trap> {
        Box::new(Trap { at, message, calls: vec![], cause, clause: None })
    }

    /// It is shown where the main task waits.
    fn deadlock(&self) -> Box<Trap> {
        let State::Waits(_, at) = self.tasks.all[0].state else { unreachable!("nothing is ready") };
        self.trap_at(at, format!("deadlock: no task can go on, and nothing is left that could wake one{}", self.states()), Cause::Program)
    }

    /// Every task on a line of its own, with what it does.
    fn states(&self) -> String {
        let name = |t: usize| if t == 0 { "the main task".to_string() } else { format!("task {t}") };
        let mut tasks = vec![0];
        self.tasks.below(0, 0, true, &mut tasks);
        tasks.into_iter().map(|t| {
            let task = &self.tasks.all[t];
            let spawned = if t == 0 { String::new() } else { format!(", spawned at {}", self.w.source.place(task.at)) };
            let does = match task.state {
                State::New(_) | State::Hand(_) | State::Runs | State::Ready(_) => "can go on".to_string(),
                State::Waits(wait, at) => {
                    let holders = if let Wait::Recv(c) = wait { self.senders(c).into_iter().map(name).collect() } else { vec![] };
                    let holders = if holders.is_empty() { String::new() } else { format!("; senders are held by {}", holders.join(", ")) };
                    format!("waits in {} at {}{holders}", wait.words(), self.w.source.place(at))
                }
                State::Over => unreachable!("its nursery has let go of it"),
            };
            format!("\n  {}{spawned}, {does}", name(t))
        }).collect()
    }

    /// The tasks that have a sender of channel `c`.
    fn senders(&self, c: usize) -> Vec<usize> {
        let sends = |end: &End| end.part == Part::Sender && end.ends.channel == c;
        (0..self.tasks.all.len()).filter(|t| self.slots.of(*t).iter().flatten().any(|v| holds(v, &sends))).collect()
    }

    /// The type parameters that the task of the frame at `base` keeps.
    pub(super) fn types_of(&self, base: usize) -> &[(usize, HashMap<String, Ty>)] {
        if self.slots.owns(base) { &self.types } else { self.tasks.all[Stack::task(base)].kept.as_ref().map_or(&[], |k| &k.types) }
    }

    // ---- nurseries

    pub(super) fn nursery(&mut self, name: usize, size: Option<usize>, within: Option<&Ex>, body: &Block, at: Span) -> Run<Result<Value, Value>> {
        let within = within.map(|d| self.number(d)).transpose()?;
        let (me, n) = (self.tasks.me, self.tasks.nurseries.len());
        self.tasks.nurseries.push(Nursery { at, owner: me, live: BTreeSet::new(), free: size.unwrap_or(usize::MAX), error: None, cleanup: Cleanup::Untimed });
        if let Some(d) = within {
            let due = self.tasks.time() + nanoseconds(&d).max(0);
            self.tasks.set_timer(due, Timer::Within(n));
        }
        self.slots[self.base + name] = Some(Value::Id(n));
        self.tasks.all[me].scopes.push(Scope::Nursery(n));
        let mut out = self.block(body);
        self.tasks.settle();
        out = match out {
            Err(Leave::Trap(t)) => return Err(Leave::Trap(t)),
            Err(Leave::Fail(error)) => {
                self.tasks.fail(n, error);
                Ok(Value::Unit)
            }
            out => out,
        };
        if !self.tasks.nurseries[n].live.is_empty() {
            self.wait(Wait::Tasks(n), at)?;
        } else if let Given::Cancelled = self.tasks.over(n) {
            return Err(Leave::Cancel);
        } else {
            self.turn()?;
        }
        match self.tasks.nurseries[n].error.take() {
            Some(error) => Ok(Err(error)),
            None => out.map(Ok),
        }
    }

    pub(super) fn spawn(&mut self, nursery: usize, task: &Ex, waits: bool, at: Span) -> Run<()> {
        let Value::Closure(base, closure, moved) = self.eval(task)? else { unreachable!("`spawn` takes a closure") };
        let Some(Value::Id(n)) = self.slots[self.base + nursery] else { unreachable!("the nursery is open") };
        // SAFETY: as in `apply`.
        let ExKind::Closure { body, .. } = &unsafe { &*closure }.kind else { unreachable!() };
        self.tasks.settle();
        // `await spawn` takes a place first, which is a turn also where it need not wait. No cancel ends that. Only the
        // block of the nursery asks, since no task can name it.
        if self.tasks.nurseries[n].free == 0 {
            self.wait(Wait::Place(n), at)?;
        } else {
            self.tasks.nurseries[n].free -= 1;
            if waits {
                self.turn()?;
            }
        }
        let id = self.tasks.all.len();
        let frame = self.frame(base, unsafe { &*closure }, moved);
        let first = self.slots.add(id, frame);
        let types = self.types_at(base).map(|t| (first, t.clone())).into_iter().collect();
        let kept = Kept { base: first, calls: self.calls.last().copied().into_iter().collect(), types, resumes: vec![], contracts: Contracts::Checked };
        // It stands in its nursery, wherever this task stands.
        let around = &self.tasks.all[self.tasks.nurseries[n].owner].scopes;
        let scopes = around[..=around.iter().position(|s| *s == Scope::Nursery(n)).unwrap()].to_vec();
        self.tasks.all.push(Task { at: task.at, nursery: Some(n), given: scopes.len(), scopes, state: State::New(body), kept: Some(kept), waits: 0, thread: None });
        self.tasks.nurseries[n].live.insert(id);
        self.tasks.ready.push_back(id);
        // The task has started, and now the cancel of this one counts.
        if waits && self.tasks.is_cancelled(self.tasks.me) {
            return Err(Leave::Cancel);
        }
        Ok(())
    }

    /// Runs the task whose turn it is from its beginning to its end.
    fn live(&mut self) {
        let me = self.tasks.me;
        let body = match std::mem::replace(&mut self.tasks.all[me].state, State::Runs) {
            State::New(body) => body,
            State::Hand(l) => return self.lend_hand(l),
            State::Runs | State::Waits(..) | State::Ready(_) | State::Over => unreachable!("it has begun"),
        };
        let first = self.base;
        // SAFETY: as in `apply`.
        let out = self.block(unsafe { &*body });
        let error = match out {
            Err(Leave::Trap(t)) => {
                self.tasks.stopped.get_or_insert(t);
                None
            }
            Err(Leave::Fail(error)) => Some(error),
            // What it is worth goes nowhere.
            Ok(_) | Err(Leave::Return(_) | Leave::Cancel) => None,
            Err(Leave::Stop | Leave::Break | Leave::Continue) => unreachable!("a closure ends its own exits"),
        };
        self.slots.truncate(first);
        self.tasks.settle();
        let task = &mut self.tasks.all[me];
        task.state = State::Over;
        let n = task.nursery.expect("the first task does not begin here");
        if let Some(error) = error {
            self.tasks.fail(n, error);
        }
        let nursery = &mut self.tasks.nurseries[n];
        nursery.live.remove(&me);
        self.tasks.all[me].scopes = vec![];
        let owner = nursery.owner;
        // The place passes on to the `spawn` that waits for it.
        if matches!(self.tasks.all[owner].state, State::Waits(Wait::Place(m), _) if m == n) {
            return self.tasks.wake(owner, Given::Value(Value::Unit));
        }
        nursery.free += 1;
        if nursery.live.is_empty() && matches!(self.tasks.all[owner].state, State::Waits(Wait::Tasks(m), _) if m == n) {
            let given = self.tasks.over(n);
            self.tasks.wake(owner, given);
        }
    }

    // ---- hands of a `par for`

    /// Whether a seed decides who goes on, and there is room for more hands.
    pub(super) fn has_hands(&self) -> bool {
        self.tasks.seed.is_some() && self.tasks.locked == 0 && self.tasks.hands.len() < HANDS
    }

    pub(super) fn begin_items(&mut self) {
        if self.tasks.within == 0 {
            std::mem::swap(&mut self.tasks.seed, &mut self.tasks.items);
        }
        self.tasks.within += 1;
    }

    pub(super) fn end_items(&mut self) {
        self.tasks.within -= 1;
        if self.tasks.within == 0 {
            std::mem::swap(&mut self.tasks.seed, &mut self.tasks.items);
        }
    }

    pub(super) fn some_hands(&mut self) -> usize {
        self.tasks.draw(HANDS)
    }

    /// Another hand for loop `l`, which stands where this one does.
    pub(super) fn hire(&mut self, l: usize) {
        let id = self.tasks.all.len();
        let first = self.slots.add(id, vec![]);
        let kept = Kept { base: first, calls: self.calls.clone(), types: vec![], resumes: vec![], contracts: self.contracts };
        let Task { at, ref scopes, .. } = self.tasks.all[self.tasks.me];
        let scopes = scopes.clone();
        self.tasks.all.push(Task { at, nursery: None, given: scopes.len(), scopes, state: State::Hand(l), kept: Some(kept), waits: 0, thread: None });
        self.tasks.hands.push(id);
    }

    /// The whole life of a hand.
    fn lend_hand(&mut self, l: usize) {
        if let Err(Leave::Trap(t)) = self.work_on(l) {
            self.tasks.stopped.get_or_insert(t);
        }
        self.tasks.loops[l].hands -= 1;
        self.tasks.all[self.tasks.me].state = State::Over;
    }

    /// Any hand may go on here, this one too.
    pub(super) fn any_hand(&mut self) -> Run<()> {
        // While a mutex is held, a hand that wants it could not go on.
        if self.tasks.hands.is_empty() || self.tasks.locked > 0 {
            return Ok(());
        }
        let me = self.tasks.me;
        self.tasks.all[me].state = State::Ready(Given::Value(Value::Unit));
        self.tasks.hands.push(me);
        self.pass().map(drop)
    }

    /// Before each step on an atomic: what other hands do may come in between, now and then.
    pub(super) fn between(&mut self) -> Run<()> {
        if self.tasks.hands.is_empty() || self.tasks.draw(OFTEN) > 0 { Ok(()) } else { self.any_hand() }
    }

    /// After a trap in the first task the others end too, so that their threads do.
    pub(super) fn stop(&mut self, trap: &Trap) {
        self.tasks.stopped.get_or_insert_with(|| Box::new(trap.clone()));
        if self.tasks.all.iter().any(|t| t.thread.is_some()) {
            let _ = self.pass();
        }
    }

    // ---- cleanup, and what one waits for

    /// Runs `run` where nothing from outside cancels it.
    pub(super) fn shielded<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let me = self.tasks.me;
        self.tasks.all[me].scopes.push(Scope::Shield);
        let out = run(self);
        self.tasks.all[me].scopes.pop();
        out
    }

    pub(super) fn sleep(&mut self, d: &Value, at: Span) -> Run<()> {
        self.start()?;
        let d = nanoseconds(d);
        if d <= 0 {
            return self.turn();
        }
        let due = self.tasks.time() + d;
        self.tasks.wake_at(due);
        self.wait(Wait::Sleep, at).map(drop)
    }

    /// Nanoseconds since the program began.
    pub(super) fn now(&self) -> i128 {
        self.tasks.time()
    }

    /// The date, in nanoseconds since 1970.
    pub(super) fn wall(&self) -> i128 {
        if self.tasks.is_real() { since_1970(std::time::SystemTime::now()) } else { self.began + self.now() }
    }

    pub(super) fn signal(&mut self) -> Value {
        self.tasks.signals.push(Signal::default());
        Value::Signal(self.tasks.signals.len() - 1)
    }

    pub(super) fn notify(&mut self, s: usize) {
        self.tasks.settle();
        match self.tasks.signals[s].waiting.pop_front() {
            Some(task) => self.tasks.wake(task, Given::Value(Value::Unit)),
            None => self.tasks.signals[s].set = true,
        }
    }

    pub(super) fn wait_for(&mut self, s: usize, at: Span) -> Run<()> {
        self.start()?;
        if std::mem::take(&mut self.tasks.signals[s].set) {
            return self.turn();
        }
        self.tasks.signals[s].waiting.push_back(self.tasks.me);
        self.wait(Wait::Signal(s), at).map(drop)
    }

    /// Both ends of a new channel.
    pub(super) fn channel(&mut self, room: usize) -> [Value; 2] {
        let ends = Rc::new(Ends { channel: self.tasks.channels.len(), live: Default::default(), lost: self.tasks.lost.clone() });
        let both = [Part::Sender, Part::Receiver].map(|part| Value::End(End::new(part, &ends)));
        self.tasks.channels.push(Channel { room, items: VecDeque::new(), ends, closed: false, takers: VecDeque::new(), askers: VecDeque::new(), drainer: None });
        both
    }

    fn channel_of(&self, v: &Value) -> usize {
        match self.own(v.clone()) {
            Value::End(end) => end.ends.channel,
            _ => unreachable!("an end of a channel"),
        }
    }

    /// Room for one item, or nothing when no receiver is left.
    pub(super) fn reserve(&mut self, tx: &Value, at: Span) -> Run<Option<Value>> {
        self.start()?;
        let c = self.channel_of(tx);
        let channel = &mut self.tasks.channels[c];
        if channel.has_room() || !channel.open() {
            let slot = channel.open().then(|| Value::End(End::new(Part::Slot, &channel.ends)));
            self.turn()?;
            return Ok(slot);
        }
        channel.askers.push_back(self.tasks.me);
        match self.wait(Wait::Reserve(c), at)? {
            Given::Value(slot) => Ok(Some(slot)),
            Given::Closed => Ok(None),
            Given::Failed(_) | Given::Cancelled => unreachable!("it closes, and `pass` ends a cancelled task"),
        }
    }

    /// Puts an item in and uses up what it came with: the slot, or a look at the sender.
    pub(super) fn put(&mut self, by: Value, item: Value) {
        self.tasks.settle();
        let c = self.channel_of(&by);
        self.tasks.channels[c].items.push_back(item);
        drop(by);
        self.tasks.settle();
    }

    pub(super) fn offer(&mut self, tx: Value, item: Value) -> bool {
        self.tasks.settle();
        let room = self.tasks.channels[self.channel_of(&tx)].has_room();
        if room {
            // A sender that is only lent goes nowhere, but a look at it counts as a change.
            self.put(self.own(tx), item);
        }
        room
    }

    pub(super) fn found_now(&mut self, rx: &Value) -> Value {
        self.tasks.settle();
        let c = self.channel_of(rx);
        let channel = &mut self.tasks.channels[c];
        let (which, parts) = match channel.items.pop_front() {
            Some(item) => (0, vec![item]),
            None if channel.live(Part::Sender) > 0 => (1, vec![]),
            None => (2, vec![]),
        };
        self.tasks.pass_on(c);
        Value::Variant("channel.next".into(), which, parts)
    }

    pub(super) fn recv(&mut self, rx: &Value, at: Span) -> Run<Value> {
        self.start()?;
        let c = self.channel_of(rx);
        let channel = &mut self.tasks.channels[c];
        let item = channel.items.pop_front();
        if item.is_some() || channel.live(Part::Sender) == 0 {
            self.tasks.pass_on(c);
            self.turn()?;
            return Ok(library::option(item));
        }
        channel.takers.push_back(self.tasks.me);
        match self.wait(Wait::Recv(c), at)? {
            Given::Value(item) => Ok(item),
            Given::Failed(_) | Given::Closed | Given::Cancelled => unreachable!("`recv` ends in an option"),
        }
    }

    /// Closes a channel, and hands `f` what is in it once nobody can put in more.
    pub(super) fn drain(&mut self, rx: &Value, f: &Value, at: Span) -> Run<()> {
        self.tasks.settle();
        let c = self.channel_of(rx);
        self.tasks.channels[c].closed = true;
        self.tasks.pass_on(c);
        if self.tasks.channels[c].live(Part::Slot) > 0 {
            self.tasks.channels[c].drainer = Some(self.tasks.me);
            self.wait(Wait::Drain(c), at)?;
        } else {
            self.turn()?;
        }
        while let Some(item) = self.tasks.channels[c].items.pop_front() {
            let _ = self.apply(f, vec![item])?;
        }
        Ok(())
    }
}

/// What a thread does: one new task after the other.
fn work(baton: Baton) {
    let mut cx = baton.taken();
    loop {
        let next = alone_or_out(|| {
            cx.live();
            cx.next().or_else(|trap| {
                cx.tasks.stopped = Some(trap);
                cx.next()
            }).unwrap_or_else(|_| unreachable!("the others end now"))
        });
        if matches!(cx.tasks.all[next].state, State::New(_) | State::Hand(_)) {
            cx.load(next);
            continue;
        }
        let (wake, woken) = channel();
        cx.tasks.idle.push(wake);
        cx.go_on(next);
        // Nobody holds the other end any more once the program is over.
        let Ok(baton) = woken.recv() else { return };
        cx = baton.taken();
    }
}

/// The next number of a seed, below `count`. The runtime of compiled programs counts in the same way.
fn draw(seed: &mut u64, count: usize) -> usize {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    ((*seed >> 33) % count as u64) as usize
}

pub(super) fn since_1970(t: std::time::SystemTime) -> i128 {
    t.duration_since(std::time::UNIX_EPOCH).map_or_else(|e| -(e.duration().as_nanos() as i128), |d| d.as_nanos() as i128)
}

fn nanoseconds(d: &Value) -> i128 {
    match d {
        Value::Int(n, _) => *n,
        _ => unreachable!("a duration is a number"),
    }
}

/// Whether there is an end of a channel in a value that is `like` this.
pub fn holds(v: &Value, like: &dyn Fn(&End) -> bool) -> bool {
    match v {
        Value::End(end) => like(end),
        Value::List(vs) | Value::Buf(vs, _) | Value::Struct(_, vs) | Value::Variant(_, _, vs) | Value::Closure(_, _, vs) => vs.iter().any(|v| holds(v, like)),
        Value::OneOf(_, v) => holds(v, like),
        Value::Map(m) => m.entries.iter().flatten().any(|(_, v)| holds(v, like)),
        Value::Pool(vs) => vs.iter().flat_map(|s| &s.1).any(|v| holds(v, like)),
        Value::Unit | Value::Int(..) | Value::Float(..) | Value::Bool(_) | Value::Str(_) | Value::Embedded(_) | Value::Id(_) | Value::Handle(..) | Value::File(_) | Value::Signal(_) | Value::Numbers(_) | Value::Atomic(_)
        | Value::Range(..) | Value::Ref(_) | Value::Two(_) | Value::Nothing | Value::Fn(_) => false,
    }
}
