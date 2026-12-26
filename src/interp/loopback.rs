//! The network of a program on simulated time: one computer that has only itself to talk to. Nobody waits in here. Each
//! operation is tried whenever the runtime looks, until it has happened. `src/net.h` has the same for compiled programs,
//! and takes the same numbers from a seed.

use super::net::{Asked, Doing, Sends, Why, halves, host_and_port, net_error, next_of};
use super::tasks::Given;
use super::*;
use std::collections::{BTreeMap, VecDeque};
use std::io::ErrorKind;

/// The bytes that fit into one direction of a connection before they are read.
const ROOM: usize = 64 << 10;
/// So many connections wait at a listener. The next `connect` waits too.
const BACKLOG: usize = 128;
/// All names of the computer.
const HOSTS: &[&str] = &["localhost", "127.0.0.1", "0.0.0.0", "::1", "::"];
/// What port 0 is given, one after the other.
const PORTS: std::ops::RangeInclusive<u16> = 49152..=65535;

/// The listener at each port, and how many ports were given.
#[derive(Default)]
pub struct Ports {
    listeners: BTreeMap<u16, usize>,
    given: usize,
}

/// One end of a connection.
pub struct End {
    other: usize,
    unread: VecDeque<u8>,
    /// The other end was closed before it had read everything.
    cut: bool,
    pub(super) sends: Sends,
}

pub enum Tried {
    /// It cannot go on yet.
    Waits(Doing),
    /// A part of it is done.
    Moved(Doing),
    Ended(Result<Value, Why>),
}
use Tried::*;

fn failed(kind: ErrorKind) -> Tried {
    Ended(Err(std::io::Error::from(kind).into()))
}

impl Interp<'_> {
    /// Tries every operation once, in the order in which they began, and says whether anything came of it.
    pub(super) fn try_all(&mut self) -> bool {
        let mut any = false;
        for Asked { task, doing } in std::mem::take(&mut self.tasks.asked) {
            let tried = self.tried(doing);
            any |= !matches!(tried, Waits(_));
            match tried {
                Waits(doing) | Moved(doing) => self.tasks.asked.push(Asked { task, doing }),
                Ended(done) => self.tasks.wake(task, done.map_or_else(|why| Given::Failed(net_error(why)), Given::Value)),
            }
        }
        any
    }

    fn tried(&mut self, doing: Doing) -> Tried {
        if let Some(done) = self.no_more(&doing) {
            return Ended(done.map(|()| Value::Unit));
        }
        match doing {
            Doing::Calling(ref address, listens) => {
                let Some((host, port)) = host_and_port(address).filter(|a| listens || a.1 != 0) else { return Ended(Err(Why::BadAddress)) };
                if !HOSTS.contains(&host) {
                    return Ended(Err(Why::UnknownHost));
                }
                if listens { self.listens(port) } else { self.connects(port).unwrap_or(Waits(doing)) }
            }
            Doing::Accepting(l) => {
                let Open::Port(_, waiting) = &mut self.open[l] else { unreachable!("an open listener") };
                waiting.pop_front().map_or(Waits(doing), |c| Ended(Ok(halves(c))))
            }
            Doing::Reading(c, most) => match self.arrived(c, most) {
                Err(waits) => if waits { Waits(doing) } else { failed(ErrorKind::ConnectionReset) },
                Ok(bytes) => Ended(Ok(Value::List(bytes.into_iter().map(|b| Value::Int(b.into(), int_kind("u8"))).collect()))),
            },
            Doing::ReadingAll(c, limit, mut all) => match self.arrived(c, next_of(limit, &all)) {
                Err(waits) => if waits { Waits(Doing::ReadingAll(c, limit, all)) } else { failed(ErrorKind::ConnectionReset) },
                Ok(bytes) if bytes.is_empty() => String::from_utf8(all).map_or_else(|_| failed(ErrorKind::InvalidData), |s| Ended(Ok(Value::Str(s)))),
                Ok(bytes) => {
                    all.extend(bytes);
                    if all.len() > limit { Ended(Err(Why::TooMuch)) } else { Moved(Doing::ReadingAll(c, limit, all)) }
                }
            },
            Doing::Writing(c, bytes, from) => self.goes_out(c, bytes, from),
            Doing::Finishing(c) if matches!(self.open[c], Open::End(End { cut: true, .. })) => failed(ErrorKind::ConnectionReset),
            Doing::Finishing(c) => {
                *self.sends(c) = Sends::NoMore;
                Ended(Ok(Value::Unit))
            }
            Doing::Asked => Waits(Doing::Asked),
            Doing::Opening(..) | Doing::Raising(_) => unreachable!("only on real time"),
        }
    }

    fn listens(&mut self, port: u16) -> Tried {
        let port = if port > 0 { port } else {
            let count = PORTS.len();
            let from = self.tasks.ports.given;
            let next = |i| PORTS.start() + ((from + i) % count) as u16;
            let Some(i) = (0..count).find(|i| !self.tasks.ports.listeners.contains_key(&next(*i))) else { return failed(ErrorKind::AddrNotAvailable) };
            self.tasks.ports.given = from + i + 1;
            next(i)
        };
        if self.tasks.ports.listeners.contains_key(&port) {
            return failed(ErrorKind::AddrInUse);
        }
        self.tasks.ports.listeners.insert(port, self.open.len());
        Ended(Ok(self.socket(Open::Port(port, VecDeque::new()))))
    }

    /// Nothing while the listener has no room.
    fn connects(&mut self, port: u16) -> Option<Tried> {
        let Some(l) = self.tasks.ports.listeners.get(&port) else { return Some(failed(ErrorKind::ConnectionRefused)) };
        let near = self.open.len();
        let Open::Port(_, waiting) = &mut self.open[*l] else { unreachable!("an open listener") };
        if waiting.len() == BACKLOG {
            return None;
        }
        waiting.push_back(near + 1);
        for other in [near + 1, near] {
            self.open.push(Open::End(End { other, unread: VecDeque::new(), cut: false, sends: Sends::More }));
        }
        Some(Ended(Ok(halves(near))))
    }

    /// Some of what arrived, or nothing when no more will. Otherwise whether it is worth waiting.
    fn arrived(&mut self, c: usize, most: usize) -> Result<Vec<u8>, bool> {
        let Open::End(end) = &self.open[c] else { unreachable!("an open connection") };
        if end.cut {
            return Err(false);
        }
        if end.unread.is_empty() && matches!(&self.open[end.other], Open::End(End { sends: Sends::More | Sends::CutOff, .. })) {
            return Err(true);
        }
        let count = self.tasks.some_of(end.unread.len().min(most));
        let Open::End(end) = &mut self.open[c] else { unreachable!("as above") };
        Ok(end.unread.drain(..count).collect())
    }

    fn goes_out(&mut self, c: usize, bytes: Vec<u8>, from: usize) -> Tried {
        if from == bytes.len() {
            return Ended(Ok(Value::Unit));
        }
        let Open::End(End { other, cut: false, .. }) = self.open[c] else { return failed(ErrorKind::ConnectionReset) };
        let Open::End(End { unread, .. }) = &mut self.open[other] else { return failed(ErrorKind::BrokenPipe) };
        let fits = (bytes.len() - from).min(ROOM - unread.len());
        if fits == 0 {
            return Waits(Doing::Writing(c, bytes, from));
        }
        let to = from + self.tasks.some_of(fits);
        unread.extend(&bytes[from..to]);
        let ended = to == bytes.len();
        *self.sends(c) = if ended { Sends::More } else { Sends::CutOff };
        if ended { Ended(Ok(Value::Unit)) } else { Moved(Doing::Writing(c, bytes, to)) }
    }

    /// Closes a socket of either kind.
    pub(super) fn hang_up(&mut self, i: usize) {
        match std::mem::replace(&mut self.open[i], Open::Closed) {
            Open::Port(port, waiting) => {
                self.tasks.ports.listeners.remove(&port);
                for c in waiting {
                    let Open::End(end) = std::mem::replace(&mut self.open[c], Open::Closed) else { unreachable!("nobody has it") };
                    self.cut(end.other);
                }
            }
            Open::End(end) if !end.unread.is_empty() => self.cut(end.other),
            Open::End(_) | Open::Listener(_) | Open::Conn(..) => {}
            Open::Reading(_) | Open::Writing(_) | Open::Appending(_) | Open::Child(_) | Open::Closed => unreachable!("an open socket"),
        }
    }

    /// What was on its way there is lost, as a system may lose it.
    fn cut(&mut self, i: usize) {
        if let Open::End(end) = &mut self.open[i] {
            end.cut = true;
            end.unread.clear();
        }
    }
}
