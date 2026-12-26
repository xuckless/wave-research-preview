//! Sockets, as `src/io.h` has them for compiled programs, in the simplest way that is right: they never block, and `poll`
//! waits for all of them at once. So nothing but this file has a socket or its bytes while a task waits, and whoever is
//! called back can go at once. What the system only does while it blocks, looking up names and connecting, a thread does,
//! which is left to itself when nobody waits for it any more.

use super::tasks::{Given, Wait};
use super::*;
use std::ffi::{c_int, c_short};
use std::io::{Error, ErrorKind, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream, ToSocketAddrs};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::net::UnixStream;
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

#[repr(C)]
pub(super) struct Polled {
    pub fd: c_int,
    pub events: c_short,
    pub revents: c_short,
}
pub(super) const POLLIN: c_short = 1;
pub(super) const POLLOUT: c_short = 4;

#[cfg(target_os = "macos")]
type Count = std::ffi::c_uint;
#[cfg(not(target_os = "macos"))]
type Count = std::ffi::c_ulong;

unsafe extern "C" {
    pub(super) fn poll(all: *mut Polled, count: Count, milliseconds: c_int) -> c_int;
}

/// As much as is read at once. A program may ask for less.
const READS: usize = 64 << 10;
/// Errors that have no kind in Rust and the same number on every system that Wave compiles for.
pub(super) const FULL_SYSTEM: i32 = 23;
pub(super) const FULL_PROCESS: i32 = 24;
/// Where the system has no room for a socket's bytes.
const NO_ROOM: i32 = if cfg!(target_os = "macos") { 55 } else { 105 };

/// Why an operation failed.
pub enum Why {
    System(Error),
    BadAddress,
    UnknownHost,
    TooMuch,
}

impl From<Error> for Why {
    fn from(e: Error) -> Why {
        Why::System(e)
    }
}

/// The variants of `net_err` in `std.wave`, in order.
pub(super) fn net_error(why: Why) -> Value {
    use ErrorKind as K;
    let (i, parts) = match &why {
        Why::BadAddress => (0, vec![]),
        Why::UnknownHost => (1, vec![]),
        Why::TooMuch => (9, vec![]),
        Why::System(e) => match (e.kind(), e.raw_os_error()) {
            (_, Some(FULL_PROCESS | FULL_SYSTEM | NO_ROOM)) => (7, vec![]),
            (K::ConnectionRefused, _) => (2, vec![]),
            (K::HostUnreachable | K::NetworkUnreachable | K::NetworkDown | K::TimedOut, _) => (3, vec![]),
            (K::ConnectionReset | K::BrokenPipe | K::NotConnected | K::ConnectionAborted, _) => (4, vec![]),
            (K::AddrInUse, _) => (5, vec![]),
            (K::PermissionDenied, _) => (6, vec![]),
            (K::AddrNotAvailable | K::OutOfMemory, _) => (7, vec![]),
            (K::InvalidData, _) => (8, vec![]),
            (_, n) => (10, vec![Value::Int(n.unwrap_or(0).into(), int_kind("i64"))]),
        },
    };
    Value::Variant("net_err".into(), i, parts)
}

/// What the writing half of a connection may still do.
#[derive(Clone, Copy, PartialEq)]
pub enum Sends {
    More,
    /// By `finish`.
    NoMore,
    /// A part of a `write` went out and the rest did not. Whatever came next would be read as that rest.
    CutOff,
}

/// What a task waits for. A socket is named by its place among what is open.
pub enum Doing {
    /// To `listen` at this address, or else to `connect`. On simulated time that takes no thread.
    Calling(String, bool),
    /// A thread does it, and ends the other end of the first when it has sent the result.
    Opening(UnixStream, Receiver<Result<Open, Why>>),
    Accepting(usize),
    Reading(usize, usize),
    /// How much is not too much, and what has come.
    ReadingAll(usize, usize, Vec<u8>),
    /// The bytes, and how many of them went out.
    Writing(usize, Vec<u8>, usize),
    Finishing(usize),
    /// A function of `proc`.
    Raising(proc::Raising),
    /// For the program to be asked to end.
    Asked,
}

pub struct Asked {
    pub task: usize,
    pub doing: Doing,
}

/// Splits `host:port`. An address that has colons itself stands in brackets.
pub(super) fn host_and_port(s: &str) -> Option<(&str, u16)> {
    let (host, port) = s.rsplit_once(':')?;
    let inner = host.strip_prefix('[').and_then(|h| h.strip_suffix(']'));
    let digits = (1..=5).contains(&port.len()) && port.bytes().all(|b| b.is_ascii_digit());
    let host = inner.or((!host.contains(':')).then_some(host))?;
    (digits && !host.is_empty() && host.len() < 1025 && !host.contains('\0')).then(|| Some((host, port.parse().ok()?)))?
}

/// How much a `read_all` asks for next: one byte past its limit, to know whether there is one.
pub(super) fn next_of(limit: usize, all: &[u8]) -> usize {
    (limit - all.len()).saturating_add(1).min(READS)
}

/// The `net.conn` with this number.
pub(super) fn halves(i: usize) -> Value {
    Value::Struct("net.conn".into(), vec![Value::File(i), Value::File(i)])
}

fn listener(at: (&str, u16)) -> Result<Open, Why> {
    let addresses: Vec<_> = at.to_socket_addrs().map_err(|_| Why::UnknownHost)?.collect();
    let l = TcpListener::bind(&addresses[..]).map_err(|e| if e.kind() == ErrorKind::AddrNotAvailable { Why::BadAddress } else { e.into() })?;
    l.set_nonblocking(true)?;
    Ok(Open::Listener(l))
}

fn connection(at: (&str, u16)) -> Result<Open, Why> {
    let addresses: Vec<_> = at.to_socket_addrs().map_err(|_| Why::UnknownHost)?.collect();
    Ok(taken(TcpStream::connect(&addresses[..])?)?)
}

/// Without delay, as a small message would wait for the answer to the one before. Whether that worked does not matter.
fn taken(c: TcpStream) -> std::io::Result<Open> {
    let _ = c.set_nodelay(true);
    c.set_nonblocking(true)?;
    Ok(Open::Conn(c, Sends::More))
}

impl Interp<'_> {
    pub(super) fn net_call(&mut self, name: &str, args: &[Value], at: Span) -> Run<Result<Value, Value>> {
        // Both halves of a connection have the number of the whole.
        let number = |cx: &Interp| match cx.own(args[0].clone()) {
            Value::File(i) => i,
            Value::Struct(_, halves) => match halves[..] {
                [Value::File(i), _] => i,
                _ => unreachable!("a connection"),
            },
            _ => unreachable!("a socket"),
        };
        let doing = match name {
            "port" => {
                let port = match &self.open[number(self)] {
                    Open::Listener(l) => l.local_addr().map_or(0, |a| a.port()),
                    Open::Port(port, _) => *port,
                    Open::Conn(..) | Open::End(_) | Open::Reading(_) | Open::Writing(_) | Open::Appending(_) | Open::Child(_) | Open::Closed => unreachable!("an open listener"),
                };
                return Ok(Ok(Value::Int(port.into(), int_kind("i64"))));
            }
            "close" => {
                self.hang_up(number(self));
                self.turn()?;
                return Ok(Ok(Value::Unit));
            }
            "read" => match self.own(args[1].clone()) {
                Value::Int(most @ 1.., _) => Doing::Reading(number(self), most as usize),
                Value::Int(most, _) => return self.trap(at, format!("`net.read` asks for at least one byte, not for {most}")),
                _ => unreachable!("a number"),
            },
            "accept" => Doing::Accepting(number(self)),
            "read_all" => match self.own(args[1].clone()) {
                Value::Int(limit @ 0.., _) => Doing::ReadingAll(number(self), limit as usize, vec![]),
                Value::Int(limit, _) => return self.trap(at, format!("the limit of `net.read_all` is {limit} bytes")),
                _ => unreachable!("a number"),
            },
            "write" => Doing::Writing(number(self), self.bytes(&args[1]), 0),
            "finish" => Doing::Finishing(number(self)),
            "listen" | "connect" if !self.tasks.is_real() => Doing::Calling(self.text(&args[0]).to_string(), name == "listen"),
            "listen" | "connect" => {
                self.start()?;
                let (address, listens) = (self.text(&args[0]).to_string(), name == "listen");
                if host_and_port(&address).is_none_or(|a| !listens && a.1 == 0) {
                    self.turn()?;
                    return Ok(Err(net_error(Why::BadAddress)));
                }
                let (Ok((ours, theirs)), (done, result)) = (UnixStream::pair(), channel()) else { return Ok(Err(net_error(Error::last_os_error().into()))) };
                let work = move || {
                    let at = host_and_port(&address).expect("it was looked at above");
                    // Where nobody waits any more, what was opened is closed again here.
                    let _ = done.send(if listens { listener(at) } else { connection(at) });
                    drop(theirs);
                };
                if std::thread::Builder::new().spawn(work).is_err() {
                    return self.trap(at, "the system has no thread left for a call that blocks".into());
                }
                Doing::Opening(ours, result)
            }
            _ => unreachable!("net.{name} is declared in std.wave but not written here"),
        };
        self.start()?;
        // It has not to wait for the system.
        let doing = match if self.tasks.is_real() { self.at_once(doing) } else { Err(doing) } {
            Err(doing) => doing,
            Ok(done) => {
                self.turn()?;
                return Ok(done.map(|()| Value::Unit).map_err(net_error));
            }
        };
        self.tasks.asked.push(Asked { task: self.tasks.me, doing });
        let name = ["listen", "connect", "accept", "read", "read_all", "write", "finish"].into_iter().find(|n| *n == name).unwrap();
        Ok(match self.wait(Wait::Net(name), at)? {
            Given::Value(v) => {
                self.takes_over(&v);
                Ok(v)
            }
            Given::Failed(e) => Err(e),
            Given::Closed | Given::Cancelled => unreachable!("only a channel closes, and `pass` ends a cancelled task"),
        })
    }

    /// What an operation that begins on a half that sends no more gives. To finish twice changes nothing.
    pub(super) fn no_more(&mut self, doing: &Doing) -> Option<Result<(), Why>> {
        let (Doing::Writing(i, _, 0) | Doing::Finishing(i)) = doing else { return None };
        match (*self.sends(*i), doing) {
            (Sends::More, _) => None,
            (Sends::NoMore, Doing::Finishing(_)) => Some(Ok(())),
            (Sends::NoMore | Sends::CutOff, _) => Some(Err(Error::from(ErrorKind::BrokenPipe).into())),
        }
    }

    pub(super) fn sends(&mut self, i: usize) -> &mut Sends {
        match &mut self.open[i] {
            Open::Conn(_, sends) => sends,
            Open::End(end) => &mut end.sends,
            Open::Reading(_) | Open::Writing(_) | Open::Appending(_) | Open::Listener(_) | Open::Port(..) | Open::Child(_) | Open::Closed => unreachable!("an open connection"),
        }
    }

    /// The result of what the system never waits for, or the operation back.
    fn at_once(&mut self, doing: Doing) -> Result<Result<(), Why>, Doing> {
        if let Some(done) = self.no_more(&doing) {
            return Ok(done);
        }
        match doing {
            Doing::Writing(_, bytes, _) if bytes.is_empty() => Ok(Ok(())),
            Doing::Finishing(i) => Ok(self.conn(i).shutdown(Shutdown::Write).map(|()| *self.sends(i) = Sends::NoMore).map_err(Why::from)),
            doing => Err(doing),
        }
    }

    /// Lets every operation end that can. Waits for the first as long as `patience` says, or for as long as it takes.
    pub(super) fn poll(&mut self, patience: Option<Duration>) {
        let each: Vec<Vec<_>> = self.tasks.asked.iter().map(|a| self.awaited(&a.doing)).collect();
        let mut all: Vec<Polled> = each.iter().flatten().map(|(fd, events)| Polled { fd: *fd, events: *events, revents: 0 }).collect();
        // Rounded up, so that a timer is due afterwards.
        let time = patience.map_or(-1, |p| p.as_nanos().div_ceil(1_000_000).min(i32::MAX as u128) as c_int);
        // SAFETY: `all` has as many rows as are named. Its descriptors are open, since `open` and `asked` hold them.
        unsafe { poll(all.as_mut_ptr(), all.len() as Count, time) };
        let mut all = all.into_iter();
        for (Asked { task, doing }, its) in std::mem::take(&mut self.tasks.asked).into_iter().zip(each) {
            let happened = all.by_ref().take(its.len()).filter(|p| p.revents != 0).count() > 0;
            let went = match doing {
                doing if !happened => Err(doing),
                Doing::Raising(r) => self.go_on_raising(r),
                Doing::Asked => Err(Doing::Asked),
                doing => self.go_on_with(doing).map(|done| done.map_or_else(|why| Given::Failed(net_error(why)), Given::Value)),
            };
            match went {
                Err(doing) => self.tasks.asked.push(Asked { task, doing }),
                Ok(given) => self.tasks.wake(task, given),
            }
        }
        self.hear();
    }

    fn awaited(&self, doing: &Doing) -> Vec<(RawFd, c_short)> {
        let one = match doing {
            Doing::Raising(r) => return self.awaited_of(r),
            Doing::Asked => return self.tasks.wishes.awaited(),
            Doing::Calling(..) | Doing::Finishing(_) => unreachable!("only on simulated time"),
            Doing::Opening(ours, _) => (ours.as_raw_fd(), POLLIN),
            Doing::Accepting(i) => (self.listener(*i).as_raw_fd(), POLLIN),
            Doing::Reading(i, _) | Doing::ReadingAll(i, ..) => (self.conn(*i).as_raw_fd(), POLLIN),
            Doing::Writing(i, ..) => (self.conn(*i).as_raw_fd(), POLLOUT),
        };
        vec![one]
    }

    /// The result, or what is still to be done.
    fn go_on_with(&mut self, doing: Doing) -> Result<Result<Value, Why>, Doing> {
        let later = |e: &Error| [ErrorKind::WouldBlock, ErrorKind::Interrupted].contains(&e.kind());
        match doing {
            Doing::Calling(..) | Doing::Finishing(_) => unreachable!("only on simulated time"),
            Doing::Raising(_) | Doing::Asked => unreachable!("`poll` knows it"),
            Doing::Opening(_, result) => Ok(result.recv().expect("it sends before it ends").map(|o| self.socket(o))),
            Doing::Accepting(i) => match self.listener(i).accept() {
                // Whoever wanted to connect has left again. That is no failure of the listener.
                Err(e) if later(&e) || e.kind() == ErrorKind::ConnectionAborted => Err(doing),
                accepted => Ok(accepted.and_then(|(c, _)| taken(c)).map(|c| self.socket(c)).map_err(Why::from)),
            },
            Doing::Reading(i, most) => {
                let mut bytes = vec![0; most.min(READS)];
                match self.conn(i).read(&mut bytes) {
                    Err(e) if later(&e) => Err(doing),
                    read => Ok(read.map(|n| Value::List(bytes[..n].iter().map(|b| Value::Int((*b).into(), int_kind("u8"))).collect())).map_err(Why::from)),
                }
            }
            Doing::ReadingAll(i, limit, mut all) => {
                let mut bytes = vec![0; next_of(limit, &all)];
                match self.conn(i).read(&mut bytes) {
                    Err(e) if later(&e) => Err(Doing::ReadingAll(i, limit, all)),
                    Err(e) => Ok(Err(e.into())),
                    Ok(0) => Ok(String::from_utf8(all).map(Value::Str).map_err(|_| Error::from(ErrorKind::InvalidData).into())),
                    Ok(n) => {
                        all.extend(&bytes[..n]);
                        if all.len() > limit { Ok(Err(Why::TooMuch)) } else { Err(Doing::ReadingAll(i, limit, all)) }
                    }
                }
            }
            Doing::Writing(i, bytes, from) => match self.conn(i).write(&bytes[from..]) {
                Err(e) if later(&e) => Err(Doing::Writing(i, bytes, from)),
                Err(e) => Ok(Err(e.into())),
                Ok(n) if from + n < bytes.len() => {
                    *self.sends(i) = Sends::CutOff;
                    Err(Doing::Writing(i, bytes, from + n))
                }
                Ok(_) => {
                    *self.sends(i) = Sends::More;
                    Ok(Ok(Value::Unit))
                }
            },
        }
    }

    pub(super) fn socket(&mut self, what: Open) -> Value {
        let ends = matches!(what, Open::Conn(..));
        self.open.push(what);
        let i = self.open.len() - 1;
        if ends { halves(i) } else { Value::File(i) }
    }

    fn listener(&self, i: usize) -> &TcpListener {
        let Open::Listener(l) = &self.open[i] else { unreachable!("an open listener") };
        l
    }

    fn conn(&self, i: usize) -> &TcpStream {
        let Open::Conn(c, _) = &self.open[i] else { unreachable!("an open connection") };
        c
    }
}
