//! `proc.asked`, as `src/proc.h` has it for compiled programs. The handler of a signal notes which it was and writes a byte
//! into a pipe, which wakes `poll`. In a `test` a timer stands for each signal that was made up.

use super::net::{Doing, POLLIN};
use super::proc::{F_SETFL, FD_CLOEXEC, F_SETFD, O_NONBLOCK, fcntl, kill, signal};
use super::tasks::Given;
use super::*;
use std::ffi::{c_int, c_short, c_void};
use std::io::{PipeReader, PipeWriter, Read};
use std::os::fd::{AsRawFd, RawFd};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering::SeqCst};

/// By the number of the variant of `proc.wish`.
const SIGNALS: [c_int; 3] = [15, 2, 1];
pub(super) const HUNG_UP: usize = 2;
const SIG_ERR: usize = usize::MAX;
const SIG_IGN: usize = 1;

/// The first of TERM and INT that came, or zero, and whether a HUP did.
static ASKED_BY: AtomicI32 = AtomicI32::new(0);
static HANGS_UP: AtomicBool = AtomicBool::new(false);
static TELLS: AtomicI32 = AtomicI32::new(-1);

unsafe extern "C" {
    fn write(fd: c_int, from: *const c_void, count: usize) -> isize;
}

extern "C" fn comes(which: c_int) {
    if which == SIGNALS[HUNG_UP] {
        HANGS_UP.store(true, SeqCst);
    } else {
        let _ = ASKED_BY.compare_exchange(0, which, SeqCst, SeqCst);
    }
    // SAFETY: one byte is there. A handler may call `write`, and the pipe is never closed. Where it is full, `poll` wakes anyway.
    unsafe { write(TELLS.load(SeqCst), c"".as_ptr().cast(), 1) };
}

/// Who has the signals: before somebody waits it is the system, and afterwards it is again, but for HUP.
#[derive(Default)]
pub(super) struct Wishes {
    pipe: Option<(PipeReader, PipeWriter)>,
    before: [Option<usize>; 3],
    /// In a test: whether somebody has waited before, and whether a HUP came since then.
    began: bool,
    kept: bool,
}

impl Wishes {
    fn listen(&mut self) -> std::io::Result<()> {
        if self.pipe.is_none() {
            let (ours, theirs) = std::io::pipe()?;
            for fd in [ours.as_raw_fd(), theirs.as_raw_fd()] {
                // SAFETY: both are open.
                unsafe { (fcntl(fd, F_SETFL, O_NONBLOCK), fcntl(fd, F_SETFD, FD_CLOEXEC)) };
            }
            TELLS.store(theirs.as_raw_fd(), SeqCst);
            self.pipe = Some((ours, theirs));
        }
        for (which, before) in SIGNALS.into_iter().zip(&mut self.before).filter(|s| s.1.is_none()) {
            // SAFETY: `comes` does only what a handler may.
            match unsafe { signal(which, comes as extern "C" fn(c_int) as usize) } {
                // Whoever started this program had it pass over the signal, as `nohup` does. That stays so.
                SIG_IGN => _ = unsafe { signal(which, SIG_IGN) },
                SIG_ERR => {}
                was => *before = Some(was),
            }
        }
        Ok(())
    }

    fn let_be(&mut self) {
        for (which, before) in SIGNALS.into_iter().zip(&mut self.before).take(HUNG_UP) {
            // SAFETY: that is what was there.
            before.take().map(|was| unsafe { signal(which, was) });
        }
    }

    /// Nobody waits any more. A signal that came just now does what it would have done, since nobody else would hear of it.
    pub(super) fn leave(&mut self) {
        self.let_be();
        let by = ASKED_BY.swap(0, SeqCst);
        if by != 0 {
            // SAFETY: this is our own process.
            unsafe { kill(std::process::id() as c_int, by) };
        }
    }

    /// Which it is, if one came.
    fn came(&mut self) -> Option<usize> {
        if let Some((ours, _)) = &mut self.pipe {
            while ours.read(&mut [0; 64]).is_ok_and(|n| n > 0) {}
        }
        if ASKED_BY.load(SeqCst) != 0 {
            // The next one ends the program, also while what it asked for is on its way.
            self.let_be();
            let by = ASKED_BY.swap(0, SeqCst);
            return SIGNALS.iter().position(|s| *s == by);
        }
        let came = HANGS_UP.swap(false, SeqCst) || std::mem::take(&mut self.kept);
        came.then(|| self.let_be()).map(|()| HUNG_UP)
    }

    pub(super) fn awaited(&self) -> Vec<(RawFd, c_short)> {
        self.pipe.iter().map(|(ours, _)| (ours.as_raw_fd(), POLLIN)).collect()
    }
}

impl Interp<'_> {
    pub(super) fn asked(&mut self, at: Span) -> Run<Value> {
        self.start()?;
        self.tasks.wishes.began = true;
        if matches!(self.files, Files::Real) && let Err(e) = self.tasks.wishes.listen() {
            return self.trap(at, format!("the system has no room for the pipe that a signal needs: {e}"));
        }
        // One may have been kept.
        if let Some(wish) = self.tasks.wishes.came() {
            self.tasks.give_wish(wish);
            self.turn()?;
            return Ok(Value::Variant("proc.wish".into(), wish as _, vec![]));
        }
        self.tasks.asks(Doing::Asked);
        match self.wait(tasks::Wait::Proc("proc.asked"), at)? {
            Given::Value(wish) => Ok(wish),
            Given::Failed(_) | Given::Closed | Given::Cancelled => unreachable!("it cannot fail, and `pass` ends a cancelled task"),
        }
    }

    /// Hands out what came, if somebody waits.
    pub(super) fn hear(&mut self) {
        if self.tasks.is_asked() && let Some(wish) = self.tasks.wishes.came() {
            self.tasks.give_wish(wish);
        }
    }

    /// The time of one has come that a test made up.
    pub(super) fn wish_due(&mut self, wish: usize, at: Span) -> Result<(), Box<Trap>> {
        if self.tasks.is_asked() {
            self.tasks.give_wish(wish);
        } else if wish == HUNG_UP && self.tasks.wishes.began {
            self.tasks.wishes.kept = true;
        } else {
            return Err(self.trap_at(at, "the program is asked to end while no task waits for that, which ends it at once".into(), Cause::Program));
        }
        Ok(())
    }
}
