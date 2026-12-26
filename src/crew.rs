//! Jobs that do not depend on each other, done on several cores. What they give and what they print comes in the order
//! of the jobs all the same.

use crate::interp::tasks::alone_or_out;
use crate::memory::held_together;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{Builder, available_parallelism, scope};

/// The computer belongs to somebody who works on it, so half of it is left alone. Nor may there be more than this: the
/// interpreter gives each task that waits a thread, up to 500 of them, and macOS lets a process have 4,096.
pub const MOST: usize = 8;
/// No further job begins while those that run hold more bytes than this together. None is stopped for it, so what a job
/// gives does not depend on how many run beside it.
const FULL: isize = 1 << 30;

/// The place of a job in the line of all of them.
#[derive(Clone)]
pub struct Turn {
    job: usize,
    line: Arc<Line>,
}

#[derive(Default)]
struct Line {
    stand: Mutex<Stand>,
    moved: Condvar,
}

/// How far the line has come.
#[derive(Default)]
struct Stand {
    /// The next job to begin.
    next: usize,
    /// The first that is not over, and those behind it that are.
    first: usize,
    over: BTreeSet<usize>,
}

impl Stand {
    fn running(&self) -> usize {
        self.next - self.first - self.over.len()
    }
}

thread_local! {
    static TURN: RefCell<Option<Turn>> = const { RefCell::new(None) };
}

impl Turn {
    /// That of the job which runs on this thread, if it is one.
    pub fn mine() -> Option<Turn> {
        TURN.with_borrow(Clone::clone)
    }

    /// The same for whoever may be a job or not.
    pub fn to_print() {
        if let Some(turn) = Turn::mine() {
            turn.comes();
        }
    }

    /// Waits until every job before this one is over. From then on it may print.
    pub fn comes(&self) {
        let stand = self.line.stand.lock().unwrap();
        drop(self.line.moved.wait_while(stand, |stand| stand.first < self.job).unwrap());
    }

    /// That of the next of so many jobs, once there is memory for it. `before` is what was held when the first one began. A job has
    /// its number only then, so nobody who runs waits in `comes` for one that waits here.
    fn next(line: &Arc<Line>, jobs: usize, before: isize) -> Option<Turn> {
        let stand = line.stand.lock().unwrap();
        let mut stand = line.moved.wait_while(stand, |stand| stand.next < jobs && stand.running() > 0 && held_together() - before > FULL).unwrap();
        let job = stand.next;
        (job < jobs).then(|| {
            stand.next += 1;
            Turn { job, line: line.clone() }
        })
    }

    fn over(self) {
        let mut stand = self.line.stand.lock().unwrap();
        let Stand { first, over, .. } = &mut *stand;
        over.insert(self.job);
        while over.remove(first) {
            *first += 1;
        }
        self.line.moved.notify_all();
    }
}

fn hands() -> usize {
    (available_parallelism().map_or(1, usize::from) / 2).clamp(1, MOST)
}

/// Does `one` for each number below `jobs`. A thread hands what `start` gave it from one of its jobs to the next.
pub fn all<S, R: Send>(jobs: usize, start: impl Fn() -> S + Sync, one: impl Fn(&mut S, usize) -> R + Sync) -> Vec<R> {
    let (before, line) = (held_together(), Arc::<Line>::default());
    let work = || {
        let (mut own, mut done) = (start(), Vec::new());
        while let Some(turn) = Turn::next(&line, jobs, before) {
            let job = turn.job;
            // A job may have jobs of its own, and does the first of them itself.
            let outer = TURN.replace(Some(turn.clone()));
            done.push((job, alone_or_out(|| one(&mut own, job))));
            TURN.set(outer);
            turn.over();
        }
        done
    };
    let hands = hands().min(jobs);
    let mut done = scope(|threads| {
        let others: Vec<_> = (1..hands).filter_map(|_| Builder::new().stack_size(crate::STACK).spawn_scoped(threads, work).ok()).collect();
        let mut done = work();
        others.into_iter().for_each(|o| done.extend(o.join().expect("a job that panics ends the process")));
        done
    });
    done.sort_by_key(|d| d.0);
    done.into_iter().map(|d| d.1).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    /// Every hand takes 600 MiB, which nobody writes to. The first gives it back at once, and may go on only when no two
    /// others have theirs.
    #[test]
    fn no_job_begins_while_the_others_hold_too_much() {
        let (hands, holding) = (hands(), AtomicUsize::new(0));
        let together = Barrier::new(hands);
        let seen = all(4 * hands, || (), |(), job| {
            let seen = holding.load(Ordering::SeqCst);
            if job < hands {
                together.wait();
                let room = Vec::<u8>::with_capacity(600 << 20);
                holding.fetch_add(1, Ordering::SeqCst);
                together.wait();
                std::thread::sleep(Duration::from_millis(100 * u64::from(job > 0)));
                holding.fetch_sub(1, Ordering::SeqCst);
                drop(std::hint::black_box(room));
            }
            seen
        });
        assert!(seen[hands..].iter().all(|n| *n < 2), "{seen:?}");
    }
}
