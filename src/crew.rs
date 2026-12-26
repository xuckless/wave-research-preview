//! Jobs that do not depend on each other, done on several cores. What they give and what they print comes in the order
//! of the jobs all the same.

use crate::interp::tasks::alone_or_out;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{Builder, available_parallelism, scope};

/// The computer belongs to somebody who works on it, so half of it is left alone. Nor may there be more than this: the
/// interpreter gives each task that waits a thread, up to 500 of them, and macOS lets a process have 4,096.
const MOST: usize = 8;

/// The place of a job in the line of all of them.
#[derive(Clone)]
pub struct Turn {
    job: usize,
    line: Arc<Line>,
}

#[derive(Default)]
struct Line {
    /// The first job that is not over, and those behind it that are.
    first: Mutex<(usize, BTreeSet<usize>)>,
    moved: Condvar,
}

thread_local! {
    static TURN: RefCell<Option<Turn>> = const { RefCell::new(None) };
}

impl Turn {
    /// That of the job which runs on this thread, if it is one.
    pub fn mine() -> Option<Turn> {
        TURN.with_borrow(Clone::clone)
    }

    /// Waits until every job before this one is over. From then on it may print.
    pub fn comes(&self) {
        let first = self.line.first.lock().unwrap();
        drop(self.line.moved.wait_while(first, |first| first.0 < self.job).unwrap());
    }

    fn over(self) {
        let mut first = self.line.first.lock().unwrap();
        let (next, done) = &mut *first;
        done.insert(self.job);
        while done.remove(next) {
            *next += 1;
        }
        self.line.moved.notify_all();
    }
}

/// Does `one` for each number below `jobs`. A thread hands what `start` gave it from one of its jobs to the next.
pub fn all<S, R: Send>(jobs: usize, start: impl Fn() -> S + Sync, one: impl Fn(&mut S, usize) -> R + Sync) -> Vec<R> {
    let (next, line) = (AtomicUsize::new(0), Arc::<Line>::default());
    let work = || {
        let (mut own, mut done) = (start(), Vec::new());
        loop {
            let job = next.fetch_add(1, Ordering::Relaxed);
            if job >= jobs {
                return done;
            }
            let turn = Turn { job, line: line.clone() };
            TURN.set(Some(turn.clone()));
            done.push((job, alone_or_out(|| one(&mut own, job))));
            TURN.set(None);
            turn.over();
        }
    };
    let hands = (available_parallelism().map_or(1, usize::from) / 2).clamp(1, MOST).min(jobs);
    let mut done = scope(|threads| {
        let others: Vec<_> = (1..hands).filter_map(|_| Builder::new().stack_size(crate::STACK).spawn_scoped(threads, work).ok()).collect();
        let mut done = work();
        others.into_iter().for_each(|o| done.extend(o.join().expect("a job that panics ends the process")));
        done
    });
    done.sort_by_key(|d| d.0);
    done.into_iter().map(|d| d.1).collect()
}
