//! Counts the memory that is taken on each thread, so that what `check` tries out cannot take all of the machine's.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicIsize, Ordering};

struct Counted;

#[global_allocator]
static ALL: Counted = Counted;

struct Mine {
    held: Cell<isize>,
    /// What `TOGETHER` does not know of yet.
    untold: Cell<isize>,
}

thread_local! {
    static MINE: Mine = const { Mine { held: Cell::new(0), untold: Cell::new(0) } };
}

/// What all threads hold, up to `STEP` for each of them.
static TOGETHER: AtomicIsize = AtomicIsize::new(0);
/// A thread tells the others once it is about so many bytes, so that they seldom meet.
const STEP: usize = 64 << 10;

/// How many bytes were taken on this thread and not given back. Less than none if they came from another one.
pub fn held() -> isize {
    MINE.with(|mine| mine.held.get())
}

/// How many bytes the whole process holds, or nearly.
pub fn held_together() -> isize {
    TOGETHER.load(Ordering::Relaxed)
}

/// Goes on with the count of the thread that did this work so far.
pub fn go_on_from(held: isize) {
    MINE.with(|mine| mine.held.set(held));
}

fn count(bytes: isize) {
    // A thread that ends has none any more.
    let _ = MINE.try_with(|mine| {
        mine.held.set(mine.held.get() + bytes);
        let untold = mine.untold.get() + bytes;
        let told = untold.unsigned_abs() >= STEP;
        if told {
            TOGETHER.fetch_add(untold, Ordering::Relaxed);
        }
        mine.untold.set(if told { 0 } else { untold });
    });
}

// SAFETY: All is done by `System`, as it was asked for. The count is only a number, and to keep it takes no memory.
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as isize);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as isize);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        count(-(layout.size() as isize));
        unsafe { System.dealloc(at, layout) }
    }

    unsafe fn realloc(&self, at: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size as isize - layout.size() as isize);
        unsafe { System.realloc(at, layout, size) }
    }
}
