//! Counts the memory that is taken on each thread, so that what `check` tries out cannot take all of the machine's.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counted;

#[global_allocator]
static ALL: Counted = Counted;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

/// How many bytes were taken on this thread and not given back. Less than none if they came from another one.
pub fn held() -> isize {
    HELD.get()
}

/// Goes on with the count of the thread that did this work so far.
pub fn go_on_from(held: isize) {
    HELD.set(held);
}

fn count(bytes: isize) {
    // A thread that ends has none any more.
    let _ = HELD.try_with(|held| held.set(held.get() + bytes));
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
