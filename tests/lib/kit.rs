//! Calls `kit.wave` as a program in Rust does, whose threads come and go.
use std::sync::atomic::{AtomicPtr, Ordering};

#[repr(C)]
#[derive(Clone, Copy)]
struct Point {
    x: f64,
    y: f64,
}
#[repr(C)]
struct Counter {
    _of_wave: [u8; 0],
}

unsafe extern "C" {
    fn kit_add(a: i64, b: i64) -> i64;
    fn kit_is_odd(n: u32) -> bool;
    fn kit_mean(v: *const f64, v_len: i64, out: *mut f64) -> i32;
    fn kit_shift(p: *mut Point, by: *const Point);
    fn kit_counter_new() -> *mut Counter;
    fn kit_counter_add(c: *mut Counter, name: *const u8, name_len: i64, n: i64, out: *mut i64) -> i32;
    fn kit_counter_free(c: *mut Counter);
    fn kit_churn(n: i64) -> i64;
}

fn mean(v: &[f64]) -> Result<f64, i32> {
    let mut out = 0.0;
    match unsafe { kit_mean(v.as_ptr(), v.len() as i64, &mut out) } {
        0 => Ok(out),
        code => Err(code),
    }
}

/// The last one is ended by the thread that comes next.
static LEFT: AtomicPtr<Counter> = AtomicPtr::new(std::ptr::null_mut());

fn work(n: i64) {
    unsafe {
        let c = kit_counter_new();
        let mut out = 0;
        assert_eq!(kit_counter_add(c, "ünïcode".as_ptr(), 9, n, &mut out), 0);
        assert_eq!(out, n);
        assert_eq!(kit_churn(300), 25050);
        kit_counter_free(LEFT.swap(c, Ordering::AcqRel));
    }
}

fn main() {
    assert_eq!(unsafe { kit_add(2, 3) }, 5);
    assert!(unsafe { kit_is_odd(3) });
    // An empty slice in Rust has a pointer that is not null and points nowhere.
    assert_eq!((mean(&[1.0, 2.0, 6.0]), mean(&[])), (Ok(3.0), Err(1)));
    let mut p = Point { x: 1.0, y: 2.0 };
    unsafe { kit_shift(&mut p, &Point { x: 10.0, y: 20.0 }) };
    assert_eq!((p.x, p.y), (11.0, 22.0));
    for _ in 0..50 {
        let threads: Vec<_> = (0..4).map(|n| std::thread::spawn(move || work(n))).collect();
        threads.into_iter().for_each(|t| t.join().unwrap());
    }
    unsafe { kit_counter_free(LEFT.swap(std::ptr::null_mut(), Ordering::AcqRel)) };
    println!("right");
}
