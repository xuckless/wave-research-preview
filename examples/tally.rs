//! Counts the words of its arguments with the library `tally.wave`, which says how to build this. The declarations say what
//! `tally.h` does.

#[repr(C)]
struct Tally {
    _of_wave: [u8; 0],
}

#[repr(C)]
#[derive(Default)]
struct Found {
    count: i64,
    len: i64,
}

const NO_WORD: i32 = 2;

unsafe extern "C" {
    fn tally_new() -> *mut Tally;
    fn tally_add(t: *mut Tally, text: *const u8, text_len: i64, out: *mut i64) -> i32;
    fn tally_most(t: *const Tally, to: *mut u8, to_len: i64, best: *mut Found) -> i32;
    fn tally_counter_free(t: *mut Tally);
}

/// The counter belongs to the library, which has to end it.
struct Counter(*mut Tally);

impl Counter {
    fn new() -> Self {
        Counter(unsafe { tally_new() })
    }

    fn add(&mut self, text: &str) -> Result<i64, i32> {
        let mut words = 0;
        match unsafe { tally_add(self.0, text.as_ptr(), text.len() as i64, &mut words) } {
            0 => Ok(words),
            error => Err(error),
        }
    }

    /// The word that was there most often, and how often.
    fn most(&self) -> Result<(String, i64), i32> {
        let (mut word, mut best) = ([0; 64], Found::default());
        match unsafe { tally_most(self.0, word.as_mut_ptr(), word.len() as i64, &mut best) } {
            0 => Ok((String::from_utf8_lossy(&word[..best.len as usize]).into(), best.count)),
            error => Err(error),
        }
    }
}

impl Drop for Counter {
    fn drop(&mut self) {
        unsafe { tally_counter_free(self.0) }
    }
}

fn main() -> Result<(), i32> {
    let mut counter = Counter::new();
    let mut words = 0;
    for text in std::env::args().skip(1) {
        words += counter.add(&text)?;
    }
    match counter.most() {
        Ok((word, count)) => println!("{words} words, and {count} times {word}"),
        Err(NO_WORD) => println!("no words"),
        Err(error) => return Err(error),
    }
    Ok(())
}
