//! Rust listens for a full stack from its start, on each of its threads.
unsafe extern "C" {
    fn given_tell_crashes();
    fn given_harm(how: i32) -> i32;
    fn given_half(n: i64) -> i64;
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let how: i32 = args[2].parse().unwrap();
    std::thread::spawn(move || unsafe {
        if args[1] != "untold" {
            given_tell_crashes();
        }
        println!("{}", if how < 0 { given_half(how.into()) } else { given_harm(how).into() });
    })
    .join()
    .unwrap();
}
