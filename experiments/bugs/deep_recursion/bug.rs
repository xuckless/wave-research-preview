// The parser in safe Rust, to compare: Rust detects the overflow with a guard page and aborts the process.
fn depth_of(s: &[u8], at: &mut usize) -> usize {
    let mut deepest = 0;
    while *at < s.len() && s[*at] == b'[' {
        *at += 1;
        deepest = deepest.max(1 + depth_of(s, at));
        if *at < s.len() && s[*at] == b']' { *at += 1; }
    }
    deepest
}

fn main() {
    let n = 1_000_000;
    let text = "[".repeat(n) + &"]".repeat(n);
    let mut at = 0;
    println!("depth {}", depth_of(text.as_bytes(), &mut at));
}
