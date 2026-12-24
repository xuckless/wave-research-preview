fn problem(s: &[u8]) -> Option<usize> {
    let mut open: Vec<usize> = Vec::new();
    for (i, &c) in s.iter().enumerate() {
        let want = match c {
            b'(' | b'[' | b'{' => {
                open.push(i);
                continue;
            }
            b')' => b'(',
            b']' => b'[',
            b'}' => b'{',
            _ => continue,
        };
        match open.pop() {
            None => return Some(i),
            Some(last) => {
                if s[last] != want {
                    return Some(i);
                }
            }
        }
    }
    open.pop()
}

fn main() {
    let arg = std::env::args().nth(1).unwrap();
    match problem(arg.as_bytes()) {
        Some(i) => println!("{}", i),
        None => println!("ok"),
    }
}
