fn main() {
    let arg = std::env::args().nth(1).unwrap();
    let s = arg.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while i < s.len() {
        let mut j = i;
        while j < s.len() && s[j] == s[i] {
            j += 1;
        }
        out.push_str(&format!("{}{}", j - i, s[i] as char));
        i = j;
    }
    println!("{}", out);
}
