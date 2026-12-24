fn quit(why: &str, code: i32) -> ! {
    eprintln!("{}", why);
    std::process::exit(code)
}

fn main() {
    let arg = std::env::args().nth(1).unwrap();
    let mut stock: Vec<(String, i64)> = Vec::new();
    for command in arg.split(';') {
        let parts: Vec<&str> = command.split_whitespace().collect();
        if parts == ["show"] {
            let out: Vec<String> = stock.iter().map(|(name, n)| format!("{}={}", name, n)).collect();
            println!("{}", if out.is_empty() { "empty".to_string() } else { out.join(" ") });
            continue;
        }
        if parts.len() != 3 {
            quit("malformed", 2);
        }
        let n: i64 = parts[2].parse().unwrap_or_else(|_| quit("malformed", 2));
        let at = stock.iter().position(|s| s.0 == parts[1]);
        match (parts[0], at) {
            ("add", Some(i)) => stock[i].1 += n,
            ("add", None) => stock.push((parts[1].to_string(), n)),
            ("take", at) => {
                let have = at.map_or(0, |i| stock[i].1);
                if n > have {
                    quit("too few", 3);
                }
                stock[at.unwrap()].1 -= n;
            }
            _ => quit("malformed", 2),
        }
    }
}
