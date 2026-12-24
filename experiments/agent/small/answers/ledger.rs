use std::collections::BTreeMap;

fn settle(s: &str) -> Option<BTreeMap<String, i64>> {
    let mut balances = BTreeMap::new();
    for t in s.split(',') {
        let (from, rest) = t.split_once('>')?;
        let (to, text) = rest.split_once(':')?;
        let n: i64 = text.parse().ok()?;
        if from.is_empty() || to.is_empty() {
            return None;
        }
        *balances.entry(from.to_string()).or_insert(0) -= n;
        *balances.entry(to.to_string()).or_insert(0) += n;
    }
    Some(balances)
}

fn main() {
    let arg = std::env::args().nth(1).unwrap();
    match settle(&arg) {
        Some(balances) => {
            for (name, n) in &balances {
                println!("{}: {}", name, n);
            }
        }
        None => {
            eprintln!("bad ledger");
            std::process::exit(2);
        }
    }
}
