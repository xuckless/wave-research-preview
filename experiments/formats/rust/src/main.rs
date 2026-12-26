use serde::de::IgnoredAny;
use serde_json::Value;
use std::io::{Read, Write};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let data = std::fs::read(&a[2]).unwrap();
    let (rounds, level) = (a[3].parse::<u64>().unwrap(), a.get(4).map_or(6, |l| l.parse().unwrap()));
    let mut sum = 0;
    match a[1].as_str() {
        "values" => for _ in 0..rounds { sum += match serde_json::from_slice::<Value>(&data).unwrap() { Value::Array(v) => v.len(), Value::Object(v) => v.len(), _ => 0 } },
        "pieces" => for _ in 0..rounds { std::hint::black_box(serde_json::from_slice::<IgnoredAny>(&data).unwrap()); sum += 1 },
        "write" => { let v: Value = serde_json::from_slice(&data).unwrap(); for _ in 0..rounds { sum += serde_json::to_string(&v).unwrap().len() } }
        "unpack" => for _ in 0..rounds { let mut out = vec![]; flate2::read::GzDecoder::new(&data[..]).read_to_end(&mut out).unwrap(); sum += out.len() },
        "pack" => for _ in 0..rounds { let mut e = flate2::write::GzEncoder::new(vec![], flate2::Compression::new(level)); e.write_all(&data).unwrap(); sum += e.finish().unwrap().len() },
        _ => {}
    }
    println!("{sum}");
}
