//! The tasks of library.wave with rayon: library TASK LENGTH ROUNDS THREADS, where 0 threads is the way without rayon.
use rayon::prelude::*;
use std::time::Instant;

const PIECE: usize = 4096;

fn next(x: &mut i64) -> i64 {
    *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *x >> 20 & 0x3ff_ffff_ffff
}
fn mixed(x: i64) -> i64 { (x ^ (x >> 7)).wrapping_mul(6364136223846793005) }
fn heavy(x: i64) -> i64 { (0..100).fold(x, |y, _| mixed(y).wrapping_add(1)) }
fn sum_of(v: &[i64]) -> i64 { v.iter().fold(0i64, |s, x| s.wrapping_mul(31).wrapping_add(*x)) }
fn sum_of_texts(v: &[String]) -> i64 { v.iter().fold(0i64, |s, x| s.wrapping_mul(31).wrapping_add(x.as_bytes()[x.len() - 1] as i64).wrapping_add(x.len() as i64)) }
fn digits(x: &str) -> i64 { x.bytes().filter(|b| b.is_ascii_digit()).map(|b| (b - b'0') as i64).sum() }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (task, n, rounds, threads) = (args[1].as_str(), args[2].parse::<usize>().unwrap(), args[3].parse::<usize>().unwrap(), args[4].parse::<usize>().unwrap());
    let one = threads == 0;
    rayon::ThreadPoolBuilder::new().num_threads(threads.max(1)).build_global().unwrap();
    let (mut x, text) = (7, task.ends_with("_text"));
    let v: Vec<i64> = if text { vec![] } else { (0..n).map(|_| next(&mut x)).collect() };
    let t: Vec<String> = if text { (0..n).map(|_| format!("name {}", next(&mut x) % 1_000_000_000)).collect() } else { vec![] };
    let f: Vec<f64> = if task == "sum" { v.iter().map(|x| 1.0 / (x + 1) as f64).collect() } else { vec![] };
    let (mut best, mut came) = (u128::MAX, 0);
    for _ in 0..rounds {
        let (mut w, mut wt) = (v.clone(), if task.starts_with("sort") { t.clone() } else { vec![] });
        let from = Instant::now();
        let took;
        match task {
            "sort" => { if one { w.sort() } else { w.par_sort() } took = from.elapsed(); came = sum_of(&w); }
            "sort_unstable" => { if one { w.sort_unstable() } else { w.par_sort_unstable() } took = from.elapsed(); came = sum_of(&w); }
            "sort_text" => { if one { wt.sort() } else { wt.par_sort() } took = from.elapsed(); came = sum_of_texts(&wt); }
            "map" | "map_heavy" => {
                let g = if task == "map" { mixed } else { heavy };
                let out: Vec<i64> = match (task, one) {
                    ("map", true) => v.iter().map(|x| mixed(*x)).collect(),
                    ("map", false) => v.par_iter().map(|x| mixed(*x)).collect(),
                    (_, true) => v.iter().map(|x| g(*x)).collect(),
                    _ => v.par_iter().map(|x| heavy(*x)).collect(),
                };
                took = from.elapsed();
                came = sum_of(&out);
            }
            "map_text" => {
                let out: Vec<String> = if one { t.iter().map(|x| x.to_ascii_uppercase()).collect() } else { t.par_iter().map(|x| x.to_ascii_uppercase()).collect() };
                took = from.elapsed();
                came = sum_of_texts(&out);
            }
            "keep" => {
                let out: Vec<i64> = if one { v.iter().copied().filter(|x| mixed(*x) % 3 == 0).collect() } else { v.par_iter().copied().filter(|x| mixed(*x) % 3 == 0).collect() };
                took = from.elapsed();
                came = sum_of(&out);
            }
            "sum" => {
                let s: f64 = if one { f.iter().sum() } else { f.par_chunks(PIECE).map(|p| p.iter().sum::<f64>()).collect::<Vec<_>>().iter().sum() };
                took = from.elapsed();
                came = (s * 1e12) as i64;
            }
            "fold_text" => {
                came = if one { t.iter().map(|x| digits(x)).sum() } else { t.par_iter().map(|x| digits(x)).sum() };
                took = from.elapsed();
            }
            _ => panic!("no such task"),
        }
        best = best.min(took.as_nanos());
    }
    println!("{} {came}", best / 1000);
}
