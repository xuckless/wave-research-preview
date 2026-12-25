//! The loops of work.wave with rayon: work KERNEL THREADS
use rayon::prelude::*;
use std::sync::atomic::{AtomicI64, Ordering::SeqCst};
use std::time::Instant;

const N: usize = 512;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (name, threads) = (args[1].as_str(), args[2].parse().unwrap());
    rayon::ThreadPoolBuilder::new().num_threads(threads).build_global().unwrap();
    let mut came = 0.0;
    let mut v: Vec<f64> = if name == "sum" { (0..16_000_000).map(|i| (i % 1000) as f64 * 0.5).collect() } else { vec![] };
    let mut f: Vec<f32> = if name == "scale" { (0..32_000_000).map(|i| (i % 1000) as f32).collect() } else { vec![] };
    let a: Vec<f64> = (0..N * N).map(|i| (i % 7) as f64).collect();
    let b: Vec<f64> = (0..N * N).map(|i| (i % 5) as f64).collect();
    let mut c = vec![0.0; N * N];
    let best = (0..15).map(|r| {
        let from = Instant::now();
        match name {
            "sum" => {
                let parts: Vec<f64> = std::hint::black_box(&mut v).par_chunks(65536).map(|p| p.iter().sum()).collect();
                came = parts.iter().sum();
            }
            "scale" => {
                let k = if r % 2 == 0 { 2.0 } else { 0.5 };
                f.par_chunks_mut(4096).for_each(|p| p.iter_mut().for_each(|x| *x *= k));
                came = f[999] as f64;
            }
            "product" => {
                c.par_chunks_mut(N).enumerate().for_each(|(i, row)| {
                    row.fill(0.0);
                    for k in 0..N {
                        let (by, from) = (a[i * N + k], &b[k * N..k * N + N]);
                        for j in 0..N {
                            row[j] += by * from[j];
                        }
                    }
                });
                came = c[100 * N + 100];
            }
            "uneven" => {
                let found = AtomicI64::new(0);
                (0..16000i64).into_par_iter().for_each(|i| {
                    let mut x = i;
                    for j in 0..i {
                        x = (x ^ (x >> 7)).wrapping_mul(6364136223846793005).wrapping_add(j);
                    }
                    if x & 1 == 1 {
                        found.fetch_add(1, SeqCst);
                    }
                });
                came = found.into_inner() as f64;
            }
            _ => {
                let count: i64 = name[5..].parse().unwrap();
                for _ in 0..2000 {
                    (0..count).into_par_iter().for_each(|i| { std::hint::black_box(i); });
                }
            }
        }
        from.elapsed().as_nanos() as i64 / if name.starts_with("empty") { 2 } else { 1 }
    }).min().unwrap();
    println!("{name} {} {came}", best / 1000);
}
