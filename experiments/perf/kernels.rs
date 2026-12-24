// The same ten kernels in ordinary safe Rust. rustc -O [-C overflow-checks=on] kernels.rs
use std::{collections::HashMap, hint::black_box as bb, time::Instant};
fn best<P, F: FnMut(&mut P) -> f64, G: FnMut() -> P>(name: &str, mut prep: G, mut f: F) { let mut b = f64::MAX; let mut r = 0.0; for _ in 0..11 { let mut p = prep(); let s = Instant::now(); r = f(&mut p); b = b.min(s.elapsed().as_secs_f64() * 1e3); } println!("{:<14} {:>9.3}   ({})", name, b, r as i64); }
#[inline(never)] fn sum(v: &[i64]) -> i64 { v.iter().sum() }
#[inline(never)] fn vadd(c: &mut [i32], a: &[i32], b: &[i32]) { for ((c, a), b) in c.iter_mut().zip(a).zip(b) { *c = a + b } }
#[inline(never)] fn count(v: &[u8], x: u8) -> usize { v.iter().filter(|y| **y == x).count() }
#[inline(never)] fn dot(a: &[f64], b: &[f64]) -> f64 { a.iter().zip(b).map(|(a, b)| a * b).sum() }
#[inline(never)] fn mat(c: &mut [f64], a: &[f64], b: &[f64], n: usize) { c.fill(0.0); for i in 0..n { let cr = &mut c[i * n..(i + 1) * n]; for k in 0..n { let x = a[i * n + k]; for (c, b) in cr.iter_mut().zip(&b[k * n..(k + 1) * n]) { *c += x * b } } } }
#[inline(never)] fn sieve(n: usize) -> i64 { let mut v = vec![1u8; n]; let mut t = 0; for i in 2..n { if v[i] != 0 { t += 1; let mut j = i * i; while j < n { v[j] = 0; j += i } } } t }
fn sift(v: &mut [i64], mut r: usize, e: usize) { loop { let mut l = 2 * r + 1; if l >= e { break } if l + 1 < e && v[l] < v[l + 1] { l += 1 } if v[r] >= v[l] { break } v.swap(r, l); r = l } }
#[inline(never)] fn heap(v: &mut [i64]) { let n = v.len(); for s in (0..n / 2).rev() { sift(v, s, n) } for e in (1..n).rev() { v.swap(0, e); sift(v, 0, e) } }
#[derive(Clone, Copy)] struct Body { p: [f64; 3], v: [f64; 3], m: f64 }
#[inline(never)] fn nbody(b: &mut [Body], steps: usize) { let n = b.len(); for _ in 0..steps { for i in 0..n { for j in i + 1..n { let (p, q) = (b[i], b[j]); let d = [p.p[0] - q.p[0], p.p[1] - q.p[1], p.p[2] - q.p[2]]; let s = d[0] * d[0] + d[1] * d[1] + d[2] * d[2]; let g = 0.01 / (s * s.sqrt()); for k in 0..3 { b[i].v[k] -= d[k] * q.m * g; b[j].v[k] += d[k] * p.m * g } } } for x in b.iter_mut() { for k in 0..3 { x.p[k] += 0.01 * x.v[k] } } } }
#[inline(never)] fn map(ks: &[u64]) -> i64 { let mut m: HashMap<u64, i64> = HashMap::with_capacity(ks.len()); let mut t = 0; for _ in 0..4 { for k in ks { let e = m.entry(*k).or_insert(0); *e += 1; t += *e } } t }
struct T(Option<(Box<T>, Box<T>)>); fn mk(d: u32) -> T { T(if d > 0 { Some((Box::new(mk(d - 1)), Box::new(mk(d - 1)))) } else { None }) } fn ct(t: &T) -> i64 { match &t.0 { Some((l, r)) => 1 + ct(l) + ct(r), None => 1 } }
fn main() {
    let mut z = 88172645463325252u64; let mut rnd = || { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z }; let n = 16384;
    let v: Vec<i64> = (0..n).map(|_| (rnd() % 2000001) as i64 - 1000000).collect(); let a: Vec<i32> = (0..n).map(|_| (rnd() % 1000000) as i32).collect(); let b: Vec<i32> = (0..n).map(|_| (rnd() % 1000000) as i32).collect(); let mut c = vec![0i32; n];
    let fa: Vec<f64> = (0..n).map(|_| (rnd() % 1000) as f64 / 7.0).collect(); let fb: Vec<f64> = (0..n).map(|_| (rnd() % 1000) as f64 / 3.0).collect(); let t: Vec<u8> = (0..1 << 20).map(|_| (rnd() % 64) as u8).collect();
    best("sum i64", || (), |_| { let mut x = 0; for _ in 0..400 { x = sum(bb(&v)) } x as f64 }); best("add i32 arrays", || (), |_| { for _ in 0..400 { vadd(bb(&mut c), bb(&a), bb(&b)) } c[n - 1] as f64 });
    best("count bytes", || (), |_| { let mut x = 0; for _ in 0..20 { x = count(bb(&t), 7) } x as f64 }); best("dot f64", || (), |_| { let mut x = 0.0; for _ in 0..200 { x = dot(bb(&fa), bb(&fb)) } x });
    let m = 256; let ma: Vec<f64> = (0..m * m).map(|_| (rnd() % 100) as f64 / 9.0).collect(); let mb = ma.clone(); let mut mc = vec![0.0; m * m]; best("matrix 256", || (), |_| { mat(bb(&mut mc), bb(&ma), bb(&mb), m); mc[777] });
    best("sieve 5M", || (), |_| sieve(bb(5000000)) as f64); let h: Vec<i64> = (0..300000).map(|_| (rnd() >> 2) as i64).collect(); best("heapsort 300K", || h.clone(), |h| { heap(h); h[1000] as f64 });
    let bs = [([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], 39.0), ([4.8, -1.1, -0.1], [0.6, 2.8, -0.02], 0.03), ([8.3, 4.1, -0.4], [-1.0, 1.8, 0.008], 0.01), ([12.0, -15.0, -0.2], [1.0, 0.8, -0.01], 0.001), ([15.0, -25.0, 0.17], [0.9, 0.5, -0.03], 0.002)].map(|(p, v, m)| Body { p, v, m });
    best("n-body", || bs, |b| { nbody(b, 300000); b[0].p[0] * 1e6 }); let ks: Vec<u64> = (0..1000000).map(|_| rnd() | 1).collect(); best("integer map", || (), |_| map(bb(&ks)) as f64); best("trees", || (), |_| (0..8).map(|_| ct(&mk(bb(16)))).sum::<i64>() as f64);
}
