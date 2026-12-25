// What `kernels.wave` does, in plain safe Rust with the standard library. `rivals.py` times both.
use std::collections::HashMap;
use std::fmt::Write;

#[derive(Clone, Copy)]
enum Op { Add, Sub, Mul, Div }
#[derive(Clone, Copy)]
enum Node { Num(i64), Neg(u32), Bin(Op, u32, u32) }
#[derive(Clone, Copy, PartialEq)]
enum Token { Num(i64), Plus, Minus, Star, Slash, Open, Close }
#[derive(Debug)]
#[allow(dead_code)]
enum CalcErr { BadChar(u8, usize), Unexpected(usize), UnexpectedEnd, DivByZero }

fn tokenize(src: &[u8]) -> Result<Vec<Token>, CalcErr> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < src.len() {
        let c = src[i];
        if c.is_ascii_digit() {
            let mut n = 0;
            while i < src.len() && src[i].is_ascii_digit() {
                n = n * 10 + i64::from(src[i] - b'0');
                i += 1;
            }
            out.push(Token::Num(n));
            continue;
        }
        match c {
            b' ' => {}
            b'+' => out.push(Token::Plus),
            b'-' => out.push(Token::Minus),
            b'*' => out.push(Token::Star),
            b'/' => out.push(Token::Slash),
            b'(' => out.push(Token::Open),
            b')' => out.push(Token::Close),
            _ => return Err(CalcErr::BadChar(c, i)),
        }
        i += 1;
    }
    Ok(out)
}
fn add_node(t: &mut Vec<Node>, n: Node) -> u32 {
    t.push(n);
    (t.len() - 1) as u32
}
fn parse_expr(toks: &[Token], pos: &mut usize, t: &mut Vec<Node>) -> Result<u32, CalcErr> {
    let mut lhs = parse_term(toks, pos, t)?;
    while *pos < toks.len() {
        let op = match toks[*pos] { Token::Plus => Op::Add, Token::Minus => Op::Sub, _ => break };
        *pos += 1;
        let rhs = parse_term(toks, pos, t)?;
        lhs = add_node(t, Node::Bin(op, lhs, rhs));
    }
    Ok(lhs)
}
fn parse_term(toks: &[Token], pos: &mut usize, t: &mut Vec<Node>) -> Result<u32, CalcErr> {
    let mut lhs = parse_factor(toks, pos, t)?;
    while *pos < toks.len() {
        let op = match toks[*pos] { Token::Star => Op::Mul, Token::Slash => Op::Div, _ => break };
        *pos += 1;
        let rhs = parse_factor(toks, pos, t)?;
        lhs = add_node(t, Node::Bin(op, lhs, rhs));
    }
    Ok(lhs)
}
fn parse_factor(toks: &[Token], pos: &mut usize, t: &mut Vec<Node>) -> Result<u32, CalcErr> {
    if *pos >= toks.len() { return Err(CalcErr::UnexpectedEnd); }
    let at = *pos;
    *pos += 1;
    match toks[at] {
        Token::Num(v) => Ok(add_node(t, Node::Num(v))),
        Token::Minus => {
            let inner = parse_factor(toks, pos, t)?;
            Ok(add_node(t, Node::Neg(inner)))
        }
        Token::Open => {
            let inner = parse_expr(toks, pos, t)?;
            if *pos >= toks.len() { return Err(CalcErr::UnexpectedEnd); }
            if toks[*pos] != Token::Close { return Err(CalcErr::Unexpected(*pos)); }
            *pos += 1;
            Ok(inner)
        }
        _ => Err(CalcErr::Unexpected(at)),
    }
}
fn eval(t: &[Node], at: u32) -> Result<i64, CalcErr> {
    Ok(match t[at as usize] {
        Node::Num(v) => v,
        Node::Neg(a) => -eval(t, a)?,
        Node::Bin(op, a, b) => {
            let (x, y) = (eval(t, a)?, eval(t, b)?);
            match op {
                Op::Add => x + y,
                Op::Sub => x - y,
                Op::Mul => x * y,
                Op::Div if y == 0 => return Err(CalcErr::DivByZero),
                Op::Div => x / y,
            }
        }
    })
}
#[inline(never)]
fn calculate(src: &str) -> Result<i64, CalcErr> {
    let toks = tokenize(src.as_bytes())?;
    let (mut t, mut pos) = (Vec::new(), 0);
    let root = parse_expr(&toks, &mut pos, &mut t)?;
    if pos != toks.len() { return Err(CalcErr::Unexpected(pos)); }
    eval(&t, root)
}

fn next(seed: i64) -> i64 { (seed * 1103515245 + 12345) % 2147483648 }
fn many<T>(n: usize, mut seed: i64, f: impl Fn(i64) -> T) -> Vec<T> {
    let mut v = Vec::new();
    for _ in 0..n {
        seed = next(seed);
        v.push(f(seed));
    }
    v
}
fn numbers(n: usize) -> Vec<i64> { many(n, 42, |x| x) }
fn fractions(n: usize) -> Vec<f64> { many(n, 42, |x| x as f64 / 1024.0) }
fn small(n: usize, seed: i64) -> Vec<i32> { many(n, seed, |x| (x % 1000000) as i32) }
fn squares(n: usize, by: f64) -> Vec<f64> { many(n * n, 3, |x| (x % 100) as f64 / by) }

#[inline(never)]
fn sum_loop(v: &[i64]) -> i64 {
    let mut total = 0;
    for x in v { total += x; }
    total
}
#[inline(never)]
fn sum_library(v: &[i64]) -> i64 { v.iter().sum() }
#[inline(never)]
fn dot_loop(a: &[f64], b: &[f64]) -> f64 {
    let mut total = 0.0;
    for i in 0..a.len() { total += a[i] * b[i]; }
    total
}
#[inline(never)]
fn add_arrays(c: &mut [i32], a: &[i32], b: &[i32]) { for i in 0..c.len() { c[i] = a[i] + b[i]; } }
#[inline(never)]
fn count_loop(v: &[u8], x: u8) -> i64 {
    let mut n = 0;
    for &c in v { if c == x { n += 1; } }
    n
}
#[inline(never)]
fn count_library(v: &[u8], x: u8) -> i64 { v.iter().filter(|&&c| c == x).count() as i64 }
#[inline(never)]
fn multiply(c: &mut [f64], a: &[f64], b: &[f64], n: usize) {
    for i in 0..n * n { c[i] = 0.0; }
    for i in 0..n {
        for k in 0..n {
            let x = a[i * n + k];
            for j in 0..n { c[i * n + j] += x * b[k * n + j]; }
        }
    }
}
#[inline(never)]
fn sieve(composite: &mut [bool]) -> i64 {
    let n = composite.len();
    for i in 0..n { composite[i] = false; }
    let (mut found, mut i) = (0, 2);
    while i < n {
        if !composite[i] {
            found += 1;
            let mut j = i * i;
            while j < n {
                composite[j] = true;
                j += i;
            }
        }
        i += 1;
    }
    found
}
fn sift(v: &mut [i64], mut at: usize, end: usize) {
    loop {
        let mut kid = 2 * at + 1;
        if kid >= end { break; }
        if kid + 1 < end && v[kid] < v[kid + 1] { kid += 1; }
        if v[at] >= v[kid] { break; }
        v.swap(at, kid);
        at = kid;
    }
}
#[inline(never)]
fn heapsort(v: &mut [i64]) {
    let n = v.len();
    for i in 0..n / 2 { sift(v, n / 2 - 1 - i, n); }
    for i in 0..n - 1 {
        let end = n - 1 - i;
        v.swap(0, end);
        sift(v, 0, end);
    }
}

struct Body { x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64 }
fn planets() -> Vec<Body> {
    [
        [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 39.0],
        [4.8, -1.1, -0.1, 0.6, 2.8, -0.02, 0.03],
        [8.3, 4.1, -0.4, -1.0, 1.8, 0.008, 0.01],
        [12.0, -15.0, -0.2, 1.0, 0.8, -0.01, 0.001],
        [15.0, -25.0, 0.17, 0.9, 0.5, -0.03, 0.002],
    ].map(|[x, y, z, vx, vy, vz, mass]| Body { x, y, z, vx, vy, vz, mass }).into()
}
#[inline(never)]
fn advance(sky: &mut [Body], steps: usize) {
    let n = sky.len();
    for _ in 0..steps {
        for i in 0..n {
            for j in i + 1..n {
                let (left, right) = sky.split_at_mut(j);
                let (p, q) = (&mut left[i], &mut right[0]);
                let (dx, dy, dz) = (p.x - q.x, p.y - q.y, p.z - q.z);
                let d = dx * dx + dy * dy + dz * dz;
                let g = 0.01 / (d * d.sqrt());
                p.vx -= dx * q.mass * g;
                p.vy -= dy * q.mass * g;
                p.vz -= dz * q.mass * g;
                q.vx += dx * p.mass * g;
                q.vy += dy * p.mass * g;
                q.vz += dz * p.mass * g;
            }
        }
        for p in &mut *sky {
            p.x += 0.01 * p.vx;
            p.y += 0.01 * p.vy;
            p.z += 0.01 * p.vz;
        }
    }
}

#[inline(never)]
fn tally_numbers(keys: &[i64]) -> i64 {
    let mut counts = HashMap::new();
    let mut total = 0;
    for _ in 0..4 {
        for &k in keys {
            let n = counts.entry(k).or_insert(0);
            *n += 1;
            total += *n;
        }
    }
    total
}
#[inline(never)]
fn tally(src: &str) -> HashMap<String, i64> {
    let mut counts = HashMap::new();
    for w in src.split_ascii_whitespace() {
        // `entry` would take a new String for each word.
        match counts.get_mut(w) {
            Some(n) => *n += 1,
            None => { counts.insert(w.to_string(), 1); }
        }
    }
    counts
}

enum Tree { Leaf, Branch(Box<Tree>, Box<Tree>) }
fn grow(depth: u32) -> Tree { if depth == 0 { Tree::Leaf } else { Tree::Branch(Box::new(grow(depth - 1)), Box::new(grow(depth - 1))) } }
fn nodes(t: &Tree) -> i64 { match t { Tree::Leaf => 1, Tree::Branch(a, b) => 1 + nodes(a) + nodes(b) } }

#[derive(Clone, Copy)]
enum Twig { Tip, Fork(u32, u32) }
fn grow_in(s: &mut Vec<Twig>, depth: u32) -> u32 {
    let twig = if depth == 0 { Twig::Tip } else { Twig::Fork(grow_in(s, depth - 1), grow_in(s, depth - 1)) };
    s.push(twig);
    (s.len() - 1) as u32
}
fn count_in(s: &[Twig], at: u32) -> i64 { match s[at as usize] { Twig::Tip => 1, Twig::Fork(a, b) => 1 + count_in(s, a) + count_in(s, b) } }

#[inline(never)]
fn report(n: i64) -> String {
    let mut out = String::new();
    for i in 0..n { write!(out, "row {i}: {} of {n}\r\n", i * 7).unwrap(); }
    out
}
#[inline(never)]
fn report_in_pieces(n: i64) -> String {
    let mut out = String::new();
    for i in 0..n {
        out.push_str("row ");
        write!(out, "{i}").unwrap();
        out.push_str(": ");
        write!(out, "{}", i * 7).unwrap();
        out.push_str(" of ");
        write!(out, "{n}").unwrap();
        out.push_str("\r\n");
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let rounds: usize = args[2].parse().unwrap();
    let (mut whole, mut part) = (0i64, 0.0f64);
    match args[1].as_str() {
        kernel @ ("sum" | "sum_library") => {
            let mut v = numbers(1000000);
            for i in 0..rounds {
                v[i] = i as i64;
                whole ^= if kernel == "sum" { sum_loop(&v) } else { sum_library(&v) };
            }
        }
        "dot" => {
            let (mut a, b) = (fractions(1000000), fractions(1000000));
            for i in 0..rounds {
                a[i] = i as f64;
                part += dot_loop(&a, &b);
            }
        }
        kernel @ ("sort" | "sort_unstable" | "heap") => {
            let v = numbers(if kernel == "heap" { 300000 } else { 1000000 });
            for i in 0..rounds {
                let mut w = v.clone();
                match kernel { "sort" => w.sort(), "heap" => heapsort(&mut w), _ => w.sort_unstable() }
                whole ^= w[i];
            }
        }
        "words" => {
            let mut s = String::new();
            for x in many(1000000, 7, |x| x / 65536 % 5000) { write!(s, "w{x} ").unwrap(); }
            for i in 0..rounds {
                let counts = tally(&s);
                whole += counts.get(&format!("w{i}")).copied().unwrap_or(counts.len() as i64);
            }
        }
        "calc" => {
            let mut s = String::from("1");
            for i in 1..5000 { write!(s, " + {i} * (7 - {}) / 3", i % 5).unwrap(); }
            for _ in 0..rounds { whole += calculate(&s).unwrap(); }
        }
        "add" => {
            let (mut a, b, mut c) = (small(16384, 1), small(16384, 2), small(16384, 3));
            for i in 0..rounds {
                a[i % 16384] = (i % 1000) as i32;
                add_arrays(&mut c, &a, &b);
                whole ^= i64::from(c[i % 16384]);
            }
        }
        kernel @ ("count" | "count_library") => {
            let mut v = many(1000000, 9, |x| (x / 65536 % 64) as u8);
            for i in 0..rounds {
                v[i] = 7;
                whole += if kernel == "count" { count_loop(&v, 7) } else { count_library(&v, 7) };
            }
        }
        "matrix" => {
            let (mut a, b, mut c) = (squares(256, 9.0), squares(256, 11.0), squares(256, 1.0));
            for i in 0..rounds {
                a[i] = i as f64;
                multiply(&mut c, &a, &b, 256);
                part += c[i];
            }
        }
        kernel @ ("text" | "text_pieces") => {
            for i in 0..rounds {
                let made = if kernel == "text" { report(100000) } else { report_in_pieces(100000) };
                whole += made.len() as i64 + i64::from(made.as_bytes()[i]);
            }
        }
        "sieve" => {
            let mut v = vec![false; 5000000];
            for _ in 0..rounds { whole += sieve(&mut v); }
        }
        "nbody" => {
            let mut v = planets();
            advance(&mut v, rounds);
            part = v[0].x;
        }
        "map" => {
            let keys = numbers(1000000);
            for _ in 0..rounds { whole += tally_numbers(&keys); }
        }
        "tree" => for _ in 0..rounds { whole += nodes(&grow(16)); },
        "store" => for _ in 0..rounds {
            let mut s = Vec::new();
            let root = grow_in(&mut s, 16);
            whole += count_in(&s, root);
        },
        kernel => panic!("no kernel {kernel}"),
    }
    println!("{whole} {part}");
}
