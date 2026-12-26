//! Random numbers, as SPEC.md fixes them: the same ones as in `src/runtime.h`, number by number.

use super::*;
use std::ffi::{c_int, c_void};

unsafe extern "C" {
    /// At most 256 bytes at once.
    fn getentropy(to: *mut c_void, len: usize) -> c_int;
}

/// The state of xoshiro256**.
#[derive(Clone, Debug, PartialEq)]
pub struct Numbers(pub [u64; 4]);

impl Numbers {
    /// Four numbers of SplitMix64, as the authors of xoshiro advise. They are never all zero.
    pub fn new(mut seed: u64) -> Numbers {
        Numbers(std::array::from_fn(|_| {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let z = (seed ^ seed >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ z >> 31
        }))
    }

    fn next(&mut self) -> u64 {
        let s = &mut self.0;
        let (next, t) = (s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9), s[1] << 17);
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        next
    }
}

/// Lemire's way: a number below `count`, each as likely as the others.
fn below(count: u64, mut next: impl FnMut() -> Option<u64>) -> Option<u64> {
    let mut product = next()? as u128 * count as u128;
    if (product as u64) < count {
        let over = count.wrapping_neg() % count;
        while (product as u64) < over {
            product = next()? as u128 * count as u128;
        }
    }
    Some((product >> 64) as u64)
}

impl Interp<'_> {
    /// `None` when the system has none.
    fn secret(&mut self) -> Option<u64> {
        if let Some(played) = &mut self.secrets {
            return Some(played.next());
        }
        let mut bytes = [0; 8];
        // SAFETY: there is room for as many bytes as are asked for.
        (unsafe { getentropy(bytes.as_mut_ptr().cast(), bytes.len()) } == 0).then(|| u64::from_ne_bytes(bytes))
    }

    pub(super) fn rand_call(&mut self, name: &str, args: &[Value], at: Span) -> Run<Value> {
        let whole = |cx: &Self, i: usize| match cx.own(args[i].clone()) {
            Value::Int(n, _) => n,
            _ => unreachable!("a number"),
        };
        let place = |i: usize| match &args[i] {
            Value::Ref(p) => p,
            _ => unreachable!("lent arguments are references"),
        };
        let range = |cx: &Self, i: usize| match (whole(cx, i), whole(cx, i + 1)) {
            (from, to) if from < to => Ok((from, (to - from) as u64)),
            (from, to) => cx.trap(at, format!("no number is at least {from} and less than {to}")),
        };
        let int = |n: i128| Value::Int(n, int_kind("i64"));
        if name == "repeatable" {
            return Ok(Value::Numbers(Numbers::new(whole(self, 0) as u64)));
        }
        if let Some(what) = name.strip_prefix("secret_") {
            let given = match what {
                "range" => {
                    let (from, count) = range(self, 0)?;
                    below(count, || self.secret()).map(|n| int(from + n as i128))
                }
                "bytes" => match whole(self, 0) {
                    n @ 0.. => {
                        self.spend(n as usize, at)?;
                        self.room((n as usize).saturating_mul(size_of::<Value>()), at)?;
                        let eights: Option<Vec<u64>> = (0..(n as usize).div_ceil(8)).map(|_| self.secret()).collect();
                        eights.map(|all| Value::List(all.into_iter().flat_map(u64::to_le_bytes).take(n as usize).map(|b| Value::Int(b.into(), int_kind("u8"))).collect()))
                    }
                    n => return self.trap(at, format!("there are no {n} bytes")),
                },
                _ => unreachable!("rand.{name} is declared in std.wave but not written here"),
            };
            return given.map_or_else(|| self.trap(at, "the system has no random numbers".into()), Ok);
        }
        let Value::Numbers(mut numbers) = self.own(args[0].clone()) else { unreachable!("a `rand.repeatable`") };
        let mut pick = |count| below(count, || Some(numbers.next())).expect("they never end");
        let out = match name {
            "range" => {
                let (from, count) = range(self, 1)?;
                int(from + pick(count) as i128)
            }
            "fraction" => Value::Float((numbers.next() >> 11) as f64 / (1u64 << 53) as f64, false),
            "shuffle" => {
                let len = self.list_mut(place(1)).len();
                self.spend(len, at)?;
                for i in (1..len).rev() {
                    let j = pick(i as u64 + 1) as usize;
                    self.list_mut(place(1)).swap(i, j);
                }
                Value::Unit
            }
            _ => unreachable!("rand.{name} is declared in std.wave but not written here"),
        };
        *self.at_mut(place(0)) = Value::Numbers(numbers);
        Ok(out)
    }
}
