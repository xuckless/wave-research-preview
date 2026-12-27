//! What `std.wave` declares, done by the interpreter. One arm per function.

use super::*;
use std::borrow::Cow;
use std::io::{BufRead, Read, Write};

/// The variants of `fs_err` in `std.wave`, in order.
fn fs_error(e: &std::io::Error) -> Value {
    use std::io::ErrorKind as K;
    let (i, parts) = match e.kind() {
        K::NotFound => (0, vec![]),
        K::PermissionDenied => (1, vec![]),
        K::AlreadyExists => (2, vec![]),
        K::NotADirectory => (3, vec![]),
        K::IsADirectory => (4, vec![]),
        K::DirectoryNotEmpty => (5, vec![]),
        K::InvalidData => (6, vec![]),
        _ => (7, vec![whole(os::number(e).unwrap_or(0).into())]),
    };
    Value::Variant("fs_err".into(), i, parts)
}

const SECOND: i128 = 1_000_000_000;

/// So many nanoseconds after the beginning of 1970.
fn moment(nanos: i128) -> Value {
    Value::Struct("clock.moment".into(), vec![whole(nanos.div_euclid(SECOND)), whole(nanos.rem_euclid(SECOND))])
}

pub(super) fn whole(n: i128) -> Value {
    Value::Int(n, int_kind("i64"))
}

/// Digits, then perhaps a point with more of them, then perhaps an exponent. Rust also reads `inf`, `.5` and `5.`.
fn is_decimal(s: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let unsigned = |s: &str| digits(s.strip_prefix(['+', '-']).unwrap_or(s));
    let (number, exponent) = s.split_once(['e', 'E']).map_or((s, None), |(n, e)| (n, Some(e)));
    let (whole, part) = number.split_once('.').map_or((number, None), |(w, p)| (w, Some(p)));
    unsigned(whole) && part.is_none_or(digits) && exponent.is_none_or(unsigned)
}
pub fn option(v: Option<Value>) -> Value {
    match v {
        None => Value::Variant("option".into(), 0, vec![]),
        Some(v) => Value::Variant("option".into(), 1, vec![v]),
    }
}

/// Whether a variable of the environment can have this name.
pub(super) fn could_be_named(name: &str) -> bool {
    !name.is_empty() && !name.contains(['=', '\0'])
}

fn text_of(v: &Value) -> &str {
    match v {
        Value::Str(s) => s,
        _ => unreachable!("a list of `string` holds text"),
    }
}

fn index_of(v: &Value) -> i128 {
    match v {
        Value::Int(n, _) => *n,
        _ => unreachable!("an index is a whole number"),
    }
}

/// Sorts as `WAVE_SORT` in the C runtime does, comparison by comparison, since `less` may be seen making them.
fn sorted_by(v: &mut [Value], less: &mut dyn FnMut(&Value, &Value) -> Run<bool>) -> Run<()> {
    const SHORT_RUN: usize = 16;
    let n = v.len();
    let mut len = run_of(v, less)?;
    let least = if n <= 20 { n } else { SHORT_RUN };
    if len < least {
        insert(&mut v[..least], len, less)?;
        len = least;
    }
    if len == n {
        return Ok(());
    }
    let scale = (1u64 << 62).div_ceil(n as u64);
    let (mut from, mut waits): (usize, Vec<(usize, u32)>) = (0, vec![]);
    while from + len < n {
        let end = from + len;
        let (mut more, least) = (run_of(&mut v[end..], less)?, SHORT_RUN.min(n - end));
        if more < least {
            insert(&mut v[end..end + least], more, less)?;
            more = least;
        }
        let level = ((scale * (from + end) as u64) ^ (scale * (2 * end + more) as u64)).leading_zeros();
        while let Some((start, _)) = waits.pop_if(|w| w.1 >= level) {
            merge(&mut v[start..end], from - start, less)?;
            from = start;
        }
        waits.push((from, level));
        (from, len) = (end, more);
    }
    while let Some((start, _)) = waits.pop() {
        merge(&mut v[start..], from - start, less)?;
        from = start;
    }
    Ok(())
}

fn run_of(v: &mut [Value], less: &mut dyn FnMut(&Value, &Value) -> Run<bool>) -> Run<usize> {
    if v.len() < 2 {
        return Ok(v.len());
    }
    let (falls, mut len) = (less(&v[1], &v[0])?, 2);
    while len < v.len() && less(&v[len], &v[len - 1])? == falls {
        len += 1;
    }
    if falls {
        v[..len].reverse();
    }
    Ok(len)
}

fn insert(v: &mut [Value], from: usize, less: &mut dyn FnMut(&Value, &Value) -> Run<bool>) -> Run<()> {
    for i in from..v.len() {
        let mut at = i;
        while at > 0 && less(&v[at], &v[at - 1])? {
            v.swap(at, at - 1);
            at -= 1;
        }
    }
    Ok(())
}

fn merge(v: &mut [Value], half: usize, less: &mut dyn FnMut(&Value, &Value) -> Run<bool>) -> Run<()> {
    if !less(&v[half], &v[half - 1])? {
        return Ok(());
    }
    let room = v.to_vec();
    let (mut a, mut a_end, mut b, mut b_end) = (0, half, half, v.len());
    let (mut to, mut to_end) = (0, v.len());
    loop {
        let each = (a_end - a).min(b_end - b) / 2;
        if each == 0 {
            break;
        }
        for _ in 0..each {
            let next = if less(&room[b], &room[a])? { &mut b } else { &mut a };
            v[to] = room[*next].clone();
            (*next, to) = (*next + 1, to + 1);
            let last = if less(&room[b_end - 1], &room[a_end - 1])? { &mut a_end } else { &mut b_end };
            (*last, to_end) = (*last - 1, to_end - 1);
            v[to_end] = room[*last].clone();
        }
    }
    while a < a_end && b < b_end {
        let next = if less(&room[b], &room[a])? { &mut b } else { &mut a };
        v[to] = room[*next].clone();
        (*next, to) = (*next + 1, to + 1);
    }
    for (place, x) in v[to..to_end].iter_mut().zip(room[a..a_end].iter().chain(&room[b..b_end])) {
        *place = x.clone();
    }
    Ok(())
}

pub fn call(cx: &mut Interp, module: &str, name: &str, mut args: Vec<Value>, e: &Ex) -> Run<Result<Value, Value>> {
    let at = e.at;
    let place = |i: usize| match &args[i] {
        Value::Ref(p) => p.clone(),
        _ => unreachable!("lent arguments are references"),
    };
    let own = |cx: &Interp, i: usize| cx.own(args[i].clone());
    // What is kept is taken along, since a copy of it takes as long as all that it holds.
    macro_rules! last {
        () => { cx.own(args.pop().unwrap()) };
    }
    Ok(Ok(match (module, name) {
        ("core", "min") => if cx.order_numbers(&args).is_gt() { own(cx, 1) } else { own(cx, 0) },
        ("core", "max") => if cx.order_numbers(&args).is_lt() { own(cx, 1) } else { own(cx, 0) },
        ("core", "abs") => match own(cx, 0) {
            Value::Int(n, k) => cx.fit(n.abs(), k, at, || format!("abs({n})"))?,
            Value::Float(x, k) => Value::Float(x.abs(), k),
            _ => unreachable!(),
        },
        ("core", "checked_add" | "checked_sub" | "checked_mul") => {
            let op = match name {
                "checked_add" => BinOp::Add,
                "checked_sub" => BinOp::Sub,
                _ => BinOp::Mul,
            };
            option(cx.binary(op, &own(cx, 0), &own(cx, 1), at).ok())
        }
        ("core", "dbg") => {
            cx.turn.iter().for_each(Turn::comes);
            eprintln!("{}: {}", cx.w.source.place(at), cx.show(&args[0]));
            Value::Unit
        }
        ("core", "ms" | "sec") => {
            let unit = if name == "ms" { 1_000_000 } else { 1_000_000_000 };
            cx.fit(index_of(&own(cx, 0)) * unit, int_kind("i64"), at, || format!("{name}({}) in nanoseconds", index_of(&args[0])))?
        }
        ("core", "mb") => {
            let n = index_of(&own(cx, 0));
            cx.fit(n << 20, int_kind("i64"), at, || format!("mb({n}) in bytes"))?
        }
        ("core", "replace") => {
            let (to, new) = (place(0), last!());
            std::mem::replace(cx.at_mut(&to), new)
        }
        ("core", "swap_places") => {
            let first = std::mem::replace(cx.at_mut(&place(0)), Value::Unit);
            let second = std::mem::replace(cx.at_mut(&place(1)), first);
            *cx.at_mut(&place(0)) = second;
            Value::Unit
        }
        ("option", "is_some") => Value::Bool(matches!(cx.seen(&args[0]), Look::Value(Value::Variant(_, 1, _)))),
        ("option", "unwrap_or") => {
            let [found, other] = <[Value; 2]>::try_from(args).unwrap();
            match cx.own(found) {
                Value::Variant(_, 1, mut parts) => parts.remove(0),
                _ => cx.own(other),
            }
        }
        ("vec" | "store", "new") => Value::List(vec![]),
        // Room is taken here as it is filled.
        ("vec", "with_room") => match index_of(&args[0]) {
            0.. => Value::List(vec![]),
            n => return cx.trap(at, format!("`vec.with_room` of {n} values")),
        },
        ("vec", "push") => {
            let (to, x) = (place(0), last!());
            cx.whole_list(&to).push(x);
            Value::Unit
        }
        ("parallel", "joined") => {
            let Value::List(each) = own(cx, 0) else { unreachable!("a list was asked for") };
            let mut joined = vec![];
            for v in each {
                let Value::List(v) = v else { unreachable!("a list of lists was asked for") };
                joined.extend(v);
            }
            cx.pay(joined.len() / BYTES);
            Value::List(joined)
        }
        ("parallel", "sorters") => whole(1),
        ("vec", "append" | "append_moved") => {
            let Value::List(more) = own(cx, 1) else { unreachable!("a list was asked for") };
            cx.whole_list(&place(0)).extend(more);
            Value::Unit
        }
        ("buf" | "ringbuf", "new") => match index_of(&args[0]) {
            n @ 0.. => Value::Buf(vec![], n as usize),
            n => return cx.trap(at, format!("a `{module}` cannot hold {n} values")),
        },
        ("buf", "from_vec") => {
            let Value::List(mut vs) = last!() else { unreachable!("a list was asked for") };
            // The room that it had beyond its elements goes back.
            vs.shrink_to_fit();
            let all = vs.len();
            Value::Buf(vs, all)
        }
        ("vec", "from_buf") => {
            let Value::Buf(vs, _) = last!() else { unreachable!("a buf was asked for") };
            Value::List(vs)
        }
        ("buf" | "ringbuf", "cap") => {
            let Value::Buf(_, all) = cx.at_mut(&place(0)) else { unreachable!("a room was asked for") };
            whole(*all as i128)
        }
        ("buf", "push") | ("ringbuf", "push_back" | "push_front") => {
            let (to, x) = (place(0), last!());
            let Value::Buf(v, all) = cx.at_mut(&to) else { unreachable!("a room was asked for") };
            if v.len() == *all {
                let why = format!("`{name}` on a `{module}` of {all} with no place left");
                return cx.trap(at, why);
            }
            v.insert(if name == "push_front" { 0 } else { v.len() }, x);
            Value::Unit
        }
        ("ringbuf", "pop_back" | "pop_front") => {
            let v = cx.whole_list(&place(0));
            if v.is_empty() {
                return cx.trap(at, format!("`{name}` on an empty ringbuf"));
            }
            v.remove(if name == "pop_front" { 0 } else { v.len() - 1 })
        }
        ("vec" | "buf" | "ringbuf" | "store" | "pool" | "array", "drain") => {
            let [all, f] = <[Value; 2]>::try_from(args).unwrap();
            let all = match all {
                Value::List(vs) | Value::Buf(vs, _) => vs,
                Value::Pool(vs) => vs.into_iter().filter_map(|s| s.1).collect(),
                _ => unreachable!("a container was asked for"),
            };
            cx.shielded(|cx| all.into_iter().try_for_each(|x| {
                cx.spend(1, at)?;
                cx.apply(&f, vec![x]).map(drop)
            }))?;
            Value::Unit
        }
        ("clock", "sleep") => {
            cx.sleep(&own(cx, 0), at)?;
            Value::Unit
        }
        ("clock", "now") => whole(cx.now()),
        ("clock", "left") => {
            let (d, since) = (index_of(&own(cx, 0)), index_of(&own(cx, 1)));
            // In a wider number, since `since` may be any.
            whole((i128::from(d) - (i128::from(cx.now()) - i128::from(since))).min(i128::from(d)).max(0))
        }
        ("clock", "wall") => moment(cx.wall()),
        ("clock", "pretend") => {
            let Value::Struct(_, parts) = own(cx, 0) else { unreachable!("a moment was asked for") };
            let (seconds, nanos) = (index_of(&parts[0]), index_of(&parts[1]));
            if !(0..SECOND).contains(&nanos) || seconds.unsigned_abs() > 1 << 62 {
                return cx.trap(at, "no clock shows this: `nanos` is from 0 to 999999999, and `seconds` within 2^62 of 1970".into());
            }
            cx.began = seconds * SECOND + nanos - cx.now();
            Value::Unit
        }
        ("atomic", "new") => {
            cx.atomics.push(own(cx, 0));
            Value::Atomic(cx.atomics.len() - 1)
        }
        ("atomic", _) => {
            cx.between()?;
            let Value::Atomic(i) = own(cx, 0) else { unreachable!("an atomic was asked for") };
            let given: Vec<Value> = (1..args.len()).map(|k| own(cx, k)).collect();
            let found = cx.atomics[i].clone();
            let new = match name {
                "load" => None,
                "store" | "swap" => Some(given[0].clone()),
                "add" => Some(cx.binary(BinOp::Add, &found, &given[0], at)?),
                "bit_or" => Some(cx.binary(BinOp::BitOr, &found, &given[0], at)?),
                "bit_and" => Some(cx.binary(BinOp::BitAnd, &found, &given[0], at)?),
                "max" => cx.order(&found, &given[0]).is_lt().then(|| given[0].clone()),
                "cas" => cx.order(&found, &given[0]).is_eq().then(|| given[1].clone()),
                _ => unreachable!("`atomic.{name}` is not in std.wave"),
            };
            if let Some(new) = new {
                cx.atomics[i] = new;
            }
            if name == "store" { Value::Unit } else { found }
        }
        // The state, and whether somebody has it. No C is here that could call a handler.
        ("mutex", "new") => {
            let v = own(cx, 0);
            cx.atomics.push(v);
            Value::Atomic(cx.atomics.len() - 1)
        }
        ("hook", "new") => Value::Struct("hook".into(), vec![own(cx, 0), Value::Bool(false)]),
        ("hook", "id") => Value::Unit,
        ("hook", "state") => {
            let (state, used) = (place(0).then(Step::Part(0)), place(0).then(Step::Part(1)));
            if let Value::Bool(true) = std::mem::replace(cx.at_mut(&used), Value::Bool(true)) {
                Value::Nothing
            } else {
                cx.lend(Value::Ref(state))?;
                *cx.at_mut(&used) = Value::Bool(false);
                Value::Unit
            }
        }
        ("hook", "close") => {
            drop(args);
            Value::Unit
        }
        ("signal", "new") => cx.signal(),
        ("signal", "notify" | "wait") => {
            let Value::Signal(s) = own(cx, 0) else { unreachable!("a signal was asked for") };
            if name == "wait" { cx.wait_for(s, at)? } else { cx.notify(s) }
            Value::Unit
        }
        ("channel", "new") => match usize::try_from(index_of(&args[0])) {
            Ok(room) if room > 0 => Value::Struct("channel".into(), cx.channel(room).into()),
            _ => return cx.trap(at, format!("a channel has room for at least one item, not for {}", index_of(&args[0]))),
        },
        ("channel", "reserve") => match cx.reserve(&args[0], at)? {
            Some(slot) => {
                cx.lend(slot)?;
                Value::Unit
            }
            None => return Ok(Err(Value::Variant("channel.closed".into(), 0, vec![]))),
        },
        ("channel", "put") => {
            let [slot, item] = <[Value; 2]>::try_from(args).unwrap();
            cx.put(slot, item);
            Value::Unit
        }
        ("channel", "send") => {
            let [tx, item] = <[Value; 2]>::try_from(args).unwrap();
            match cx.reserve(&tx, at)? {
                Some(slot) => cx.put(slot, item),
                None => return Ok(Err(Value::Variant("channel.closed".into(), 0, vec![]))),
            }
            Value::Unit
        }
        ("channel", "offer") => {
            let [tx, item] = <[Value; 2]>::try_from(args).unwrap();
            Value::Bool(cx.offer(tx, item))
        }
        ("channel", "recv") => cx.recv(&args[0], at)?,
        ("channel", "poll") => cx.found_now(&args[0]),
        ("channel", "drain") => {
            cx.shielded(|cx| cx.drain(&args[0], &args[1], at))?;
            Value::Unit
        }
        ("slice", "split") => {
            let (p, len, k) = (place(0), cx.length(&args[0]), index_of(&args[1]));
            if k < 0 || k > len as i128 {
                return cx.trap(at, format!("{k} does not split a length of {len}"));
            }
            Value::Two(Box::new((p.then(Step::Slice(0, k as usize)), p.then(Step::Slice(k as usize, len)))))
        }
        ("slice", "chunks") => {
            let (p, len, k) = (place(0), cx.length(&args[0]), index_of(&args[1]));
            if k <= 0 {
                return cx.trap(at, format!("chunks of {k}"));
            }
            let from = (0..len).step_by(usize::try_from(k).unwrap());
            cx.pay(from.len());
            Value::List(from.map(|i| Value::Ref(p.then(Step::Slice(i, len.min(i + k as usize))))).collect())
        }
        ("vec" | "buf", "pop") => match cx.whole_list(&place(0)).pop() {
            Some(v) => v,
            None => return cx.trap(at, format!("`pop` on an empty {module}")),
        },
        ("vec", "insert_at" | "remove_at") => {
            let (i, x) = (index_of(&args[1]), args.get(2).map(|v| cx.own(v.clone())));
            let v = cx.whole_list(&place(0));
            let len = v.len();
            let last = if x.is_some() { len as i128 } else { len as i128 - 1 };
            if i < 0 || i > last {
                return cx.trap(at, format!("index {i} is outside a length of {len}"));
            }
            let out = match x {
                Some(x) => {
                    v.insert(i as usize, x);
                    Value::Unit
                }
                None => v.remove(i as usize),
            };
            // What moves up or down goes by many at once.
            cx.pay((len - i as usize) / BYTES);
            out
        }
        ("vec", "clear") => {
            cx.whole_list(&place(0)).clear();
            Value::Unit
        }
        ("vec", "turn") => {
            let all = cx.whole_list(&place(0));
            all.reverse();
            let moved = all.len() / BYTES;
            cx.pay(moved);
            Value::Unit
        }
        ("slice" | "store" | "array" | "buf" | "ringbuf" | "blob", "len") => whole(cx.length(&args[0]) as i128),
        ("slice" | "buf", "swap") => {
            let len = cx.length(&args[0]);
            let (i, j) = (index_of(&args[1]), index_of(&args[2]));
            if let Some(bad) = [i, j].into_iter().find(|i| *i < 0 || *i >= len as i128) {
                return cx.trap(at, format!("index {bad} is outside a length of {len}"));
            }
            cx.list_mut(&place(0)).swap(i as usize, j as usize);
            Value::Unit
        }
        ("slice", "lift") => {
            let (v, len, i) = (place(0), cx.length(&args[0]), index_of(&args[1]));
            if i < 0 || i >= len as i128 {
                return cx.trap(at, format!("index {i} is outside a length of {len}"));
            }
            let it = cx.items(&args[0])[i as usize].clone();
            cx.lifted.push((v.clone(), i as usize, it));
            let out = cx.lend(Value::Ref(v.clone()));
            let n = cx.lifted.iter().rposition(|l| l.0 == v).expect("nobody else ends it");
            let (_, i, it) = cx.lifted.remove(n);
            cx.list_mut(&v)[i] = it;
            out?;
            Value::Unit
        }
        ("slice", "lifted") => {
            let v = place(0);
            cx.lifted.iter().rfind(|l| l.0 == v).expect("lifted before").2.clone()
        }
        ("slice", "pull") => {
            let (v, len, k) = (place(0), cx.length(&args[0]), index_of(&args[1]));
            if k < 0 || k >= len as i128 {
                return cx.trap(at, format!("index {k} is outside a length of {len}"));
            }
            let it = cx.items(&args[0])[k as usize].clone();
            let of = cx.lifted.iter_mut().rfind(|l| l.0 == v).expect("lifted before");
            let free = std::mem::replace(&mut of.1, k as usize);
            cx.list_mut(&v)[free] = it;
            Value::Unit
        }
        ("slice", "sort") => {
            let mut v = cx.items(&args[0]).to_vec();
            v.sort_by(|a, b| cx.order(a, b));
            cx.list_mut(&place(0)).clone_from_slice(&v);
            Value::Unit
        }
        ("slice", "sort_by") => {
            let mut v = cx.items(&args[0]).to_vec();
            sorted_by(&mut v, &mut |a, b| {
                let mark = cx.slots.len();
                let pair = vec![Value::Ref(cx.keep(a.clone())), Value::Ref(cx.keep(b.clone()))];
                let less = matches!(cx.apply(&args[1], pair)?, Ok(Value::Bool(true)));
                cx.slots.truncate(mark);
                Ok(less)
            })?;
            cx.list_mut(&place(0)).clone_from_slice(&v);
            Value::Unit
        }
        ("slice", "count") => whole(cx.items(&args[0]).iter().filter(|v| cx.order(v, &args[1]).is_eq()).count() as i128),
        ("slice", "same_bytes") => {
            Value::Bool(cx.bytes(&args[0]) == cx.bytes(&args[1]))
        }
        ("slice", "find_bytes") => {
            let (v, what) = (cx.bytes(&args[0]), cx.bytes(&args[1]));
            let mut compared = 0;
            let mut found = |w: &[u8]| {
                let same = w.iter().zip(&what).take_while(|(a, b)| a == b).count();
                compared += same;
                same == what.len()
            };
            let at = if what.is_empty() { Some(0) } else { v.windows(what.len()).position(&mut found) };
            cx.pay(compared / BYTES);
            option(at.map(|i| whole(i as i128)))
        }
        ("slice", "sum") => {
            let items = cx.items(&args[0]);
            cx.add_up(items.first(), items.iter().map(|v| Ok(v.clone())), e)?
        }
        ("slice", "dot") => {
            let (a, b) = (cx.items(&args[0]), cx.items(&args[1]));
            if a.len() != b.len() {
                return cx.trap(at, format!("`dot` of lengths {} and {}", a.len(), b.len()));
            }
            cx.add_up(a.first(), a.iter().zip(b.iter()).map(|(x, y)| cx.binary(BinOp::Mul, x, y, at)), e)?
        }
        ("slice" | "pool" | "buf", "pair") => {
            let p = place(0);
            match (cx.element(&p, &args[1], at)?, cx.element(&p, &args[2], at)?) {
                (Some(a), Some(b)) if a == b => Value::Nothing,
                (Some(a), Some(b)) => Value::Two(Box::new((p.then(a), p.then(b)))),
                _ => return cx.trap(at, "`pair` was given a stale handle".into()),
            }
        }
        ("map", "new") => Value::Map(Box::default()),
        ("map", "len") => whole(cx.map(&place(0)).index.len() as i128),
        ("map", "contains") => Value::Bool(cx.map(&place(0)).index.contains_key(&cx.key(&args[1]))),
        ("map", "lookup") => {
            let p = place(0);
            cx.map(&p).index.get(&cx.key(&args[1])).map_or(Value::Nothing, |i| Value::Ref(p.then(Step::Entry(*i))))
        }
        ("map", "insert" | "entry") => {
            let p = place(0);
            let (key, v, k) = (cx.key(&args[1]), last!(), last!());
            let Value::Map(m) = cx.at_mut(&p) else { unreachable!() };
            let i = match m.index.get(&key) {
                Some(i) => {
                    if name == "insert" {
                        m.entries[*i] = Some((k, v));
                    }
                    *i
                }
                None => {
                    m.entries.push(Some((k, v)));
                    m.index.insert(key, m.entries.len() - 1);
                    m.entries.len() - 1
                }
            };
            if name == "insert" { Value::Unit } else { Value::Ref(p.then(Step::Entry(i))) }
        }
        ("map", "remove") => {
            let key = cx.key(&args[1]);
            let Value::Map(m) = cx.at_mut(&place(0)) else { unreachable!() };
            option(m.index.remove(&key).and_then(|i| m.entries[i].take()).map(|kv| kv.1))
        }
        ("store", "add") => {
            let (to, x) = (place(0), last!());
            let v = cx.whole_list(&to);
            v.push(x);
            Value::Id(v.len() - 1)
        }
        ("pool", "new") => Value::Pool(vec![]),
        ("pool", "add") => {
            let (to, x) = (place(0), last!());
            let v = cx.pool(&to);
            // A slot whose generation has run out is never used again.
            let i = v.iter().position(|s| s.1.is_none() && s.0 < u32::MAX).unwrap_or(v.len());
            if i == v.len() {
                v.push((0, None));
            }
            v[i].0 += 1;
            v[i].1 = Some(x);
            let handle = Value::Handle(i, v[i].0);
            cx.pay(i / BYTES);
            handle
        }
        ("pool", "remove") => {
            let p = place(0);
            match cx.element(&p, &args[1], at)? {
                Some(Step::Element(i)) => cx.pool(&p)[i].1.take().unwrap(),
                _ => return cx.trap(at, "this handle is stale: its element was removed".into()),
            }
        }
        ("pool", "is_live") => Value::Bool(cx.element(&place(0), &args[1], at)?.is_some()),
        ("pool", "len") => {
            let slots = cx.pool(&place(0));
            let (all, live) = (slots.len(), slots.iter().filter(|s| s.1.is_some()).count());
            cx.pay(all / BYTES);
            whole(live as i128)
        }
        ("str", "len") => whole(cx.text(&args[0]).len() as i128),
        ("str", "bytes") => Value::Ref(place(0).then(Step::Bytes)),
        // Nothing changes a blob, so a copy cannot be told from sharing.
        ("blob", "new") => own(cx, 0),
        ("blob", "bytes") => args[0].clone(),
        ("str", "words" | "lines" | "split") => {
            let (p, s) = (place(0), cx.text(&args[0]));
            let pieces: Vec<&str> = match name {
                "words" => s.split_ascii_whitespace().collect(),
                "lines" => s.lines().collect(),
                _ => match cx.text(&args[1]) {
                    "" => return cx.trap(at, "`split` by an empty text".into()),
                    by => s.split(by).collect(),
                },
            };
            cx.pay(s.len() / BYTES + pieces.len());
            let start = |w: &str| w.as_ptr() as usize - s.as_ptr() as usize;
            Value::List(pieces.into_iter().map(|w| Value::Ref(p.then(Step::Slice(start(w), start(w) + w.len())))).collect())
        }
        ("items", "collect") => {
            let all: Vec<Value> = cx.items(&args[0]).iter().map(|v| cx.own(v.clone())).collect();
            cx.spend(all.iter().map(|v| 1 + text_of(v).len()).sum(), at)?;
            Value::List(all)
        }
        ("slice", "join") => {
            let size = cx.items(&args[0]).iter().map(|v| text_of(v).len() + cx.text(&args[1]).len()).sum();
            cx.spend(size, at)?;
            cx.room(size, at)?;
            let all = cx.items(&args[0]);
            let parts: Vec<&str> = all.iter().map(text_of).collect();
            Value::Str(parts.join(cx.text(&args[1])))
        }
        ("str", "replace_all") => match cx.text(&args[1]) {
            "" => return cx.trap(at, "`replace_all` of an empty text".into()),
            old => {
                let s = cx.text(&args[0]);
                let size = s.len().saturating_add(s.matches(old).count().saturating_mul(cx.text(&args[2]).len()));
                cx.spend(size, at)?;
                cx.room(size, at)?;
                Value::Str(cx.text(&args[0]).replace(cx.text(&args[1]), cx.text(&args[2])))
            }
        },
        ("str", "repeat") => {
            let (s, times) = (cx.text(&args[0]).to_string(), index_of(&args[1]).max(0) as usize);
            let size = s.len().saturating_mul(times);
            cx.room(size, at)?;
            let mut out = String::new();
            if out.try_reserve_exact(size).is_err() {
                return cx.exhausted(Cause::Machine, at, "out of memory".into());
            }
            cx.spend(size, at)?;
            (0..if s.is_empty() { 0 } else { times }).for_each(|_| out.push_str(&s));
            Value::Str(out)
        }
        ("str", "ascii_upper" | "ascii_lower") => {
            cx.spend(cx.text(&args[0]).len(), at)?;
            let s = cx.text(&args[0]);
            Value::Str(if name == "ascii_upper" { s.to_ascii_uppercase() } else { s.to_ascii_lowercase() })
        }
        ("str", "trim") => {
            let s = cx.text(&args[0]);
            let start = s.len() - s.trim_ascii_start().len();
            let rest = s.trim_ascii().len();
            cx.pay((s.len() - rest) / BYTES);
            Value::Ref(place(0).then(Step::Slice(start, start + rest)))
        }
        ("str", "find" | "contains") => {
            let (s, what) = (cx.text(&args[0]), cx.text(&args[1]));
            let found = s.find(what);
            cx.pay((found.unwrap_or(s.len()) + what.len()) / BYTES);
            if name == "find" { option(found.map(|i| whole(i as i128))) } else { Value::Bool(found.is_some()) }
        }
        ("str", "parse_i64") => {
            let s = cx.text(&args[0]);
            cx.pay(s.len() / BYTES);
            option(s.parse::<i64>().ok().map(|n| whole(n.into())))
        }
        ("str", "starts_with" | "ends_with") => {
            let (s, part) = (cx.text(&args[0]), cx.text(&args[1]));
            cx.pay(s.len().min(part.len()) / BYTES);
            Value::Bool(if name == "starts_with" { s.starts_with(part) } else { s.ends_with(part) })
        }
        ("str", "parse_f64") => {
            let s = cx.text(&args[0]);
            cx.pay(s.len() / BYTES);
            let number = if is_decimal(s) { s.parse::<f64>().ok().filter(|x| x.is_finite()) } else { None };
            option(number.map(|x| Value::Float(x, false)))
        }
        ("string", "from_code") => option(char::from_u32(index_of(&args[0]) as u32).map(|c| Value::Str(c.to_string()))),
        ("string", "from_bytes") => {
            let data = cx.bytes(&args[0]);
            cx.spend(data.len(), at)?;
            option(String::from_utf8(data).ok().map(Value::Str))
        }
        // Nobody changes the bytes while this is there, so a copy cannot be told from them.
        ("string", "view") => String::from_utf8(cx.bytes(&args[0])).map_or(Value::Nothing, Value::Str),
        ("string", "from_c") => unreachable!("only C makes a pointer, and nothing here runs C"),
        ("string", "append") => {
            let more = cx.text(&args[1]).to_string();
            cx.spend(more.len(), at)?;
            let Value::Str(s) = cx.at_mut(&place(0)) else { unreachable!() };
            s.push_str(&more);
            Value::Unit
        }
        ("array", "filled" | "from_fn") => {
            let Ty::Named(_, parts) = cx.real(&e.ty) else { unreachable!() };
            let Ty::Int(n) = parts[1] else { return cx.exhausted(Cause::Machine, at, "the interpreter does not know the length of this array: it is part of the type inside a `dyn`".into()) };
            if name == "from_fn" {
                cx.room((n as usize).saturating_mul(size_of::<Value>()), at)?;
                let mut made = vec![];
                for i in 0..n {
                    cx.spend(1, at)?;
                    match cx.apply(&args[0], vec![whole(i as i128)])? {
                        Ok(x) => made.push(x),
                        failed => return Ok(failed),
                    }
                }
                return Ok(Ok(Value::List(made)));
            }
            let x = own(cx, 0);
            let values = (1 + weight(&x)).saturating_mul(n as usize);
            cx.spend(values, at)?;
            cx.room(values.saturating_mul(size_of::<Value>()), at)?;
            Value::List(vec![x; n as usize])
        }
        ("math", "from_bits") => float(f64::from_bits(index_of(&own(cx, 0)) as u64), false),
        ("math", "from_bits32") => float(f32::from_bits(index_of(&own(cx, 0)) as u32).into(), true),
        ("math", "bits" | "bits32") => match own(cx, 0) {
            Value::Float(x, false) => Value::Int(if x.is_nan() { 0x7ff8 << 48 } else { x.to_bits().into() }, int_kind("u64")),
            Value::Float(x, true) => Value::Int(if x.is_nan() { 0x7fc0 << 16 } else { (x as f32).to_bits().into() }, int_kind("u32")),
            _ => unreachable!(),
        },
        ("math", _) => {
            let x = |i: usize| match cx.own(args[i].clone()) {
                Value::Float(x, _) => x,
                _ => unreachable!(),
            };
            float(match name {
                "sqrt" => x(0).sqrt(),
                "sin" => x(0).sin(),
                "cos" => x(0).cos(),
                "pow" => x(0).powf(x(1)),
                "floor" => x(0).floor(),
                "round" => x(0).round(),
                _ => unreachable!("math.{name} is declared but not written"),
            }, false)
        }
        // Checks print nothing.
        ("term", "print" | "print_error" | "write") if matches!(cx.files, Files::Memory(_)) => if name == "write" { Value::Bool(true) } else { Value::Unit },
        ("term", "print") => {
            cx.printed(writeln!(std::io::stdout(), "{}", cx.text(&args[0])));
            Value::Unit
        }
        ("term", "print_error") => {
            let _ = writeln!(std::io::stderr(), "{}", cx.text(&args[0]));
            Value::Unit
        }
        ("term", "write") => {
            let done = std::io::stdout().write_all(&cx.bytes(&args[0]));
            let arrived = done.is_ok();
            cx.printed(done);
            Value::Bool(arrived)
        }
        ("term", "read_line") => {
            let mut line = String::new();
            let read = if matches!(cx.files, Files::Real) { std::io::stdin().read_line(&mut line).unwrap_or(0) } else { 0 };
            option((read > 0).then(|| Value::Str(line.trim_end_matches(['\n', '\r']).into())))
        }
        ("term", "read") => {
            cx.start()?;
            let most = index_of(&args[0]);
            if most < 1 {
                return cx.trap(at, format!("`term.read` asks for at least one byte, not for {most}"));
            }
            let bytes = if matches!(cx.files, Files::Real) { said(most as usize) } else { vec![] };
            cx.spend(bytes.len(), at)?;
            cx.turn()?;
            Value::List(byte_values(&bytes))
        }
        ("isolate", "run") => match index_of(&args[0]) {
            most @ 1.. => {
                // Whoever awaits it gives the others a turn, and time stands still while it runs. Work that waits does so itself.
                let away = crate::check::awaits_work(e);
                if away {
                    cx.start()?;
                    cx.rests(true);
                }
                let out = cx.isolate(most as usize, index_of(&args[1]), &args[2], crate::check::isolates(e).is_some_and(|work| work.ty.waits()))?;
                if away {
                    cx.rests(false);
                    cx.turn()?;
                }
                return Ok(out);
            }
            most => return cx.trap(at, format!("`isolate.run` allows at least one byte, not {most}")),
        },
        ("isolate", "outside") => {
            cx.start()?;
            let (f, question) = args.split_first().expect("the function comes first");
            let out = cx.asks(f, question.to_vec(), at)?;
            cx.turn()?;
            return Ok(out);
        }
        ("env", "get") => {
            let name = cx.text(&args[0]);
            let found = match &cx.files {
                _ if !could_be_named(name) => None,
                Files::Memory(_) => cx.variables.get(name).cloned().map(Ok),
                Files::Real => std::env::var_os(name).map(std::ffi::OsString::into_string),
            };
            match found.transpose() {
                Ok(value) => option(value.map(Value::Str)),
                Err(_) => return Ok(Err(Value::Variant("env_err".into(), 0, vec![]))),
            }
        }
        ("env", "pretend") => {
            let (name, value) = (cx.text(&args[0]).to_string(), cx.text(&args[1]).to_string());
            if !could_be_named(&name) || value.contains('\0') {
                return cx.trap(at, "no system has such a variable: its name is not empty and has no `=`, and neither part has a zero byte".into());
            }
            cx.variables.insert(name, value);
            Value::Unit
        }
        ("simd", "load") => {
            let (v, from) = (cx.bytes(&args[0]), index_of(&args[1]));
            match usize::try_from(from).ok().and_then(|from| v.get(from..from.checked_add(16)?)) {
                Some(lanes) => Value::List(byte_values(lanes)),
                None => return cx.trap(at, format!("16 bytes from {from} are not all in a length of {}", v.len())),
            }
        }
        ("simd", "splat") => Value::List(vec![own(cx, 0); 16]),
        ("simd", _) => {
            let of = |i: usize| match own(cx, i) {
                Value::List(lanes) => lanes.iter().map(|x| index_of(x) as u8).collect::<Vec<u8>>(),
                _ => unreachable!("lanes were asked for"),
            };
            let each = |f: fn(u8, u8) -> u8| Value::List(byte_values(&of(0).iter().zip(of(1).iter()).map(|(a, b)| f(*a, *b)).collect::<Vec<u8>>()));
            match name {
                "equal" => each(|a, b| if a == b { 255 } else { 0 }),
                "either" => each(|a, b| a | b),
                "first" => whole(of(0).iter().position(|x| *x != 0).unwrap_or(16) as i128),
                _ => unreachable!("simd.{name} is declared in std.wave but not written here"),
            }
        }
        ("rand", _) => cx.rand_call(name, &args, at)?,
        ("net", _) => return cx.net_call(name, &args, at),
        ("fs", "name_bytes") => option(under::bytes(cx.text(&args[0])).map(|b| Value::List(byte_values(&b)))),
        ("fs", _) => return file_call(cx, name, &args, at),
        ("proc", _) => return cx.proc_call(name, &args, at),
        _ => unreachable!("{module}.{name} is declared in std.wave but not written here"),
    }))
}

/// What standard input has, up to `most` bytes, after waiting for some. Nothing says that it has ended.
fn said(most: usize) -> Vec<u8> {
    let _ = std::io::stdout().flush();
    let mut input = std::io::stdin().lock();
    loop {
        match input.fill_buf() {
            Ok(there) => {
                let taken = there[..there.len().min(most)].to_vec();
                input.consume(taken.len());
                return taken;
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return vec![],
        }
    }
}

fn kind(of: files::Kind) -> Value {
    Value::Variant("fs.entry_kind".into(), of as u32, vec![])
}

/// These use up a file, so nothing calls them back.
const SHIELDED: &[&str] = &["close", "discard", "persist"];

fn file_call(cx: &mut Interp, name: &str, args: &[Value], at: Span) -> Run<Result<Value, Value>> {
    if !SHIELDED.contains(&name) {
        cx.start()?;
    }
    let number = |cx: &Interp| match cx.own(args[0].clone()) {
        Value::File(i) => i,
        _ => unreachable!("a file"),
    };
    let (now, kept) = (cx.wall(), cx.p.reads_at);
    let unit = |()| Value::Unit;
    let done: std::io::Result<Value> = match name {
        "open" | "open_under" | "create_temp" | "open_append" => {
            let path = cx.text(&args[0]).to_string();
            let opened = match name {
                "open" => cx.files.open(&path, kept).map(Open::Reading),
                "open_under" => cx.files.open_under(&path, cx.text(&args[1]), kept).map(Open::Reading),
                "open_append" => cx.files.open_append(&path, now).map(Open::Appending),
                _ => Ok(Open::Writing(vec![])),
            };
            opened.map(|o| {
                cx.open.push(o);
                let file = Value::File(cx.open.len() - 1);
                cx.takes_over(&file);
                file
            })
        }
        "read" | "read_all" => {
            let (i, most) = (number(cx), args.get(1).map(|v| index_of(&cx.own(v.clone()))));
            if let Some(most @ ..1) = most {
                return cx.trap(at, format!("`fs.read` asks for at least one byte, not for {most}"));
            }
            let Open::Reading(file) = &mut cx.open[i] else { unreachable!("an open file") };
            let mut bytes = Vec::new();
            let read = (&mut file.left).take(most.map_or(u64::MAX, |n| n as u64)).read_to_end(&mut bytes);
            cx.spend(bytes.len(), at)?;
            read.and_then(|_| match most {
                Some(_) => Ok(Value::List(byte_values(&bytes))),
                None => String::from_utf8(bytes).map(Value::Str).map_err(|_| std::io::ErrorKind::InvalidData.into()),
            })
        }
        "read_at" => {
            let (i, from, most) = (number(cx), index_of(&cx.own(args[1].clone())), index_of(&cx.own(args[2].clone())));
            if most < 1 {
                return cx.trap(at, format!("`fs.read_at` asks for at least one byte, not for {most}"));
            }
            if from < 0 {
                return cx.trap(at, format!("`fs.read_at` from {from}, which is before the first byte"));
            }
            let Open::Reading(file) = &cx.open[i] else { unreachable!("an open file") };
            let read = file.read_at(from as u64, most as u64);
            cx.spend(read.as_ref().map_or(0, Vec::len), at)?;
            read.map(|bytes| Value::List(byte_values(&bytes)))
        }
        "write" => {
            let more = cx.bytes(&args[1]);
            let i = number(cx);
            match &mut cx.open[i] {
                Open::Writing(bytes) => Ok(unit(bytes.extend(more))),
                Open::Appending(file) => cx.files.append(file, &more, now).map(unit),
                _ => unreachable!("an open file"),
            }
        }
        "persist" => {
            let (i, path) = (number(cx), cx.text(&args[1]).to_string());
            let Open::Writing(bytes) = std::mem::replace(&mut cx.open[i], Open::Closed) else { unreachable!("an open file") };
            cx.files.persist(&path, bytes, now).map(unit)
        }
        "close" | "discard" => {
            let i = number(cx);
            cx.open[i] = Open::Closed;
            Ok(Value::Unit)
        }
        "size" => cx.files.size(cx.text(&args[0])).map(|n| whole(n.into())),
        "real_path" => cx.files.real_path(cx.text(&args[0])).map(Value::Str),
        "facts" | "facts_behind" => cx.files.facts(cx.text(&args[0]), name == "facts_behind").map(|own| {
            Value::Struct("fs.facts".into(), vec![kind(own.kind), whole(own.size.into()), moment(own.changed)])
        }),
        "list" => cx.files.list(cx.text(&args[0])).map(|found| {
            Value::List(found.into_iter().map(|(name, of)| Value::Struct("fs.dir_entry".into(), vec![Value::Str(name), kind(of)])).collect())
        }),
        "make_directory" | "remove" | "remove_directory" => {
            let path = cx.text(&args[0]).to_string();
            match name {
                "make_directory" => cx.files.make_directory(&path, now),
                "remove" => cx.files.remove(&path, now),
                _ => cx.files.remove_directory(&path, now),
            }.map(unit)
        }
        "rename" => {
            let (from, to) = (cx.text(&args[0]).to_string(), cx.text(&args[1]).to_string());
            cx.files.rename(&from, &to, now).map(unit)
        }
        _ => unreachable!("fs.{name} is declared in std.wave but not written here"),
    };
    cx.turn()?;
    Ok(done.map_err(|e| fs_error(&e)))
}

impl Interp<'_> {
    pub(super) fn bytes(&self, v: &Value) -> Vec<u8> {
        self.pay(self.length(v) / BYTES);
        let Value::Ref(p) = v else { unreachable!("lists are lent") };
        match self.look(p) {
            Look::Bytes(s) => s.to_vec(),
            Look::List(v) => v.iter().map(|v| index_of(v) as u8).collect(),
            Look::Value(_) | Look::Text(_) => unreachable!("bytes were asked for"),
        }
    }

    pub(super) fn text(&self, v: &Value) -> &str {
        match v {
            Value::Ref(p) => match self.look(p) {
                Look::Text(s) => s,
                Look::Value(_) | Look::Bytes(_) | Look::List(_) => unreachable!("text was asked for"),
            },
            _ => unreachable!("text arguments are lent"),
        }
    }

    /// For whoever goes through all of them.
    fn items(&self, v: &Value) -> Cow<'_, [Value]> {
        self.pay(self.length(v));
        match v {
            Value::Ref(p) => match self.look(p) {
                Look::List(v) => v.into(),
                Look::Bytes(s) => byte_values(s).into(),
                Look::Value(_) | Look::Text(_) => unreachable!("a list was asked for"),
            },
            _ => unreachable!("lists are lent"),
        }
    }

    fn length(&self, v: &Value) -> usize {
        let Value::Ref(p) = v else { unreachable!("lists are lent") };
        match self.look(p) {
            Look::List(v) => v.len(),
            Look::Bytes(s) => s.len(),
            Look::Value(_) | Look::Text(_) => unreachable!("a list was asked for"),
        }
    }

    fn whole_list(&mut self, p: &Place) -> &mut Vec<Value> {
        match self.at_mut(p) {
            Value::List(v) | Value::Buf(v, _) => v,
            _ => unreachable!("a vec was asked for"),
        }
    }

    fn pool(&mut self, p: &Place) -> &mut Vec<(u32, Option<Value>)> {
        match self.at_mut(p) {
            Value::Pool(v) => v,
            _ => unreachable!("a pool was asked for"),
        }
    }

    fn map(&self, p: &Place) -> &Map {
        match self.look(p) {
            Look::Value(Value::Map(m)) => m,
            _ => unreachable!("a map was asked for"),
        }
    }

    /// Equal keys give equal text, and different ones different text.
    fn key(&self, v: &Value) -> String {
        format!("{:?}", self.own(v.clone()))
    }

    fn order_numbers(&self, args: &[Value]) -> Ordering {
        match (self.own(args[0].clone()), self.own(args[1].clone())) {
            (Value::Float(x, _), Value::Float(y, _)) => total(x, y),
            (x, y) => self.order(&x, &y),
        }
    }

    /// Fractions are added in eight lanes, so compiled code can use vectors and still give the same bits.
    fn add_up(&self, first: Option<&Value>, mut items: impl Iterator<Item = Run<Value>>, e: &Ex) -> Run<Value> {
        let ty = self.real(&e.ty);
        let zero = if crate::types::is_float(&ty) || matches!(first, Some(Value::Float(..))) {
            let single = matches!(first, Some(Value::Float(_, true))) || ty.is("f32");
            let mut lanes = vec![Value::Float(0.0, single); 8];
            for (i, v) in items.enumerate() {
                lanes[i % 8] = self.binary(BinOp::Add, &lanes[i % 8], &v?, e.at)?;
            }
            while lanes.len() > 1 {
                lanes = lanes.chunks(2).map(|p| self.binary(BinOp::Add, &p[0], &p[1], e.at)).collect::<Run<_>>()?;
            }
            return Ok(lanes.remove(0));
        } else {
            let kind = match first {
                Some(Value::Int(_, k)) => *k,
                _ => INTS.iter().position(|i| ty.is(i.0)).unwrap_or_else(|| int_kind("i64")),
            };
            Value::Int(0, kind)
        };
        items.try_fold(zero, |sum, v| self.binary(BinOp::Add, &sum, &v?, e.at))
    }
}

/// The order in which every fraction has a place. The sign of what is not a number depends on the chip, so it says nothing.
pub(super) fn total(x: f64, y: f64) -> Ordering {
    x.is_nan().cmp(&y.is_nan()).then(if x.is_nan() { Ordering::Equal } else { x.total_cmp(&y) })
}
