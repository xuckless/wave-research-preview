// Reads JSON from a file and answers a query about it, in the style of `jq`.
use std::cmp::Ordering;
use std::process::ExitCode;

// A number keeps the digits it was written with, and a text its escapes, so both print back as they came.
#[derive(Clone, Debug)]
enum Json { Null, Truth(bool), Number(String), Text(String), List(Vec<Json>), Object(Vec<Member>) }
#[derive(Clone, Debug)]
struct Member { name: String, value: Json }

// The line, the column and what is wrong there.
#[derive(Debug)]
struct SyntaxErr(usize, usize, String);
#[derive(Debug)]
enum QueryErr { Refused(String) }
use Json::*;
use QueryErr::Refused;

// ---- Reading JSON

// How deep a value may nest, and how many steps a query may have. Each takes several calls, and 10,000 fill the stack.
const DEEPEST: usize = 1000;

struct Reader { src: String, at: usize, steps: usize }

fn reader_of(src: String) -> Reader { Reader { src, at: 0, steps: 0 } }

fn wrong(r: &Reader, why: &str) -> SyntaxErr {
    let (mut line, mut col) = (1, 1);
    for &c in &r.src.as_bytes()[..r.at] {
        if c == b'\n' {
            line += 1;
            col = 1;
        } else if !is_inside_character(c) {
            col += 1;
        }
    }
    let end = if r.at == r.src.len() { ", and the text ends here" } else { "" };
    SyntaxErr(line, col, format!("{why}{end}"))
}

fn is_inside_character(c: u8) -> bool { c & 0xc0 == 0x80 }

// The next byte, or 0 at the end, which is no part of any JSON.
fn peek(r: &Reader) -> u8 {
    if r.at < r.src.len() { r.src.as_bytes()[r.at] } else { 0 }
}

fn take(r: &mut Reader, c: u8) -> bool {
    if peek(r) != c || r.at >= r.src.len() { return false; }
    r.at += 1;
    true
}

fn expect(r: &mut Reader, c: u8, why: &str) -> Result<(), SyntaxErr> {
    skip_space(r);
    if !take(r, c) { return Err(wrong(r, why)); }
    Ok(())
}

// Whether a list of things is over, or else a comma says that more comes.
fn ends(r: &mut Reader, close: u8, why: &str) -> Result<bool, SyntaxErr> {
    skip_space(r);
    if take(r, close) { return Ok(true); }
    expect(r, b',', why)?;
    Ok(false)
}

fn skip_space(r: &mut Reader) {
    while is_space(peek(r)) { r.at += 1; }
}

fn is_space(c: u8) -> bool { c == b' ' || c == b'\n' || c == b'\t' || c == b'\r' }

fn is_name(c: u8) -> bool { c.is_ascii_alphanumeric() || c == b'_' }

fn read_name(r: &mut Reader) -> &str {
    let start = r.at;
    while is_name(peek(r)) { r.at += 1; }
    &r.src[start..r.at]
}

fn take_word(r: &mut Reader, word: &str) -> bool {
    if !has_word(&r.src, r.at, word) { return false; }
    r.at += word.len();
    true
}

// Whether `word` stands at `at`, and is not the start of a longer name.
fn has_word(s: &str, at: usize, word: &str) -> bool {
    let (s, word) = (s.as_bytes(), word.as_bytes());
    let end = at + word.len();
    if end > s.len() || &s[at..end] != word { return false; }
    !is_name(word[0]) || end == s.len() || !is_name(s[end])
}

// The next value in the file, or none at its end.
fn next_value(r: &mut Reader) -> Result<Option<Json>, SyntaxErr> {
    // Some programs start a file with a mark that says it is Unicode.
    if r.at == 0 { take_word(r, "\u{feff}"); }
    skip_space(r);
    if r.at == r.src.len() { return Ok(None); }
    read_value(r, 0).map(Some)
}

fn read_value(r: &mut Reader, depth: usize) -> Result<Json, SyntaxErr> {
    if depth > DEEPEST { return Err(wrong(r, &format!("this is nested more than {DEEPEST} deep"))); }
    skip_space(r);
    let c = peek(r);
    if c == b'"' { return Ok(Text(read_text(r)?)); }
    if c == b'[' { return Ok(List(read_list(r, depth)?)); }
    if c == b'{' { return Ok(Object(read_object(r, depth)?)); }
    if c == b'-' || c.is_ascii_digit() { return Ok(Number(read_number(r)?)); }
    if take_word(r, "null") { return Ok(Null); }
    if take_word(r, "true") { return Ok(Truth(true)); }
    if take_word(r, "false") { return Ok(Truth(false)); }
    Err(wrong(r, "expected a value"))
}

fn read_list(r: &mut Reader, depth: usize) -> Result<Vec<Json>, SyntaxErr> {
    let mut items = Vec::new();
    r.at += 1;
    skip_space(r);
    if take(r, b']') { return Ok(items); }
    loop {
        items.push(read_value(r, depth + 1)?);
        if ends(r, b']', "expected `,` or `]`")? { return Ok(items); }
    }
}

fn read_object(r: &mut Reader, depth: usize) -> Result<Vec<Member>, SyntaxErr> {
    let mut members = Vec::new();
    r.at += 1;
    skip_space(r);
    if take(r, b'}') { return Ok(members); }
    loop {
        skip_space(r);
        let name = read_text(r)?;
        expect(r, b':', "expected `:`")?;
        members.push(Member { name, value: read_value(r, depth + 1)? });
        if ends(r, b'}', "expected `,` or `}`")? { return Ok(without_doubles(members)); }
    }
}

fn read_number(r: &mut Reader) -> Result<String, SyntaxErr> {
    let start = r.at;
    take(r, b'-');
    if !take(r, b'0') { read_digits(r)?; }
    if take(r, b'.') { read_digits(r)?; }
    if take(r, b'e') || take(r, b'E') {
        let _ = take(r, b'+') || take(r, b'-');
        read_digits(r)?;
    }
    if is_name(peek(r)) { return Err(wrong(r, "this does not belong in a number")); }
    Ok(r.src[start..r.at].to_string())
}

fn read_digits(r: &mut Reader) -> Result<(), SyntaxErr> {
    if !peek(r).is_ascii_digit() { return Err(wrong(r, "expected a digit")); }
    while peek(r).is_ascii_digit() { r.at += 1; }
    Ok(())
}

// ---- Text
// A text is kept as it stands between its quotes, with each escape in one spelling. Some characters are still written as
// escapes, so `order_text` compares what texts mean.

fn read_text(r: &mut Reader) -> Result<String, SyntaxErr> {
    if !take(r, b'"') { return Err(wrong(r, "expected a text in quotes")); }
    let start = r.at;
    let mut escapes = false;
    while peek(r) != b'"' {
        if peek(r) < b' ' { return Err(wrong(r, "a text may not hold a line break or another control character")); }
        if peek(r) == b'\\' {
            escapes = true;
            skip_escape(r)?;
        } else {
            r.at += 1;
        }
    }
    let body = &r.src[start..r.at];
    let body = if escapes { one_spelling(body) } else { body.to_string() };
    r.at += 1;
    Ok(body)
}

fn skip_escape(r: &mut Reader) -> Result<(), SyntaxErr> {
    r.at += 1;
    match peek(r) {
        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => r.at += 1,
        b'u' => {
            r.at += 1;
            if hex(&r.src, r.at).is_none() { return Err(wrong(r, "expected four hexadecimal digits")); }
            r.at += 4;
        }
        _ => return Err(wrong(r, "there is no such escape")),
    }
    Ok(())
}

// The number that four digits at `at` spell.
fn hex(s: &str, at: usize) -> Option<u32> {
    let mut n = 0;
    for i in at..at + 4 {
        let c = *s.as_bytes().get(i)?;
        n = n << 4 | (c as char).to_digit(16)?;
    }
    Some(n)
}

#[derive(Clone, Copy)]
struct Character { code: u32, start: usize, end: usize }

// What a text means, one character at a time, and where each is written.
fn characters(body: &str) -> impl Iterator<Item = Character> + '_ {
    let mut at = 0;
    std::iter::from_fn(move || {
        if at >= body.len() { return None; }
        let start = at;
        let mut code = read_code(body, &mut at);
        if is_first_half(code) && at < body.len() {
            let mut after = at;
            let low = read_code(body, &mut after);
            if is_second_half(low) {
                code = 0x10000 + ((code - 0xd800) << 10) + (low - 0xdc00);
                at = after;
            }
        }
        Some(Character { code, start, end: at })
    })
}

fn is_first_half(code: u32) -> bool { (0xd800..0xdc00).contains(&code) }
fn is_second_half(code: u32) -> bool { (0xdc00..0xe000).contains(&code) }

// One escape, or one character in UTF-8.
fn read_code(body: &str, at: &mut usize) -> u32 {
    let bytes = body.as_bytes();
    if bytes[*at] == b'\\' {
        *at += 2;
        return match bytes[*at - 1] {
            b'b' => 8,
            b't' => 9,
            b'n' => 10,
            b'f' => 12,
            b'r' => 13,
            b'u' => {
                *at += 4;
                hex(body, *at - 4).unwrap_or(0xfffd)
            }
            other => other as u32,
        };
    }
    let c = body[*at..].chars().next().unwrap();
    *at += c.len_utf8();
    c as u32
}

fn one_spelling(body: &str) -> String {
    let mut out = String::new();
    let mut done = 0;
    for c in characters(body) {
        if body.as_bytes()[c.start] != b'\\' { continue; }
        out.push_str(&body[done..c.start]);
        write_code(&mut out, c.code);
        done = c.end;
    }
    out.push_str(&body[done..]);
    out
}

fn write_code(out: &mut String, code: u32) {
    match code {
        8 => out.push_str("\\b"),
        9 => out.push_str("\\t"),
        10 => out.push_str("\\n"),
        12 => out.push_str("\\f"),
        13 => out.push_str("\\r"),
        0x22 => out.push_str("\\\""),
        0x5c => out.push_str("\\\\"),
        _ if code < 0x20 || code == 0x7f => out.push_str(&format!("\\u{code:04x}")),
        // Half of a pair stands for no character.
        _ => out.push(char::from_u32(code).unwrap_or('\u{fffd}')),
    }
}

fn codes(body: &str) -> Vec<u32> { characters(body).map(|c| c.code).collect() }

fn order_text(a: &str, b: &str) -> Ordering {
    if a.contains('\\') || b.contains('\\') { return codes(a).cmp(&codes(b)); }
    a.cmp(b)
}

fn order_lists<T>(a: &[T], b: &[T], each: impl Fn(&T, &T) -> Ordering) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let first = each(x, y);
        if first != Ordering::Equal { return first; }
    }
    a.len().cmp(&b.len())
}

// ---- Numbers

// 0.DIGITS times ten to the `point`. The digits neither start nor end with a zero, and zero has none.
#[derive(Debug, PartialEq)]
struct Decimal { negative: bool, digits: String, point: i64 }

fn decimal_of(n: &str) -> Decimal {
    let negative = is_negative(n);
    let start = if negative { 1 } else { 0 };
    let end = exponent_at(n);
    let whole = n[start..end].find('.').unwrap_or(end - start);
    let mut digits = n[start..start + whole].to_string();
    if start + whole < end { digits.push_str(&n[start + whole + 1..end]); }
    let mut first = 0;
    while first < digits.len() && digits.as_bytes()[first] == b'0' { first += 1; }
    let mut last = digits.len();
    while last > first && digits.as_bytes()[last - 1] == b'0' { last -= 1; }
    if first == last { return Decimal { negative, digits: String::new(), point: 0 }; }
    Decimal { negative, digits: digits[first..last].to_string(), point: whole as i64 + exponent(&n[end..]) }
}

fn is_negative(n: &str) -> bool { n.starts_with('-') }

fn exponent_at(n: &str) -> usize { n.find(['e', 'E']).unwrap_or(n.len()) }

// Beyond a billion either way a number is as good as endless or zero.
fn exponent(part: &str) -> i64 {
    if part.is_empty() { return 0; }
    let limit = 1000000000;
    let huge = if part[1..].starts_with('-') { -limit } else { limit };
    part[1..].parse().unwrap_or(huge).clamp(-limit, limit)
}

fn sign_of(d: &Decimal) -> i64 { if d.digits.is_empty() { 0 } else if d.negative { -1 } else { 1 } }

fn order_numbers(a: &str, b: &str) -> Ordering {
    if a == b { return Ordering::Equal; }
    let (x, y) = (decimal_of(a), decimal_of(b));
    if sign_of(&x) != sign_of(&y) { return sign_of(&x).cmp(&sign_of(&y)); }
    let size = if x.point == y.point { x.digits.cmp(&y.digits) } else { x.point.cmp(&y.point) };
    if sign_of(&x) < 0 { size.reverse() } else { size }
}

fn opposite(n: &str) -> String {
    if is_negative(n) { n[1..].to_string() } else { format!("-{n}") }
}

// The nearest number that can be computed with.
fn float_of(n: &str) -> f64 { n.parse::<f64>().unwrap_or(0.0).clamp(-f64::MAX, f64::MAX) }

fn computed(x: f64) -> Json {
    let kept = x.clamp(-f64::MAX, f64::MAX);
    Number(if kept == kept.floor() && kept.abs() < 1e17 { format!("{}", kept as i64) } else { format!("{kept:?}") })
}

// ---- Values

fn is_true(v: &Json) -> bool { !matches!(v, Null | Truth(false)) }

fn kind(v: &Json) -> &'static str {
    match v {
        Null => "null",
        Truth(_) => "a boolean",
        Number(_) => "a number",
        Text(_) => "a text",
        List(_) => "a list",
        Object(_) => "an object",
    }
}

fn rank(v: &Json) -> i64 {
    match v {
        Null => 0,
        Truth(b) => if *b { 2 } else { 1 },
        Number(_) => 3,
        Text(_) => 4,
        List(_) => 5,
        Object(_) => 6,
    }
}

fn order(a: &Json, b: &Json) -> Ordering {
    match (a, b) {
        (Number(x), Number(y)) => order_numbers(x, y),
        (Text(x), Text(y)) => order_text(x, y),
        (List(x), List(y)) => order_lists(x, y, order),
        (Object(x), Object(y)) => order_objects(x, y),
        _ => rank(a).cmp(&rank(b)),
    }
}

// By their names first, and by their values only when those are the same.
fn order_objects(a: &[Member], b: &[Member]) -> Ordering {
    let (x, y) = (by_name(a), by_name(b));
    let names = order_lists(&x, &y, |&i, &j| order_text(&a[i].name, &b[j].name));
    if names != Ordering::Equal { return names; }
    order_lists(&x, &y, |&i, &j| order(&a[i].value, &b[j].value))
}

// Where the members are, in the order of their names. Two of one name stay as they were.
fn by_name(members: &[Member]) -> Vec<usize> {
    let mut out: Vec<usize> = (0..members.len()).collect();
    out.sort_by(|&i, &j| order_text(&members[i].name, &members[j].name));
    out
}

// Of two members with one name, the later value counts, in the earlier place.
fn without_doubles(mut out: Vec<Member>) -> Vec<Member> {
    let sorted = by_name(&out);
    let mut gone = vec![false; out.len()];
    let mut first = 0;
    for i in 1..sorted.len() {
        if order_text(&out[sorted[first]].name, &out[sorted[i]].name) != Ordering::Equal {
            first = i;
            continue;
        }
        gone[sorted[i]] = true;
        out[sorted[first]].value = std::mem::replace(&mut out[sorted[i]].value, Null);
    }
    let mut kept = 0;
    for i in 0..out.len() {
        if gone[i] { continue; }
        out.swap(kept, i);
        kept += 1;
    }
    out.truncate(kept);
    out
}

fn find_member<'a>(members: &'a [Member], name: &str) -> Option<&'a Json> {
    for m in members { if order_text(&m.name, name) == Ordering::Equal { return Some(&m.value); } }
    None
}

fn child<'a>(v: &'a Json, key: &Json) -> Result<Option<&'a Json>, QueryErr> {
    match (v, key) {
        (Null, Text(_) | Number(_)) => Ok(None),
        (Object(members), Text(name)) => Ok(find_member(members, name)),
        (List(items), Number(n)) => Ok(position(n, items.len()).map(|at| &items[at])),
        _ => Err(Refused(format!("cannot take {} of {}", show_short(key), kind(v)))),
    }
}

// Where `n` points in a list, counted from the end when it is below zero, or none when it points outside.
fn position(n: &str, size: usize) -> Option<usize> {
    let x = float_of(n);
    let at = if x <= -1.0 { size as f64 - (-x).floor() } else { x.abs().floor() };
    if at >= 0.0 && at < size as f64 { Some(at as usize) } else { None }
}

fn elements(v: &Json) -> Result<Vec<&Json>, QueryErr> {
    match v {
        List(items) => Ok(items.iter().collect()),
        Object(members) => Ok(members.iter().map(|m| &m.value).collect()),
        _ => Err(Refused(format!("cannot go through {}", kind(v)))),
    }
}

fn show_short(v: &Json) -> String {
    match v {
        Text(_) | Number(_) => written(v, Layout::Compact),
        _ => kind(v).to_string(),
    }
}

// ---- Built-in functions, all from one value to one

fn keys(v: &Json) -> Result<Json, QueryErr> {
    match v {
        List(items) => Ok(List((0..items.len()).map(|i| Number(i.to_string())).collect())),
        Object(members) => Ok(List(by_name(members).into_iter().map(|i| Text(members[i].name.clone())).collect())),
        _ => Err(Refused(format!("{} has no keys", kind(v)))),
    }
}

fn length(v: &Json) -> Result<Json, QueryErr> {
    let n = match v {
        Null => 0,
        Truth(_) => return Err(Refused("a boolean has no length".to_string())),
        Number(n) => return Ok(Number(if is_negative(n) { opposite(n) } else { n.clone() })),
        Text(body) => characters(body).count(),
        List(items) => items.len(),
        Object(members) => members.len(),
    };
    Ok(Number(n.to_string()))
}

fn not_true(v: &Json) -> Result<Json, QueryErr> { Ok(Truth(!is_true(v))) }

fn negated(v: &Json) -> Result<Json, QueryErr> {
    match v {
        Number(n) => Ok(Number(opposite(n))),
        _ => Err(Refused(format!("cannot negate {}", kind(v)))),
    }
}

// ---- Queries

#[derive(Clone, Copy, PartialEq, Debug)]
enum Op { Pipe, Comma, Or, And, Eq, Ne, Lt, Le, Gt, Ge, Add, Sub, Mul, Div }

#[derive(Clone, Debug)]
enum Query {
    Here,
    Always(Json),
    Call(fn(&Json) -> Result<Json, QueryErr>),
    At(Box<Query>, Box<Query>),
    Each(Box<Query>),
    Choose(Box<Query>),
    Gather(Box<Query>),
    Build(Vec<Entry>),
    Join(Op, Box<Query>, Box<Query>),
}
#[derive(Clone, Debug)]
struct Entry { name: Query, value: Query }

// A higher `binds` holds its two sides more tightly.
#[derive(Clone, Copy)]
struct Infix { sign: &'static str, op: Op, binds: i64 }
const COMPARING: i64 = 4;
const ABOVE_COMMA: i64 = 2;

// A sign that starts with another comes first.
const INFIXES: [Infix; 14] = [
    Infix { sign: "|", op: Op::Pipe, binds: 0 },
    Infix { sign: ",", op: Op::Comma, binds: 1 },
    Infix { sign: "or", op: Op::Or, binds: 2 },
    Infix { sign: "and", op: Op::And, binds: 3 },
    Infix { sign: "==", op: Op::Eq, binds: 4 },
    Infix { sign: "!=", op: Op::Ne, binds: 4 },
    Infix { sign: "<=", op: Op::Le, binds: 4 },
    Infix { sign: "<", op: Op::Lt, binds: 4 },
    Infix { sign: ">=", op: Op::Ge, binds: 4 },
    Infix { sign: ">", op: Op::Gt, binds: 4 },
    Infix { sign: "+", op: Op::Add, binds: 5 },
    Infix { sign: "-", op: Op::Sub, binds: 5 },
    Infix { sign: "*", op: Op::Mul, binds: 6 },
    Infix { sign: "/", op: Op::Div, binds: 6 },
];

fn read_infix(r: &mut Reader) -> Option<Infix> {
    skip_space(r);
    INFIXES.into_iter().find(|i| has_word(&r.src, r.at, i.sign))
}

fn parse_query(src: String) -> Result<Query, SyntaxErr> {
    let mut r = reader_of(src);
    let q = read_query(&mut r, 0)?;
    if r.at < r.src.len() { return Err(wrong(&r, "expected the query to end")); }
    Ok(q)
}

// Reads operators that bind at least as tightly as `least`.
fn read_query(r: &mut Reader, least: i64) -> Result<Query, SyntaxErr> {
    let mut left = read_term(r)?;
    let mut most = 9;
    while let Some(next) = read_infix(r) {
        if next.binds < least || next.binds > most { break; }
        r.at += next.sign.len();
        let right = read_query(r, next.binds + 1)?;
        left = Query::Join(next.op, Box::new(left), Box::new(right));
        // `a < b < c` has no meaning.
        most = if next.binds == COMPARING { COMPARING - 1 } else { next.binds };
    }
    Ok(left)
}

fn read_term(r: &mut Reader) -> Result<Query, SyntaxErr> {
    r.steps += 1;
    if r.steps > DEEPEST { return Err(wrong(r, &format!("this query has more than {DEEPEST} parts"))); }
    skip_space(r);
    let c = peek(r);
    let mut q = if c == b'.' {
        r.at += 1;
        if is_name(peek(r)) || peek(r) == b'"' { read_field(r, Query::Here)? } else { Query::Here }
    } else if c == b'(' {
        r.at += 1;
        read_to(r, b')')?
    } else if c == b'[' {
        r.at += 1;
        skip_space(r);
        if take(r, b']') { Query::Always(List(Vec::new())) } else { Query::Gather(Box::new(read_to(r, b']')?)) }
    } else if c == b'{' {
        r.at += 1;
        Query::Build(read_entries(r)?)
    } else if c == b'"' {
        Query::Always(Text(read_text(r)?))
    } else if c.is_ascii_digit() {
        Query::Always(Number(read_number(r)?))
    } else if c == b'-' {
        r.at += 1;
        Query::Join(Op::Pipe, Box::new(read_term(r)?), Box::new(Query::Call(negated)))
    } else {
        read_word(r)?
    };
    loop {
        skip_space(r);
        if take(r, b'[') {
            r.steps += 1;
            skip_space(r);
            q = if take(r, b']') { Query::Each(Box::new(q)) } else { Query::At(Box::new(q), Box::new(read_to(r, b']')?)) };
        } else if take(r, b'.') {
            r.steps += 1;
            q = if peek(r) == b'[' { q } else { read_field(r, q)? };
        } else {
            return Ok(q);
        }
    }
}

// A query up to the bracket that closes it.
fn read_to(r: &mut Reader, close: u8) -> Result<Query, SyntaxErr> {
    let q = read_query(r, 0)?;
    expect(r, close, "expected an operator or a closing bracket")?;
    Ok(q)
}

fn read_field(r: &mut Reader, of: Query) -> Result<Query, SyntaxErr> {
    Ok(Query::At(Box::new(of), Box::new(Query::Always(Text(read_key(r)?)))))
}

fn read_key(r: &mut Reader) -> Result<String, SyntaxErr> {
    if peek(r) == b'"' { return read_text(r); }
    let name = read_name(r).to_string();
    if name.is_empty() || name.as_bytes()[0].is_ascii_digit() { return Err(wrong(r, "expected a name")); }
    Ok(name)
}

fn read_word(r: &mut Reader) -> Result<Query, SyntaxErr> {
    let start = r.at;
    let word = read_name(r).to_string();
    Ok(match word.as_str() {
        "null" => Query::Always(Null),
        "true" => Query::Always(Truth(true)),
        "false" => Query::Always(Truth(false)),
        "keys" => Query::Call(keys),
        "length" => Query::Call(length),
        "not" => Query::Call(not_true),
        "select" => Query::Choose(Box::new(read_argument(r)?)),
        "map" => Query::Gather(Box::new(Query::Join(Op::Pipe, Box::new(Query::Each(Box::new(Query::Here))), Box::new(read_argument(r)?)))),
        _ => {
            r.at = start;
            return Err(wrong(r, &if word.is_empty() { "expected a query".to_string() } else { format!("there is no function `{word}`") }));
        }
    })
}

fn read_argument(r: &mut Reader) -> Result<Query, SyntaxErr> {
    expect(r, b'(', "expected `(`")?;
    read_to(r, b')')
}

fn read_entries(r: &mut Reader) -> Result<Vec<Entry>, SyntaxErr> {
    let mut entries = Vec::new();
    skip_space(r);
    if take(r, b'}') { return Ok(entries); }
    loop {
        entries.push(read_entry(r)?);
        if ends(r, b'}', "expected `,` or `}`")? { return Ok(entries); }
    }
}

// `name: value`, `(query): value`, or a name alone, which takes the member of that name.
fn read_entry(r: &mut Reader) -> Result<Entry, SyntaxErr> {
    skip_space(r);
    if take(r, b'(') {
        let name = read_to(r, b')')?;
        expect(r, b':', "expected `:`")?;
        return Ok(Entry { name, value: read_query(r, ABOVE_COMMA)? });
    }
    let key = Query::Always(Text(read_key(r)?));
    skip_space(r);
    if take(r, b':') { return Ok(Entry { name: key, value: read_query(r, ABOVE_COMMA)? }); }
    Ok(Entry { name: key.clone(), value: Query::At(Box::new(Query::Here), Box::new(key)) })
}

// ---- Answering
// A query may give many answers. Each is lent to `out`, so nothing is copied on the way.

type Out<'a> = &'a mut dyn FnMut(&Json) -> Result<(), QueryErr>;

fn answer(q: &Query, v: &Json, out: Out) -> Result<(), QueryErr> {
    match q {
        Query::Here => out(v),
        Query::Always(x) => out(x),
        Query::Call(f) => out(&f(v)?),
        Query::At(from, key) => answer(key, v, &mut |k| {
            answer(from, v, &mut |x| out(child(x, k)?.unwrap_or(&Null)))
        }),
        Query::Each(from) => answer(from, v, &mut |x| {
            for e in elements(x)? { out(e)?; }
            Ok(())
        }),
        Query::Choose(wanted) => answer(wanted, v, &mut |x| if is_true(x) { out(v) } else { Ok(()) }),
        Query::Gather(from) => {
            let mut items = Vec::new();
            answer(from, v, &mut |x| {
                items.push(x.clone());
                Ok(())
            })?;
            out(&List(items))
        }
        Query::Build(entries) => answer_object(entries, v, Vec::new(), out),
        Query::Join(o, a, b) => answer_join(*o, a, b, v, out),
    }
}

fn answer_join(o: Op, a: &Query, b: &Query, v: &Json, out: Out) -> Result<(), QueryErr> {
    match o {
        Op::Pipe => answer(a, v, &mut |x| answer(b, x, out)),
        Op::Comma => {
            answer(a, v, out)?;
            answer(b, v, out)
        }
        Op::And | Op::Or => answer(a, v, &mut |x| {
            if is_true(x) == (o == Op::Or) { out(&Truth(o == Op::Or)) } else {
                answer(b, v, &mut |y| out(&Truth(is_true(y))))
            }
        }),
        _ => answer(b, v, &mut |y| answer(a, v, &mut |x| out(&combine(o, x, y)?))),
    }
}

// One object for each way to choose an answer for every entry.
fn answer_object(entries: &[Entry], v: &Json, made: Vec<Member>, out: Out) -> Result<(), QueryErr> {
    if entries.is_empty() { return out(&Object(without_doubles(made))); }
    answer(&entries[0].name, v, &mut |k| {
        answer(&entries[0].value, v, &mut |x| {
            let Text(name) = k else { return Err(Refused(format!("{} cannot name a member", kind(k)))) };
            let mut more = made.clone();
            more.push(Member { name: name.clone(), value: x.clone() });
            answer_object(&entries[1..], v, more, out)
        })
    })
}

fn combine(o: Op, a: &Json, b: &Json) -> Result<Json, QueryErr> {
    match o {
        Op::Eq => return Ok(Truth(order(a, b).is_eq())),
        Op::Ne => return Ok(Truth(order(a, b).is_ne())),
        Op::Lt => return Ok(Truth(order(a, b).is_lt())),
        Op::Le => return Ok(Truth(order(a, b).is_le())),
        Op::Gt => return Ok(Truth(order(a, b).is_gt())),
        Op::Ge => return Ok(Truth(order(a, b).is_ge())),
        Op::Pipe | Op::Comma | Op::Or | Op::And | Op::Add | Op::Sub | Op::Mul | Op::Div => {}
    }
    match (a, b) {
        (Null, _) if o == Op::Add => Ok(b.clone()),
        (Number(x), Number(y)) => compute(o, float_of(x), float_of(y)),
        (Text(x), Text(y)) if o == Op::Add => Ok(Text(format!("{x}{y}"))),
        (List(x), List(y)) if o == Op::Add => Ok(List(joined(x, y))),
        (List(x), List(y)) if o == Op::Sub => Ok(List(without(x, y))),
        (Object(x), Object(y)) if o == Op::Add => Ok(Object(without_doubles(joined(x, y)))),
        (_, Null) if o == Op::Add => Ok(a.clone()),
        _ => Err(Refused(format!("cannot compute {} {} {}", show_short(a), sign_of_op(o), show_short(b)))),
    }
}

fn sign_of_op(o: Op) -> &'static str { INFIXES.iter().find(|i| i.op == o).map_or("", |i| i.sign) }

fn compute(o: Op, x: f64, y: f64) -> Result<Json, QueryErr> {
    Ok(match o {
        Op::Add => computed(x + y),
        Op::Sub => computed(x - y),
        Op::Mul => computed(x * y),
        _ => {
            if y == 0.0 { return Err(Refused("cannot divide by zero".to_string())); }
            computed(x / y)
        }
    })
}

fn joined<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}

fn without(a: &[Json], b: &[Json]) -> Vec<Json> { a.iter().filter(|x| !contains(b, x)).cloned().collect() }

fn contains(v: &[Json], x: &Json) -> bool { v.iter().any(|y| order(x, y).is_eq()) }

// ---- Writing JSON

#[derive(Clone, Copy, PartialEq)]
enum Layout { Compact, Indented }

fn written(v: &Json, how: Layout) -> String {
    let mut out = String::new();
    write(&mut out, v, how, 0);
    out
}

fn write(out: &mut String, v: &Json, how: Layout, depth: usize) {
    match v {
        Null => out.push_str("null"),
        Truth(b) => out.push_str(if *b { "true" } else { "false" }),
        Number(n) => out.push_str(n),
        Text(body) => write_text(out, body),
        List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_break(out, how, depth + 1);
                write(out, item, how, depth + 1);
            }
            if !items.is_empty() { write_break(out, how, depth); }
            out.push(']');
        }
        Object(members) => {
            out.push('{');
            for (i, m) in members.iter().enumerate() {
                if i > 0 { out.push(','); }
                write_break(out, how, depth + 1);
                write_text(out, &m.name);
                out.push_str(if how == Layout::Indented { ": " } else { ":" });
                write(out, &m.value, how, depth + 1);
            }
            if !members.is_empty() { write_break(out, how, depth); }
            out.push('}');
        }
    }
}

fn write_text(out: &mut String, body: &str) {
    out.push('"');
    out.push_str(body);
    out.push('"');
}

fn write_break(out: &mut String, how: Layout, depth: usize) {
    if how == Layout::Compact { return; }
    out.push('\n');
    for _ in 0..depth { out.push_str("  "); }
}

// ---- The program

enum Stopped { Syntax(SyntaxErr), Query(QueryErr) }

fn answer_all(q: &Query, src: String, how: Layout, print: &mut dyn FnMut(&str)) -> Result<(), Stopped> {
    let mut r = reader_of(src);
    while let Some(v) = next_value(&mut r).map_err(Stopped::Syntax)? {
        answer(q, &v, &mut |x| {
            print(&written(x, how));
            Ok(())
        }).map_err(Stopped::Query)?;
    }
    Ok(())
}

const BAD_USAGE: u8 = 2;
const BAD_QUERY: u8 = 3;
const BAD_INPUT: u8 = 5;

fn run() -> u8 {
    let args: Vec<String> = std::env::args().collect();
    let how = if args.len() > 1 && args[1] == "-c" { Layout::Compact } else { Layout::Indented };
    let first = if how == Layout::Compact { 2 } else { 1 };
    if args.len() != first + 2 {
        eprintln!("usage: jq [-c] <query> <file>");
        return BAD_USAGE;
    }
    let q = match parse_query(args[first].clone()) {
        Ok(q) => q,
        Err(SyntaxErr(_, col, why)) => {
            eprintln!("query, column {col}: {why}");
            return BAD_QUERY;
        }
    };
    let path = &args[first + 1];
    let src = match std::fs::read_to_string(path) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return BAD_USAGE;
        }
    };
    match answer_all(&q, src, how, &mut |s| println!("{s}")) {
        Ok(()) => 0,
        Err(stopped) => {
            match stopped {
                Stopped::Syntax(SyntaxErr(line, col, why)) => eprintln!("{path}:{line}:{col}: {why}"),
                Stopped::Query(Refused(why)) => eprintln!("{path}: {why}"),
            }
            BAD_INPUT
        }
    }
}

fn main() -> ExitCode {
    with_deep_stack(|| ExitCode::from(run()))
}

// Deep values take more stack than a thread has unasked.
fn with_deep_stack<T: Send + 'static>(f: fn() -> T) -> T {
    std::thread::Builder::new().stack_size(256 << 20).spawn(f).unwrap().join().unwrap()
}

// ---- Tests

#[cfg(test)]
mod tests {
    use super::*;

    fn try_out(q: &str, src: &str) -> String {
        let mut out = String::new();
        let parsed = match parse_query(q.to_string()) {
            Ok(q) => q,
            Err(SyntaxErr(_, col, why)) => return format!("query {col}: {why}"),
        };
        match answer_all(&parsed, src.to_string(), Layout::Compact, &mut |s| out += &format!("{s} ")) {
            Ok(()) => {}
            Err(Stopped::Syntax(SyntaxErr(line, col, why))) => out += &format!("{line}:{col}: {why}"),
            Err(Stopped::Query(Refused(why))) => out += &why,
        }
        out.trim().to_string()
    }

    fn expect_all(cases: &[[&str; 3]]) {
        for [q, src, want] in cases { assert_eq!(try_out(q, src), *want, "{q} on {src}"); }
    }

    #[test]
    fn pieces() {
        assert!(!has_word("nullify", 0, "null") && has_word("1<=2", 1, "<="));
        assert_eq!([hex("00e9", 0), hex("00g9", 0), hex("00E", 0)], [Some(233), None, None]);
        assert_eq!(one_spelling("a\\/\\u0041\\u000a\\u00E9"), "a/A\\n\u{e9}");
        assert_eq!(one_spelling("\\uD83D\\ude00\\u0001\\u0022"), "\u{1f600}\\u0001\\\"");
        assert_eq!(one_spelling("\\ud83d"), "\u{fffd}");
        assert!(order_text("\\u00e9", "\u{e9}").is_eq() && order_text("a\\n", "a ").is_lt() && order_text("b", "ab").is_gt());
        assert_eq!(decimal_of("-120.50e1"), Decimal { negative: true, digits: "1205".to_string(), point: 4 });
        assert_eq!(decimal_of("0e9"), Decimal { negative: false, digits: String::new(), point: 0 });
        assert_eq!([exponent("e-5"), exponent("E99999999999999999999")], [-5, 1000000000]);
        assert!(order_numbers("1.0", "1e0").is_eq() && order_numbers("-0", "0").is_eq() && order_numbers("-2", "-10").is_gt());
        assert!(order_numbers("10000000000000000000001", "1e22").is_gt());
        assert_eq!([opposite("-1.50"), opposite("2")], ["1.50", "-2"]);
        assert_eq!([float_of("9007199254740993"), float_of("1e999")], [9007199254740992.0, f64::MAX]);
        assert_eq!([position("1.7", 3), position("-1.7", 3), position("1e30", 3)], [Some(1), Some(2), None]);
    }

    #[test]
    fn values_print_back_as_they_came() {
        let src = "[1.000,1E2,-0,123456789012345678901234567890,\"\u{e9}\\n\",true,false,null,{\"a\":{}},[]]";
        expect_all(&[
            [".", src, src],
            [".", " 1 \"a\"\n[ ] ", "1 \"a\" []"],
            [".", "", ""],
            [".", "\u{feff}1", "1"],
            [".", "{\"a\":1,\"b\":2,\"\\u0061\":3}", "{\"a\":3,\"b\":2}"],
            [".", "\"\\/\\u0041\\ud83d\\ude00\\ud800\"", "\"/A\u{1f600}\u{fffd}\""],
        ]);
    }

    #[test]
    fn indented() {
        let q = parse_query("{a: [1, {}], b: []}".to_string()).unwrap();
        let mut out = String::new();
        assert!(answer_all(&q, "null".to_string(), Layout::Indented, &mut |s| out += s).is_ok());
        assert_eq!(out, "{\n  \"a\": [\n    1,\n    {}\n  ],\n  \"b\": []\n}");
    }

    #[test]
    fn what_is_not_json_is_refused_where_it_goes_wrong() {
        expect_all(&[
            [".", "[1,\n \u{e9}]", "2:2: expected a value"],
            [".", "nul\u{e9}", "1:1: expected a value"],
            [".", "[1 2]", "1:4: expected `,` or `]`"],
            [".", "{\"a\" 1}", "1:6: expected `:`"],
            [".", "{a:1}", "1:2: expected a text in quotes"],
            [".", "[1", "1:3: expected `,` or `]`, and the text ends here"],
            [".", "\"a", "1:3: a text may not hold a line break or another control character, and the text ends here"],
            [".", "\"\\x\"", "1:3: there is no such escape"],
            [".", "\"\\u00g0\"", "1:4: expected four hexadecimal digits"],
            [".", "01", "1:2: this does not belong in a number"],
            [".", "1.", "1:3: expected a digit, and the text ends here"],
            [".", "1 [}", "1 1:4: expected a value"],
        ]);
    }

    #[test]
    fn nesting_ends_in_an_error_not_in_a_full_stack() {
        with_deep_stack(|| {
            let deep = "[".repeat(DEEPEST + 2);
            assert!(try_out(".", &deep).starts_with("1:1002: this is nested more than 1000 deep"));
            assert_eq!(try_out(&deep, "1"), "query 1001: this query has more than 1000 parts");
            let long = format!("1{}", "+1".repeat(DEEPEST));
            assert_eq!(try_out(&long, "1"), "query 2001: this query has more than 1000 parts");
        });
    }

    #[test]
    fn paths() {
        let src = "{\"a\":[{\"b\":1},{\"b\":2}],\"c d\":null}";
        expect_all(&[
            [".a[0].b, .a.[1].\"b\", .[\"a\"][-1][\"b\"]", src, "1 2 2"],
            [".a[].b", src, "1 2"],
            [".\"c d\".x, .nothing, .a[9]", src, "null null null"],
            [".a.b", src, "cannot take \"b\" of a list"],
            [".a[] | .[]", src, "1 2"],
            [".[\"\\u00e9\"]", "{\"\u{e9}\":1}", "1"],
            ["[[1,2],[3,4]] | .[0,1][0,1]", "0", "1 3 2 4"],
            [".[]", "7", "cannot go through a number"],
        ]);
    }

    #[test]
    fn combinations() {
        expect_all(&[
            ["[(1,2) + (10,20)]", "0", "[11,12,21,22]"],
            ["{a: (1,2), (\"b\",\"c\"): .}", "0", "{\"a\":1,\"b\":0} {\"a\":1,\"c\":0} {\"a\":2,\"b\":0} {\"a\":2,\"c\":0}"],
            ["{a, \"b\", c: 3}", "{\"a\":1,\"b\":2}", "{\"a\":1,\"b\":2,\"c\":3}"],
            ["map(select(. > 1 and . != 3)), (map(. * 2) | length)", "[1,2,3,4]", "[2,4] 4"],
            ["1, 2 | . + 1", "0", "2 3"],
            ["[true, null | not]", "0", "[false,true]"],
            ["[(true, false) or (true, false)]", "0", "[true,true,false]"],
            ["keys", "{\"b\":1,\"\u{e9}\":2,\"a\":3}", "[\"a\",\"b\",\"\u{e9}\"]"],
            ["keys", "[5,6]", "[0,1]"],
            ["[.[] | length]", "[null,-1.50,\"\\u00e9\u{1f600}\\n\",[1],{}]", "[0,1.50,3,1,0]"],
        ]);
    }

    #[test]
    fn arithmetic() {
        expect_all(&[
            ["1 - 2 - 3, 2 + 3 * 4, (2 + 3) * 4, 1 / 4, -(1)", "0", "-4 14 20 0.25 -1"],
            ["0.1 + 0.2, 1e300 * 1e300, 10 / 4 * 2", "0", "0.30000000000000004 1.7976931348623157e308 5"],
            ["\"a\" + \"\\u00e9\", [1] + [2], {a: 1} + {a: 2, b: 3}, null + 1", "0", "\"a\u{e9}\" [1,2] {\"a\":2,\"b\":3} 1"],
            ["[1, 2, 1.0, 3] - [1]", "0", "[2,3]"],
            ["1 / 0", "0", "cannot divide by zero"],
            ["1 + \"a\"", "0", "cannot compute 1 + \"a\""],
        ]);
    }

    #[test]
    fn everything_has_an_order() {
        expect_all(&[
            ["[null < false, false < true, true < -1, 9 < \"\", \"z\" < [], [9] < {}]", "0", "[true,true,true,true,true,true]"],
            ["1.0 == 1, 1e2 == 100, \"\\u00e9\" == \"\u{e9}\", {a: 1, b: 2} == {b: 2, a: 1}, [1, 2] < [1, 3], 123456789012345678901 < 123456789012345678902", "0", "true true true true true true"],
            ["1 < 2 < 3", "0", "query 7: expected the query to end"],
        ]);
    }

    #[test]
    fn queries_that_are_not_understood() {
        expect_all(&[
            ["", "0", "query 1: expected a query, and the text ends here"],
            ["foo", "0", "query 1: there is no function `foo`"],
            ["(1", "0", "query 3: expected an operator or a closing bracket, and the text ends here"],
            ["map", "0", "query 4: expected `(`, and the text ends here"],
            ["..", "0", "query 3: expected a name, and the text ends here"],
            ["1 1", "0", "query 3: expected the query to end"],
        ]);
    }
}
