//! JSON, as far as the tool reads and writes it: whole numbers only.

use crate::unseen;
use std::fmt::{Display, Formatter, Result as Fmt};

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    List(Vec<Json>),
    Map(Vec<(String, Json)>),
}

pub fn text(s: impl Into<String>) -> Json {
    Json::Str(s.into())
}

pub fn map<const N: usize>(entries: [(&str, Json); N]) -> Json {
    Json::Map(entries.map(|(k, v)| (k.to_string(), v)).to_vec())
}

pub fn list(items: impl IntoIterator<Item = Json>) -> Json {
    Json::List(items.into_iter().collect())
}

const ESCAPES: &[(char, char)] = &[('"', '"'), ('\\', '\\'), ('/', '/'), ('b', '\u{8}'), ('f', '\u{c}'), ('n', '\n'), ('r', '\r'), ('t', '\t')];

impl Display for Json {
    fn fmt(&self, f: &mut Formatter) -> Fmt {
        let list = |f: &mut Formatter, open: &str, close: &str, items: Vec<String>| write!(f, "{open}{}{close}", items.join(", "));
        match self {
            Json::Null => write!(f, "null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Int(n) => write!(f, "{n}"),
            Json::Str(s) => {
                write!(f, "\"")?;
                for c in s.chars() {
                    match ESCAPES.iter().find(|e| e.1 == c && c != '/') {
                        Some((short, _)) => write!(f, "\\{short}")?,
                        None if c.is_control() || unseen::why(c).is_some() => c.encode_utf16(&mut [0; 2]).iter().try_for_each(|half| write!(f, "\\u{half:04x}"))?,
                        None => write!(f, "{c}")?,
                    }
                }
                write!(f, "\"")
            }
            Json::List(items) => list(f, "[", "]", items.iter().map(Json::to_string).collect()),
            Json::Map(items) => list(f, "{", "}", items.iter().map(|(k, v)| format!("{}: {v}", text(k.as_str()))).collect()),
        }
    }
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        if let Json::Map(items) = self { items.iter().find(|i| i.0 == key).map(|i| &i.1) } else { None }
    }

    pub fn str(&self, key: &str) -> Option<&str> {
        if let Some(Json::Str(s)) = self.get(key) { Some(s) } else { None }
    }

    /// `None` when `src` is not one JSON value.
    pub fn read(src: &str) -> Option<Json> {
        let mut rest = src;
        let value = value(&mut rest, 0)?;
        rest.trim_start().is_empty().then_some(value)
    }
}

/// How deep values may nest, so that hostile input cannot exhaust the stack.
const DEPTH: usize = 100;

fn take(rest: &mut &str, word: &str) -> bool {
    *rest = rest.trim_start();
    let hit = rest.starts_with(word);
    *rest = &rest[if hit { word.len() } else { 0 }..];
    hit
}

fn value(rest: &mut &str, depth: usize) -> Option<Json> {
    if depth > DEPTH {
        return None;
    }
    for (word, value) in [("null", Json::Null), ("true", Json::Bool(true)), ("false", Json::Bool(false))] {
        if take(rest, word) {
            return Some(value);
        }
    }
    if take(rest, "\"") {
        return string(rest).map(Json::Str);
    }
    if take(rest, "[") {
        return items(rest, "]", |rest| value(rest, depth + 1)).map(Json::List);
    }
    if take(rest, "{") {
        let entry = |rest: &mut &str| {
            let key = take(rest, "\"").then(|| string(rest))??;
            Some((key, take(rest, ":").then(|| value(rest, depth + 1))??))
        };
        return items(rest, "}", entry).map(Json::Map);
    }
    let len = rest.find(|c: char| !(c.is_ascii_digit() || c == '-')).unwrap_or(rest.len());
    let number = rest[..len].parse().ok()?;
    *rest = &rest[len..];
    Some(Json::Int(number))
}

fn items<T>(rest: &mut &str, close: &str, one: impl Fn(&mut &str) -> Option<T>) -> Option<Vec<T>> {
    let mut out = Vec::new();
    if take(rest, close) {
        return Some(out);
    }
    loop {
        out.push(one(rest)?);
        if take(rest, close) {
            return Some(out);
        }
        take(rest, ",").then_some(())?;
    }
}

/// What follows an opening quote, up to and with the closing one.
fn string(rest: &mut &str) -> Option<String> {
    let mut chars = rest.chars();
    let mut out = String::new();
    loop {
        match chars.next()? {
            '"' => break,
            '\\' => match chars.next()? {
                'u' => {
                    let high = unit(&mut chars)?;
                    let paired = (0xd800..0xdc00).contains(&high);
                    let units = if paired { vec![high, (chars.next()? == '\\' && chars.next()? == 'u').then(|| unit(&mut chars))??] } else { vec![high] };
                    out += &String::from_utf16(&units).ok()?;
                }
                c => out.push(ESCAPES.iter().find(|e| e.0 == c)?.1),
            },
            c if c < ' ' => return None,
            c => out.push(c),
        }
    }
    *rest = chars.as_str();
    Some(out)
}

fn unit(chars: &mut std::str::Chars) -> Option<u16> {
    let digits = chars.as_str().get(..4)?;
    *chars = chars.as_str()[4..].chars();
    digits.bytes().all(|b| b.is_ascii_hexdigit()).then(|| u16::from_str_radix(digits, 16).ok())?
}
