//! Text to tokens. A newline survives only where it ends a statement.

use crate::ast::Span;
use crate::diag::{Class, Diag, Edit};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Name(String),
    /// A keyword or an operator.
    Sym(&'static str),
    Int(i128),
    Float(f64),
    /// The raw text between the quotes; the parser splits it into parts.
    Str(String),
    Char(u32),
    Newline,
    End,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub at: Span,
}

const KEYWORDS: &[&str] = &[
    "import", "pub", "type", "const", "interface", "impl", "for", "test", "struct", "enum", "copy", "linear",
    "derives", "invariant", "fn", "access", "iter", "interrupt", "extern", "needs", "fails", "requires", "ensures",
    "changes", "audit", "example", "traps", "let", "var", "defer", "errdefer", "return", "break", "continue", "yield",
    "assert", "fail", "par", "in", "while", "with", "else", "mut", "move", "if", "match", "nursery", "within", "all",
    "any", "try", "await", "box", "catch", "and", "or", "not", "true", "false", "fnptr",
];

/// Longest first, so the first match is the right one.
const OPERATORS: &[&str] = &[
    "<<=", ">>=", "+%=", "-%=", "*%=", "|=", "&=", "^=", "+=", "-=", "*=", "/=", "%=", "->", "=>", "==", "!=", "<=",
    ">=", "<<", ">>", "+%", "-%", "*%", "..", "-", "+", "*", "/", "%", "&", "|", "^", "~", "<", ">", "=", "(", ")",
    "{", "}", "[", "]", ",", ".", ":", "?",
];

/// A line that ends in one of these goes on.
const CONTINUES_AFTER: &[&str] = &[
    "<<=", ">>=", "+%=", "-%=", "*%=", "|=", "&=", "^=", "+=", "-=", "*=", "/=", "%=", "->", "=>", "==", "!=", "<=",
    ">=", "<<", ">>", "+%", "-%", "*%", "..", "-", "+", "*", "/", "%", "&", "|", "^", "<", ">", "=", "(", "{", "[",
    ",", ".", ":", "and", "or", "not",
];

/// A line that starts with one of these belongs to the line before.
const CONTINUES_BEFORE: &[&str] = &[
    "requires", "ensures", "audit", "example", "traps", "changes", "fails", "needs", "invariant", "derives", ".",
    "and", "or", "catch", "else",
];

const ESCAPES: &[(char, char)] = &[('n', '\n'), ('t', '\t'), ('r', '\r'), ('\\', '\\'), ('"', '"'), ('\'', '\''), ('{', '{')];

/// Lexes `src[from.start..from.end]`, with positions counted from `from`.
pub fn lex(src: &str, from: Span) -> Result<Vec<Token>, Diag> {
    let mut out: Vec<Token> = Vec::new();
    let mut open: Vec<&str> = Vec::new();
    let mut at = from;
    let text = &src[..from.end];
    while at.start < text.len() {
        let rest = &text[at.start..];
        let first = rest.chars().next().unwrap();
        let (tok, len) = if first == ' ' || first == '\t' || first == '\r' {
            (None, 1)
        } else if rest.starts_with("//") {
            (None, rest.find('\n').unwrap_or(rest.len()))
        } else if first == '\n' {
            (Some(Tok::Newline), 1)
        } else if first.is_ascii_digit() {
            let (tok, len) = number(rest).ok_or_else(|| Diag::new("E0002", here(at, 1), "this is not a number".into()))?;
            (Some(tok), len)
        } else if first.is_alphabetic() || first == '_' {
            let len = rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len());
            let word = &rest[..len];
            let tok = KEYWORDS.iter().find(|k| **k == word).map_or_else(|| Tok::Name(word.into()), |k| Tok::Sym(k));
            (Some(tok), len)
        } else if first == '"' || first == '\'' {
            let len = closing(rest, first).map_err(|brace| match brace {
                Some(i) => brace_meant(Span { col: at.col + rest[..i].chars().count() as u32, start: at.start + i, end: at.start + i + 1, ..at }),
                None => Diag::new("E0002", here(at, 1), "this quote is never closed".into()),
            })?;
            let inner = &rest[1..len - 1];
            if first == '"' {
                (Some(Tok::Str(inner.into())), len)
            } else {
                let mut chars = inner.chars();
                let c = character(&mut chars, here(at, len))?;
                if chars.next().is_some() {
                    return Err(Diag::new("E0002", here(at, len), "a character literal holds one character".into()));
                }
                (Some(Tok::Char(c as u32)), len)
            }
        } else if let Some(op) = OPERATORS.iter().find(|op| rest.starts_with(**op)) {
            match *op {
                "(" | "[" | "{" => open.push(op),
                ")" | "]" | "}" => drop(open.pop()),
                _ => {}
            }
            (Some(Tok::Sym(op)), op.len())
        } else {
            let mut d = Diag::new("E0002", here(at, first.len_utf8()), format!("unexpected character `{first}`"));
            if first == ';' {
                d.fix(Class::Mechanical, "a new line ends a statement, and nothing else does", vec![Edit::Replace(d.at, "\n".into())]);
            }
            return Err(d);
        };
        let span = here(at, len);
        match tok {
            Some(Tok::Newline) => {
                if !matches!(open.last(), Some(&"(") | Some(&"[")) && !matches!(out.last(), Some(Token { tok: Tok::Newline, .. })) {
                    out.push(Token { tok: Tok::Newline, at: span });
                }
                at.line += 1;
                at.col = 1;
            }
            Some(tok) => {
                out.push(Token { tok, at: span });
                at.col += rest[..len].chars().count() as u32;
            }
            None => at.col += rest[..len].chars().count() as u32,
        }
        at.start += len;
    }
    let is = |t: Option<&Token>, set: &[&str]| matches!(t, Some(Token { tok: Tok::Sym(s), .. }) if set.contains(s));
    let mut kept: Vec<Token> = Vec::with_capacity(out.len() + 1);
    for i in 0..out.len() {
        let joins = out[i].tok == Tok::Newline && (is(kept.last(), CONTINUES_AFTER) || is(out.get(i + 1), CONTINUES_BEFORE));
        if !joins {
            kept.push(out[i].clone());
        }
    }
    kept.push(Token { tok: Tok::End, at: here(at, 0) });
    Ok(kept)
}

fn here(at: Span, len: usize) -> Span {
    Span { end: at.start + len, ..at }
}

/// Length up to and including the closing quote, or where a `{` stands that is never closed.
fn closing(rest: &str, quote: char) -> Result<usize, Option<usize>> {
    let mut at = 1;
    while let Some(c) = rest[at..].chars().next() {
        at += match c {
            '\\' if rest[at..].starts_with("\\u{") => 3,
            '\\' => 1 + rest[at + 1..].chars().next().map_or(0, char::len_utf8),
            '\n' => return Err(None),
            '{' if quote == '"' => value(&rest[at..]).ok_or(Some(at))?,
            c if c == quote => return Ok(at + 1),
            c => c.len_utf8(),
        };
    }
    Err(None)
}

pub fn brace_meant(at: Span) -> Diag {
    let mut d = Diag::new("E0002", at, "a `{` in a string starts a value, up to its `}`".into());
    d.fix(Class::Semantic, "write `\\{` for a brace", vec![Edit::before(at, "\\")]);
    d
}

/// Length of a `{ }` inside a string. What is between may hold braces and strings of its own.
pub fn value(rest: &str) -> Option<usize> {
    let (mut at, mut open) = (0, 0);
    while let Some(c) = rest[at..].chars().next() {
        at += match c {
            '"' | '\'' => closing(&rest[at..], c).ok()?,
            '\\' => 1 + rest[at + 1..].chars().next().map_or(0, char::len_utf8),
            '\n' => return None,
            c => c.len_utf8(),
        };
        open += i32::from(c == '{') - i32::from(c == '}');
        if open == 0 {
            return Some(at);
        }
    }
    None
}

/// Reads one character, resolving an escape.
pub fn character(chars: &mut std::str::Chars, at: Span) -> Result<char, Diag> {
    let bad = |what: String| Diag::new("E0002", at, what);
    match chars.next() {
        None => Err(bad("empty character literal".into())),
        Some('\\') => match chars.next() {
            Some('u') if chars.as_str().starts_with('{') => {
                let body = chars.as_str();
                let end = body.find('}').ok_or_else(|| bad("`\\u{` is never closed".into()))?;
                *chars = body[end + 1..].chars();
                u32::from_str_radix(&body[1..end], 16).ok().and_then(char::from_u32).ok_or_else(|| bad("not a Unicode character".into()))
            }
            c => ESCAPES.iter().find(|(e, _)| Some(*e) == c).map(|(_, c)| *c).ok_or_else(|| match c {
                Some('}') => bad("`}` takes no backslash; only `{` does".into()),
                _ => bad("unknown escape; there are `\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\{` and `\\u{…}`".into()),
            }),
        },
        Some(c) => Ok(c),
    }
}

fn number(rest: &str) -> Option<(Tok, usize)> {
    let digits = |s: &str, ok: fn(char) -> bool| s.find(|c| !(ok(c) || c == '_')).unwrap_or(s.len());
    for (prefix, radix, ok) in [("0x", 16, (|c| c.is_ascii_hexdigit()) as fn(char) -> bool), ("0b", 2, |c| c == '0' || c == '1')] {
        if let Some(body) = rest.strip_prefix(prefix) {
            let n = digits(body, ok);
            return Some((Tok::Int(i128::from_str_radix(&body[..n].replace('_', ""), radix).ok()?), n + 2));
        }
    }
    let decimal: fn(char) -> bool = |c| c.is_ascii_digit();
    let whole = digits(rest, decimal);
    let mut len = whole;
    let starts_digit = |s: &str| s.starts_with(|c: char| c.is_ascii_digit());
    if rest[len..].starts_with('.') && starts_digit(&rest[len + 1..]) {
        len += 1 + digits(&rest[len + 1..], decimal);
    }
    if let Some(exp) = rest[len..].strip_prefix(['e', 'E']) {
        let sign = usize::from(exp.starts_with(['+', '-']));
        if starts_digit(&exp[sign..]) {
            len += 1 + sign + digits(&exp[sign..], decimal);
        }
    }
    let text = rest[..len].replace('_', "");
    Some((if len == whole { Tok::Int(text.parse().ok()?) } else { Tok::Float(text.parse().ok()?) }, len))
}
