//! Text to tokens. A newline survives only where it ends a statement.

use crate::ast::Span;
use crate::diag::{Class, Diag, Edit};
use crate::unseen;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Name(String),
    /// A keyword or an operator.
    Sym(&'static str),
    Int(i128),
    Float(f64),
    /// What stands between the quotes, as it is written; the parser splits it into parts.
    Str(String),
    /// A raw text, which means what stands in it.
    Raw(String),
    Char(u32),
    Newline,
    End,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub at: Span,
}

pub const KEYWORDS: &[&str] = &[
    "import", "pub", "type", "const", "interface", "impl", "for", "struct", "enum", "copy", "linear",
    "derives", "invariant", "fn", "access", "iter", "interrupt", "extern", "needs", "fails", "requires", "ensures",
    "changes", "audit", "example", "traps", "let", "var", "defer", "errdefer", "return", "break", "continue", "yield",
    "assert", "fail", "par", "in", "while", "with", "else", "mut", "move", "if", "match", "nursery", "try", "await", "box", "catch", "and", "or", "not", "true", "false", "fnptr",
];

/// Words only in the one place where they mean something, and names everywhere else. The lexer reads each as a name, and
/// the parser turns it into a word where it takes it as one.
pub const FREE: &[&str] = &["within", "all", "any", "test"];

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

/// How many levels what is written may have: blocks, brackets, operators, types and patterns that are parts of each other.
/// Each step after this one goes down them, and so does Clang.
pub const DEEP: usize = 1000;

pub fn too_deep(at: Span) -> Diag {
    let mut d = Diag::new("E0002", at, format!("this is more than {DEEP} levels deep in what is around it"));
    d.hint("give a part of it a name, or put it into a function");
    d
}

/// What is wrong with the first one in `src[from.start..from.end]`, and which it is. Places are counted from `from`.
pub fn unseen(code: &'static str, src: &str, from: Span) -> Option<(Diag, char)> {
    let text = &src[from.start..from.end];
    let (i, c, why) = text.char_indices().find_map(|(i, c)| Some((i, c, unseen::why(c)?)))?;
    let at = from.past(&text[..i]);
    let d = Diag::new(code, Span { end: at.start + c.len_utf8(), ..at }, format!("the character U+{:04X} is not seen, and {why}", u32::from(c)));
    Some((d, c))
}

/// The way out for text that is full of braces and quotes.
pub const RAW_HINT: &str = "or write the whole text raw, where nothing is special: `r#\"…\"#`";

const ESCAPES: &[(char, char)] = &[('n', '\n'), ('t', '\t'), ('r', '\r'), ('\\', '\\'), ('"', '"'), ('\'', '\''), ('{', '{')];

/// Lexes `src[from.start..from.end]`, with positions counted from `from`.
pub fn lex(src: &str, from: Span, slips: &mut Vec<Diag>) -> Result<Vec<Token>, Diag> {
    let mut out: Vec<Token> = Vec::new();
    let mut open: Vec<&str> = Vec::new();
    let mut at = from;
    let text = &src[..from.end];
    if let Some((mut d, c)) = unseen("E0002", src, from) {
        d.hint(format!("write `{}` in a text that needs it, and its number in a comment", unseen::number(c)));
        return Err(d);
    }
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
            if let Some(d) = parted(here(at, len), &rest[..len], &tok, &rest[len..]) {
                return Err(d);
            }
            (Some(tok), len)
        } else if let Some(raw) = raw(rest) {
            let len = raw.len.ok_or_else(|| raw.never_closed(at))?;
            if raw.close == "\"" {
                return Err(unmarked(here(at, len), &rest[len..]));
            }
            (Some(Tok::Raw(rest[raw.open..len - raw.close.len()].into())), len)
        } else if begins_word(first) {
            let len = word(rest);
            let word = &rest[..len];
            let tok = KEYWORDS.iter().find(|k| **k == word).map_or_else(|| Tok::Name(word.into()), |k| Tok::Sym(k));
            (Some(tok), len)
        } else if first == '"' || first == '\'' {
            let len = closing(rest, first, 0).map_err(|what| match what {
                Unclosed::Quote => Diag::new("E0002", here(at, 1), "this quote is never closed".into()),
                Unclosed::Brace(i) => brace_meant(rest, at, i),
                Unclosed::Raw(i, raw) => raw.never_closed(at.past(&rest[..i])),
                Unclosed::Deep(i) => too_deep(at.past(&rest[..i])),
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
            if first.is_alphanumeric() {
                d.message = format!("a name has only the letters `a` to `z`, in both sizes, digits and `_`, and no `{first}`");
            }
            if first != ';' || matches!(open.last(), Some(&"(") | Some(&"[")) {
                return Err(d);
            }
            let last = rest[1..].lines().next().is_none_or(|l| l.trim().is_empty());
            d.fix(Class::Mechanical, "a new line ends a statement, and nothing else does", vec![Edit::Replace(d.at, if last { "" } else { "\n" }.into())]);
            slips.push(d);
            (Some(Tok::Newline), 1)
        };
        let span = here(at, len);
        match tok {
            Some(Tok::Newline) => {
                if !matches!(open.last(), Some(&"(") | Some(&"[")) && !matches!(out.last(), Some(Token { tok: Tok::Newline, .. })) {
                    out.push(Token { tok: Tok::Newline, at: span });
                }
            }
            Some(tok) => out.push(Token { tok, at: span }),
            None => {}
        }
        at = at.past(&rest[..len]);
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

fn begins_word(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn word(rest: &str) -> usize {
    rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len())
}

/// A raw text, `r#"…"#`, with as many `#` as its writer chose.
pub struct Raw {
    /// Length of what begins it.
    open: usize,
    close: String,
    /// Length of all of it, if it is closed.
    len: Option<usize>,
}

impl Raw {
    fn never_closed(&self, at: Span) -> Diag {
        Diag::new("E0002", here(at, self.open), format!("this raw text is never closed; it ends at the first `{}`", self.close))
    }
}

/// The raw text that `rest` begins with. One without a `#` is refused, but it has to be found first.
fn raw(rest: &str) -> Option<Raw> {
    let marked = rest.strip_prefix('r')?;
    let marks = marked.len() - marked.trim_start_matches('#').len();
    let inside = marked[marks..].strip_prefix('"')?;
    let (open, close) = (marks + 2, format!("\"{}", "#".repeat(marks)));
    let len = inside.find(&close).map(|i| open + i + close.len());
    Some(Raw { open, close, len })
}

/// `r"…"`, which other languages have. The repair is sure only where the text cannot go on behind its first quote.
fn unmarked(at: Span, behind: &str) -> Diag {
    let mut d = Diag::new("E0002", at, "a raw text has a `#` on both sides: `r#\"…\"#`".into());
    if behind.is_empty() || behind.starts_with([' ', '\t', '\r', '\n', ',', ')', ']', '}']) {
        d.fix(Class::Mechanical, "write both `#`", vec![Edit::before(Span { start: at.start + 1, ..at }, "#"), Edit::after(at, "#")]);
    }
    d
}

/// What the end of a line, or of the file, came before. The numbers say how far in it begins.
pub enum Unclosed {
    Quote,
    Brace(usize),
    Raw(usize, Raw),
    /// It may be closed, but nobody looks further in.
    Deep(usize),
}

impl Unclosed {
    /// As seen from around something that begins at `at`. There the brace is what is wrong, but a raw text says so itself.
    fn inside(self, at: usize) -> Unclosed {
        match self {
            Unclosed::Quote | Unclosed::Brace(_) => Unclosed::Brace(at),
            Unclosed::Raw(i, raw) => Unclosed::Raw(at + i, raw),
            Unclosed::Deep(i) => Unclosed::Deep(at + i),
        }
    }
}

/// Length up to and including the closing quote.
fn closing(rest: &str, quote: char, deep: usize) -> Result<usize, Unclosed> {
    let mut at = 1;
    while let Some(c) = rest[at..].chars().next() {
        at += match c {
            '\\' if rest[at..].starts_with("\\u{") => 3,
            '\\' => 1 + rest[at + 1..].chars().next().map_or(0, char::len_utf8),
            '\n' => return Err(Unclosed::Quote),
            '{' if quote == '"' => value(&rest[at..], deep + 1).map_err(|what| what.inside(at))?,
            c if c == quote => return Ok(at + 1),
            c => c.len_utf8(),
        };
    }
    Err(Unclosed::Quote)
}

/// For the text at `at`, with which `rest` begins, and the `{` that is `brace` bytes into it.
pub fn brace_meant(rest: &str, at: Span, brace: usize) -> Diag {
    let mut d = Diag::new("E0002", here(at.past(&rest[..brace]), 1), "a `{` in a string starts a value, up to its `}`".into());
    d.fix(Class::Semantic, "write `\\{` for a brace", vec![Edit::before(d.at, "\\")]);
    let raw = as_raw(rest).map(|(len, raw)| Edit::Replace(here(at, len), raw));
    d.fix(Class::Semantic, RAW_HINT, raw.into_iter().collect());
    d
}

/// The length of the text that `rest` begins with, and the same as a raw text. Only where each `{` stands before a `\"`, so
/// that none can begin a value, and where nothing was written as an escape because it cannot be seen.
fn as_raw(rest: &str) -> Option<(usize, String)> {
    let mut chars = rest[1..].chars();
    let mut text = String::new();
    while !chars.as_str().starts_with('"') {
        let left = chars.as_str();
        let value = left.strip_prefix('{').is_some_and(|inside| !inside.trim_start().starts_with("\\\""));
        let c = character(&mut chars, Span::default()).ok()?;
        if value || left.starts_with("\\u") || c.is_control() {
            return None;
        }
        text.push(c);
    }
    let marks = (1..).map(|n| "#".repeat(n)).find(|marks| !text.contains(&format!("\"{marks}")))?;
    Some((rest.len() - chars.as_str().len() + 1, format!("r{marks}\"{text}\"{marks}")))
}

/// Length of a `{ }` inside a string, with `deep` of them around it. What is between may hold braces and strings of its own.
pub fn value(rest: &str, deep: usize) -> Result<usize, Unclosed> {
    if deep > DEEP {
        return Err(Unclosed::Deep(0));
    }
    let (mut at, mut open) = (0, 0);
    while let Some(c) = rest[at..].chars().next() {
        at += match c {
            c if begins_word(c) => match raw(&rest[at..]) {
                Some(raw) => raw.len.ok_or(Unclosed::Raw(at, raw))?,
                // All of it, or the `r` of `or"a"` would begin a raw text.
                None => word(&rest[at..]),
            },
            '"' | '\'' => closing(&rest[at..], c, deep).map_err(|what| what.inside(at))?,
            '\\' => 1 + rest[at + 1..].chars().next().map_or(0, char::len_utf8),
            '\n' => return Err(Unclosed::Brace(0)),
            c => c.len_utf8(),
        };
        open += i32::from(c == '{') - i32::from(c == '}');
        if open == 0 {
            return Ok(at);
        }
    }
    Err(Unclosed::Brace(0))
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
                let digits = Some(&body[1..end]).filter(|d| d.bytes().all(|b| b.is_ascii_hexdigit()));
                digits.and_then(|d| u32::from_str_radix(d, 16).ok()).and_then(char::from_u32).ok_or_else(|| bad("not a Unicode character".into()))
            }
            c => ESCAPES.iter().find(|(e, _)| Some(*e) == c).map(|(_, c)| *c).ok_or_else(|| match c {
                Some('}') => bad("`}` takes no backslash; only `{` does".into()),
                _ => bad("unknown escape; there are `\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\{` and `\\u{…}`".into()),
            }),
        },
        Some(c) => Ok(c),
    }
}

/// What is wrong with a `_` in a number.
fn parted(at: Span, text: &str, tok: &Tok, behind: &str) -> Option<Diag> {
    let digits = text.strip_prefix("0x").or(text.strip_prefix("0b")).unwrap_or(text);
    let whole = matches!(tok, Tok::Int(_));
    if !text.contains('_') || whole && digits.split('_').all(|part| !part.is_empty()) {
        return None;
    }
    let mut d = Diag::new("E0002", at, "a `_` stands only between two digits of a whole number, as in `1_000` and `0xff_ff`".into());
    // With a letter behind it, `0_x1` would become another number.
    if !behind.starts_with(begins_word) {
        d.fix(Class::Mechanical, "write the number without it", vec![Edit::Replace(at, text.replace('_', ""))]);
    }
    Some(d)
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
