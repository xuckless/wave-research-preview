//! What the tool says when a program is wrong.

use crate::ast::Span;

#[derive(Debug, Clone)]
pub struct Diag {
    /// `E` and a number, or for a remark that refuses nothing a word.
    pub code: &'static str,
    pub at: Span,
    pub message: String,
    /// The definition it is in. Empty for a syntax error.
    pub def: String,
    /// Other places that explain it.
    pub because: Vec<(Span, String)>,
    pub fixes: Vec<Fix>,
}

/// Who may apply a fix.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    /// The tool: there is one way to do it, and it was tried.
    Mechanical,
    /// The author, who has to choose.
    Semantic,
    /// Nobody but the owner of the program. The tool never writes such an edit itself.
    Authority,
}

#[derive(Debug, Clone)]
pub struct Fix {
    pub class: Class,
    /// What to do, in words.
    pub note: String,
    /// The same as changes to the source. Empty where only the author can tell.
    pub edits: Vec<Edit>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Edit {
    Replace(Span, String),
    /// In the file that the place is in.
    AddImport(Span, String),
    RemoveImport(Span, String),
}

impl Edit {
    pub fn at(&self) -> Span {
        match self {
            Edit::Replace(at, _) | Edit::AddImport(at, _) | Edit::RemoveImport(at, _) => *at,
        }
    }

    /// The same where the text starts that much later.
    pub fn back_by(&self, start: usize) -> Edit {
        let mut edit = self.clone();
        let (Edit::Replace(at, _) | Edit::AddImport(at, _) | Edit::RemoveImport(at, _)) = &mut edit;
        (at.start, at.end) = (at.start - start, at.end - start);
        edit
    }

    pub fn before(at: Span, text: &str) -> Edit {
        Edit::Replace(Span { end: at.start, ..at }, text.into())
    }

    pub fn after(at: Span, text: &str) -> Edit {
        Edit::Replace(Span { start: at.end, ..at }, text.into())
    }

    /// Everything between the start of `from` and the start of `to`.
    pub fn up_to(from: Span, to: Span, text: &str) -> Edit {
        Edit::Replace(Span { end: to.start, ..from }, text.into())
    }

    pub fn around(at: Span, open: &str, close: &str) -> Vec<Edit> {
        vec![Edit::before(at, open), Edit::after(at, close)]
    }
}

/// Words from other languages, or a name of the library with a number of arguments that another language gives it, how they are spelled here, and the word to put in their place where that is all.
const HABITS: &[(&str, &str, Option<&str>)] = &[
    ("Some", "some(x)", Some("some")), ("None", "none", Some("none")), ("Ok", "ok(x)", Some("ok")),
    ("Err", "err(e), or `fail e` to leave the function", Some("err")), ("null", "none", Some("none")), ("nil", "none", Some("none")),
    ("True", "true", Some("true")), ("False", "false", Some("false")), ("println", "term.print(s)", None), ("print", "term.print(s)", None),
    ("self", "a named parameter", None), ("String", "string", Some("string")), ("Vec", "vec", Some("vec")), ("Option", "option", Some("option")),
    ("Result", "result", Some("result")), ("Box", "box", Some("box")), ("HashMap", "map", Some("map")), ("int", "i64", Some("i64")),
    ("string.new", "\"\"", None),
    ("replace/3", "replace_all(s, old, new)", None), ("strip", "trim(s)", Some("trim")), ("splitlines", "lines(s)", Some("lines")),
    ("startswith", "starts_with(s, what)", Some("starts_with")), ("endswith", "ends_with(s, what)", Some("ends_with")),
    ("upper", "ascii_upper(s)", None), ("lower", "ascii_lower(s)", None),
    ("to_upper", "ascii_upper(s)", Some("ascii_upper")), ("to_lower", "ascii_lower(s)", Some("ascii_lower")),
    ("float", "f64", Some("f64")), ("sleep", "clock.sleep(ms(100))", None),
    ("go", "spawn(n, fn[move x] { … }) in the block of a nursery", None), ("create_task", "spawn(n, fn[move x] { … }) in the block of a nursery", None),
    ("gather", "await nursery n { … }, which waits for every task it was given", None), ("timeout", "try await nursery n within ms(100) { … }", None),
    ("is_none", "not is_some(o), or a `match` with an arm for `none`", None), ("raise", "fail e", None), ("throw", "fail e", None), ("elif", "else if", None),
];

/// The word for a test that only a compiled program can run.
pub const CALLS_C: &str = "calls_c";

/// Stands for `E0001` until all else is checked.
pub const UNBUILT: &str = "unbuilt";

impl Diag {
    pub fn new(code: &'static str, at: Span, message: String) -> Diag {
        Diag { code, at, message, def: String::new(), because: Vec::new(), fixes: Vec::new() }
    }

    /// Something that is checked here and that nothing runs yet. It refuses a program that is right in every other way.
    pub fn unbuilt(at: Span, what: &str) -> Diag {
        Diag::new(UNBUILT, at, format!("not in 0.3: {what}, and every other check passed"))
    }

    /// Whether it is a test that nothing was found out about yet.
    pub fn waits_for_c(&self) -> bool {
        self.code == CALLS_C
    }

    pub fn refuses(&self) -> bool {
        self.code.starts_with('E')
    }

    pub fn fix(&mut self, class: Class, note: impl Into<String>, edits: Vec<Edit>) -> &mut Diag {
        self.fixes.push(Fix { class, note: note.into(), edits });
        self
    }

    /// Advice that only the author can turn into a change.
    pub fn hint(&mut self, note: impl Into<String>) -> &mut Diag {
        self.fix(Class::Semantic, note, Vec::new())
    }

    /// What the owner of the program would have to do, and nobody for him.
    pub fn owner(&mut self, note: impl Into<String>) -> &mut Diag {
        self.fix(Class::Authority, note, Vec::new())
    }

    /// Something to write in front.
    pub fn put(&mut self, at: Span, word: &str, note: impl Into<String>) -> &mut Diag {
        self.fix(Class::Semantic, note, vec![Edit::before(at, word)])
    }

    /// The local spelling of a word that is not one here.
    pub fn habit(&mut self, word: &str) -> &mut Diag {
        let Some((_, here, plain)) = HABITS.iter().find(|h| h.0 == word) else { return self };
        let note = format!("here it is `{here}`");
        match plain {
            Some(plain) => self.fix(Class::Mechanical, note, vec![Edit::Replace(self.at, plain.to_string())]),
            None => self.hint(note),
        }
    }
}

/// How many letters have to be changed, put in or left out to make `b` of `a`.
pub fn distance(a: &str, b: &str) -> usize {
    let mut row: Vec<usize> = (0..=b.chars().count()).collect();
    for (i, x) in a.chars().enumerate() {
        let mut before = std::mem::replace(&mut row[0], i + 1);
        for (j, y) in b.chars().enumerate() {
            let same = before + usize::from(x != y);
            before = row[j + 1];
            row[j + 1] = same.min(before + 1).min(row[j] + 1);
        }
    }
    row[b.chars().count()]
}

/// `src`, which is one file, with the edits made. They may not overlap; those at one place are made in order.
pub fn applied(src: &str, edits: &[Edit]) -> String {
    let imports = || src.split_inclusive('\n').scan(0, |at, line| {
        *at += line.len();
        Some((*at - line.len(), *at, line.trim_start().strip_prefix("import ").map(str::trim)))
    }).filter_map(|(from, to, name)| Some((from, to, name?)));
    let mut spans: Vec<(usize, usize, String)> = edits.iter().filter_map(|e| match e {
        Edit::Replace(at, text) => Some((at.start, at.end, text.clone())),
        Edit::AddImport(_, name) => Some(imports().last().map_or((0, 0, format!("import {name}\n\n")), |(_, to, _)| (to, to, format!("import {name}\n")))),
        Edit::RemoveImport(_, name) => imports().find(|i| i.2 == name).map(|(from, to, _)| (from, to, String::new())),
    }).collect();
    spans.sort_by_key(|s| s.0);
    let (mut out, mut done) = (String::new(), 0);
    for (from, to, text) in spans {
        out += &src[done..from];
        out += &text;
        done = to;
    }
    out + &src[done..]
}
