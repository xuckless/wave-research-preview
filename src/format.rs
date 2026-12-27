//! One layout. Where a statement or a list breaks its line stays the author's choice; everything else is decided here.
//!
//! It works on tokens, and takes from the tree only what they cannot tell: which brackets hold a list, and which brace
//! opens a function's body.

use crate::ast::{File, ItemKind};
use crate::diag::Diag;
use crate::lex::{Tok, Token};
use crate::parse::parse;

const INDENT: usize = 4;
const OPEN: &[&str] = &["(", "[", "{"];
const CLOSE: &[&str] = &[")", "]", "}"];
/// Each stands on a line of its own.
const CLAUSES: &[&str] = &["audit", "requires", "ensures", "example", "traps", "changes", "invariant"];
/// No space goes in front of these, or behind those.
const TIGHT_BEFORE: &[&str] = &[")", "]", ",", ":", ".", ".."];
const TIGHT_AFTER: &[&str] = &["(", "[", ".", ".."];
/// Keywords that a bracket belongs to, as it does to a name.
const OPENED: &[(&str, &[&str])] = &[("(", &["fn", "fnptr"]), ("[", &["fn", "impl", "box", "nursery"])];
/// Symbols that end a value: a `-` behind one subtracts.
const ENDS_VALUE: &[&str] = &[")", "]", "}", "true", "false", "?"];

struct Comment<'a> {
    text: &'a str,
    /// Newlines between it and what comes before.
    newlines: usize,
}

struct Piece<'a> {
    tok: &'a Tok,
    start: usize,
    text: &'a str,
    /// The parser sees a new statement, item or member here.
    starts: bool,
    comments: Vec<Comment<'a>>,
    newlines: usize,
}

impl Piece<'_> {
    fn is(&self, set: &[&str]) -> bool {
        matches!(self.tok, Tok::Sym(s) if set.contains(s))
    }

    fn ends_value(&self) -> bool {
        match self.tok {
            Tok::Name(_) | Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::Raw(_) | Tok::Char(_) => true,
            Tok::Sym(_) => self.is(ENDS_VALUE),
            Tok::Newline | Tok::End => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Shape {
    /// Everything on the line of the bracket.
    Flat,
    /// The contents on lines of their own.
    Broken,
    /// An expression in brackets, which goes on as it would without them.
    Group,
}

/// What the current line belongs to.
#[derive(Clone, Copy, PartialEq)]
enum Line {
    Fresh,
    Continued,
    Clause,
}

struct Open {
    list: bool,
    shape: Shape,
    /// How far the line of its bracket is indented, and how far its contents.
    outer: usize,
    inner: usize,
    line: Line,
}

pub fn format(src: &str) -> Result<String, Diag> {
    let (file, toks) = parse(src)?;
    let lists: Vec<usize> = file.lists.iter().map(|l| l.start).collect();
    let is_list = |close: &Piece| lists.binary_search(&close.start).is_ok();
    let bodies = bodies(&file);
    let pieces = unsaid(pieces(src, &toks, &lists), &limits(&file));
    let shapes = shapes(&pieces, is_list);

    let mut out = String::new();
    let mut open = vec![Open { list: false, shape: Shape::Broken, outer: 0, inner: 0, line: Line::Fresh }];
    // How far the current line is indented, and whether a sign was just written.
    let (mut margin, mut sign) = (0, false);
    for (i, p) in pieces.iter().enumerate() {
        let before = i.checked_sub(1).map(|i| &pieces[i]);
        let after = |set: &[&str]| before.is_some_and(|b| b.is(set));
        let (closes, opened) = (p.is(CLOSE), after(OPEN));
        let frame = open.last_mut().unwrap();
        let body = bodies.contains(&p.start);
        let clause = p.is(CLAUSES) && !after(&["audit"]);
        let separate = !body && (p.starts || opened || frame.list && after(&[","]));

        let newline = !p.comments.is_empty() || match () {
            () if closes && opened || p.is(&[","]) => false,
            () if closes || opened => frame.shape == Shape::Broken,
            () if body => frame.line != Line::Fresh,
            () if p.is(&["else"]) && after(&["}"]) => false,
            () => p.starts || clause || p.newlines > 0,
        };
        if clause {
            frame.line = Line::Clause;
        } else if separate && frame.shape != Shape::Group {
            frame.line = Line::Fresh;
        } else if newline && !body && !closes && frame.line == Line::Fresh {
            frame.line = Line::Continued;
        }
        if closes && !opened && frame.list && frame.shape == Shape::Broken {
            out.push(',');
        }
        let content = frame.inner + match frame.line {
            Line::Clause if !clause && !body => 2 * INDENT,
            Line::Clause | Line::Continued if !body => INDENT,
            Line::Fresh | Line::Continued | Line::Clause => 0,
        };
        for (n, c) in p.comments.iter().enumerate() {
            if c.newlines == 0 && i > 0 {
                out.push(' ');
            } else {
                next_line(&mut out, c.newlines > 1 && (n > 0 || !opened), if closes { frame.inner } else { content });
            }
            out += c.text;
        }
        if *p.tok == Tok::End {
            break;
        }
        if newline {
            margin = if closes { frame.outer } else { content };
            let blank = p.newlines > 1 && !closes && (!p.comments.is_empty() || separate && !opened);
            next_line(&mut out, blank, margin);
        } else if !sign && before.is_some_and(|b| spaced(b, p, frame.list)) {
            out.push(' ');
        }
        out += p.text;
        sign = p.is(&["~"]) || p.is(&["-"]) && (p.starts || !before.is_some_and(Piece::ends_value));
        if closes {
            open.pop();
        } else if p.is(OPEN) {
            let (list, shape) = shapes[i];
            let (inner, line) = if shape == Shape::Group { (margin, Line::Continued) } else { (margin + INDENT, Line::Fresh) };
            open.push(Open { list, shape, outer: margin, inner, line });
        }
    }
    if !out.is_empty() {
        out.push('\n');
    }
    Ok(out)
}

fn next_line(out: &mut String, blank: bool, indent: usize) {
    if !out.is_empty() {
        *out += if blank { "\n\n" } else { "\n" };
    }
    *out += &" ".repeat(indent);
}

/// Where the body of each function opens.
fn bodies(file: &File) -> Vec<usize> {
    file.items.iter().flat_map(|i| match &i.kind {
        ItemKind::Fn(f) => vec![f.body.at.start],
        ItemKind::Impl { fns, .. } => fns.iter().map(|f| f.body.at.start).collect(),
        ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Interface(..) | ItemKind::ExternC(..) | ItemKind::Test(..) => Vec::new(),
    }).collect()
}

/// The tokens with what stands between them. A comma behind the last thing in a list is left out: its layout says whether it has one.
fn pieces<'a>(src: &'a str, toks: &'a [Token], lists: &[usize]) -> Vec<Piece<'a>> {
    let mut out = Vec::new();
    let (mut done, mut starts) = (0, true);
    let mut rest = toks.iter().filter(|t| t.tok != Tok::Newline).skip(1);
    for t in toks {
        if t.tok == Tok::Newline {
            starts = true;
            continue;
        }
        let next = rest.next();
        if t.tok == Tok::Sym(",") && next.is_some_and(|n| lists.binary_search(&n.at.start).is_ok()) {
            continue;
        }
        let mut comments = Vec::new();
        let mut newlines = 0;
        for line in src[done..t.at.start].split_inclusive('\n') {
            if let Some(at) = line.find("//") {
                comments.push(Comment { text: line[at..].trim_end(), newlines: std::mem::take(&mut newlines) });
            }
            newlines += usize::from(line.ends_with('\n'));
        }
        out.push(Piece { tok: &t.tok, start: t.at.start, text: &src[t.at.start..t.at.end], starts: std::mem::take(&mut starts), comments, newlines });
        done = t.at.end;
    }
    out
}

/// Where the type ends of each function that is passed in and limited to nothing, though the clause names it. Without its
/// `needs {}` it might need what it likes, so there the words stay.
fn limits(file: &File) -> Vec<usize> {
    let heads = file.items.iter().flat_map(|i| match &i.kind {
        ItemKind::Fn(f) | ItemKind::ExternC(_, f) => vec![&f.head],
        ItemKind::Impl { fns, .. } => fns.iter().map(|f| &f.head).collect(),
        ItemKind::Interface(_, heads) => heads.iter().collect(),
        ItemKind::Type(_) | ItemKind::Const(..) | ItemKind::Test(..) => Vec::new(),
    });
    heads.flat_map(|h| h.params.iter().filter(|p| h.needs.iter().any(|e| e.path.text() == p.name.text)).map(|p| p.ty.at.end)).collect()
}

/// Leaves out each `needs {}`, which says what saying nothing says. It stays where another `needs` or a `fails` follows,
/// which would else be read as that of the function type in front of it. So the last one is looked at first.
fn unsaid<'a>(mut pieces: Vec<Piece<'a>>, limits: &[usize]) -> Vec<Piece<'a>> {
    for i in (0..pieces.len()).rev() {
        let word = |k: usize, s: &str| pieces.get(i + k).is_some_and(|p| p.is(&[s]));
        if word(0, "needs") && word(1, "{") && word(2, "}") && !word(3, "needs") && !word(3, "fails") && !limits.contains(&(pieces[i + 2].start + 1)) {
            // What stood around the words stays in front of what follows. The last piece is the end of the file.
            let mut comments: Vec<Comment> = pieces.drain(i..i + 3).flat_map(|p| p.comments).collect();
            comments.append(&mut pieces[i].comments);
            pieces[i].comments = comments;
        }
    }
    pieces
}

/// For each opening bracket, whether it holds a list, and its shape.
fn shapes(pieces: &[Piece], is_list: impl Fn(&Piece) -> bool) -> Vec<(bool, Shape)> {
    let mut out = vec![(false, Shape::Flat); pieces.len()];
    // Where each open bracket is, whether a line ends directly in it, and whether one ends anywhere in it.
    let mut open = vec![(0, false, false)];
    for (i, p) in pieces.iter().enumerate() {
        let top = open.last_mut().unwrap();
        let ends = p.newlines > 0 || !p.comments.is_empty() || p.is(CLAUSES);
        top.1 |= ends;
        top.2 |= ends;
        if p.is(CLOSE) {
            let (at, direct, any) = open.pop().unwrap();
            open.last_mut().unwrap().2 |= any;
            let (list, brace) = (is_list(p), pieces[at].is(&["{"]));
            out[at] = (list, match () {
                () if !list && !brace => Shape::Group,
                () if if brace { any } else { direct } => Shape::Broken,
                () => Shape::Flat,
            });
        } else if p.is(OPEN) {
            open.push((i, false, false));
        }
    }
    out
}

fn spaced(b: &Piece, p: &Piece, list: bool) -> bool {
    let opens = OPENED.iter().any(|(bracket, words)| p.is(&[bracket]) && (b.is(words) || b.ends_value()));
    // `t?`, but `a + ?`
    let optional = p.is(&["?"]) && b.ends_value();
    let empty = list && b.is(OPEN) && p.is(CLOSE);
    !(opens || optional || empty || p.is(TIGHT_BEFORE) || b.is(TIGHT_AFTER))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every program of the repository that parses, and every block of code in the spec.
    fn sources() -> Vec<(String, String)> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let read = |p: &std::path::Path| std::fs::read_to_string(p).unwrap();
        let mut out = vec![("std".to_string(), read(&root.join("src/std.wave")))];
        for dir in ["src/std", "examples", "examples/sqlite", "tests/headers", "tests/run", "tests/tasks", "tests/reject", "tests/remark", "tests/options", "tests/explain", "tests/unbuilt", "tests/format"] {
            let files = std::fs::read_dir(root.join(dir)).unwrap().map(|f| f.unwrap().path());
            out.extend(files.filter(|p| p.extension().is_some_and(|e| e == "wave")).map(|p| (p.display().to_string(), read(&p))));
        }
        out.retain(|(_, src)| parse(src).is_ok());
        let spec = read(&root.join("SPEC.md"));
        out.extend(spec.split("```lang\n").skip(1).enumerate().map(|(n, b)| (format!("SPEC.md block {}", n + 1), b.split("```").next().unwrap().to_string())));
        out
    }

    /// The tree, which prints without positions, and the comments in order.
    fn meaning(src: &str) -> (String, Vec<String>) {
        let (mut file, toks) = parse(src).unwrap_or_else(|d| panic!("{}: {src}", d.message));
        // Where lists close, which counts the braces of each `needs {}`.
        file.lists.clear();
        let comments = pieces(src, &toks, &[]).iter().flat_map(|p| p.comments.iter().map(|c| c.text.to_string())).collect();
        // A function type says the same with `needs {}` and without, but for one that a clause names, see `limits`.
        (format!("{file:?}").replace("needs: Some([])", "needs: None"), comments)
    }

    #[test]
    fn formatting_changes_the_layout_only_and_only_once() {
        // Some of them nest as deep as they may.
        std::thread::Builder::new().stack_size(crate::STACK).spawn(each_keeps_its_meaning).unwrap().join().unwrap();
    }

    fn each_keeps_its_meaning() {
        let all = sources();
        assert!(all.len() > 300, "only {} sources", all.len());
        let mut loosened = 0;
        for (name, src) in all {
            let once = format(&src).unwrap();
            assert_eq!(meaning(&src), meaning(&once), "{name}");
            assert_eq!(format(&once).unwrap(), once, "{name}: a second time");
            // However the author spaced it, and with a comment on every line.
            let loose: String = src.lines().map(|l| format!("\n\n   {l}   // c\n")).collect();
            if parse(&loose).is_ok() {
                loosened += 1;
                let done = format(&loose).unwrap();
                assert_eq!(meaning(&loose), meaning(&done), "{name}, loosely");
                assert_eq!(format(&done).unwrap(), done, "{name}: loosely, a second time");
            }
        }
        assert!(loosened > 300, "only {loosened} sources loosely");
    }

    /// `tests/format/NAME.wave` becomes `NAME.txt`.
    #[test]
    fn the_layout_is_the_one_written_down() {
        let messy = include_str!("../tests/format/messy.wave");
        assert_eq!(format(messy).unwrap(), include_str!("../tests/format/messy.txt"));
    }
}
