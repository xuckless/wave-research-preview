//! Puts the C together: all of it in one file, or in pieces that Clang compiles at the same time and `wave` keeps.
//!
//! A piece holds some of the functions, the declarations that they use, and a copy of every short function that they call,
//! so that Clang can build it in. Names and places say nothing about the rest of the program, so a piece stays as it is
//! until something in it changes. Where one ends is told by the names of the functions, and a new one moves no other end.

use super::*;
use crate::table::Table;
use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hasher};

/// The declarations, in the order in which C has to see them. The heads of functions come after `Names`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Part {
    Types,
    Definitions,
    Entries,
    Frames,
    Names,
    /// Tables of places and files that are held, which are elsewhere.
    Places,
    Methods,
    Data,
}

pub(super) struct Item {
    pub part: Part,
    pub name: String,
    pub text: String,
    /// The names of those of its part that have to come before it, or nothing where these are all that it names.
    pub after: Option<Vec<String>>,
}

/// A function, which begins with `static`.
pub(super) struct Made {
    pub name: String,
    pub head: String,
    pub body: String,
    /// Where it is written, if somebody wrote it.
    pub at: Option<Span>,
}

/// Between a function's own tag and the number of what belongs to it.
pub(super) const PART: char = 'x';
/// How long the tag of a name is that is the same in every program.
const TAG: usize = 12;

/// How many bytes of functions a piece has at least, about, and how many pieces there are at most. Each has the runtime, so
/// smaller ones cost more altogether, and larger ones take longer after a change.
const PIECE: usize = 40_000;
const MOST: usize = 64;
/// Functions of at most so many bytes are also copied to where they are called. With 500 a program is 7% slower, and with
/// 1,000 or 3,000 as fast as in one file.
const SHORT: usize = 1_000;

/// What stays the same for `key`, as part of a name.
pub(super) fn short(key: &str) -> String {
    let mut h = DefaultHasher::new();
    h.write(key.as_bytes());
    let mut n = h.finish();
    let mut out = String::with_capacity(TAG);
    for _ in 0..TAG {
        out.push(char::from_digit((n % 36) as u32, 36).unwrap());
        n /= 36;
    }
    out
}

/// By which a name is known, whatever stands around it: `struct block$abcx3_env` belongs to `abcx3`.
pub(super) fn tag(name: &str) -> &str {
    tags(name).last().unwrap_or(name)
}

fn tags(text: &str) -> impl Iterator<Item = &str> {
    text.split('$').skip(1).map(|t| &t[..t.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(t.len())]).filter(|t| !t.is_empty())
}

/// How a piece has a function.
#[derive(Clone, Copy, PartialEq)]
enum Kept {
    /// It belongs to one that the piece has.
    Part,
    /// Here it is, for all pieces.
    Own,
    /// Here it is, and no other piece names it. Clang builds it in where it is called once, however long it is.
    Alone,
    /// Here is a copy, to be built in.
    Copy,
    /// It is elsewhere.
    Named,
}

/// Seen by every piece and by nobody else.
const SHARED: &str = "__attribute__((visibility(\"hidden\"))) ";

pub(super) struct Parts<'e> {
    items: Vec<&'e Item>,
    made: &'e [Made],
    places: &'e [(String, Vec<Span>)],
    files: &'e [(String, Embedded)],
    /// The items, and behind them the functions, that each tag names.
    known: Table<&'e str, Vec<usize>>,
}

impl<'e> Parts<'e> {
    pub fn new(items: &'e [Item], made: &'e [Made], places: &'e [(String, Vec<Span>)], files: &'e [(String, Embedded)]) -> Parts<'e> {
        let mut all = Parts { items: sorted(items), made, places, files, known: Table::default() };
        let names = all.items.iter().map(|i| i.name.as_str()).chain(made.iter().map(|m| m.name.as_str()));
        for (i, name) in names.enumerate() {
            all.known.entry(tag(name)).or_default().push(i);
        }
        all
    }

    /// The tables of places, as `Emit::at` counts them, and the files.
    fn tables(&self, w: &World, shown: &str) -> String {
        let row = |s: &Span| format!("{:#x}", (s.line as u64) << 40 | (w.source.number(*s) as u64) << 20 | u64::from(s.col.min(0xF_FFFF)));
        let places = self.places.iter().map(|(name, all)| format!("{shown}const uint64_t {name}[] = {{{}}};\n", all.iter().map(row).collect::<Vec<_>>().join(", ")));
        places.chain(self.files.iter().map(|(name, file)| format!("{shown}const uint8_t {name}[] =\n{};\n", in_lines(file.bytes())))).collect()
    }

    pub fn whole(&self, w: &World, runtime: &str, main: &str) -> String {
        let all: Vec<_> = (0..self.made.len()).map(|i| (i, Kept::Part)).collect();
        let items: Vec<usize> = (0..self.items.len()).filter(|i| self.items[*i].part != Part::Places).collect();
        self.written(&format!("{runtime}\n{}", self.tables(w, "static ")), &items, &all) + "\n" + main
    }

    fn written(&self, runtime: &str, items: &[usize], made: &[(usize, Kept)]) -> String {
        let of = |from: Part, to: Part| items.iter().map(|i| self.items[*i]).filter(move |i| from <= i.part && i.part <= to).map(|i| i.text.as_str());
        let heads: String = made.iter().map(|(i, kept)| format!("{};\n", kept.head(&self.made[*i]))).collect();
        let mut out: String = [runtime, "\n"].into_iter().chain(of(Part::Types, Part::Places)).chain([heads.as_str()]).chain(of(Part::Methods, Part::Data)).collect();
        for (i, kept) in made.iter().filter(|m| m.1 != Kept::Named) {
            out.extend([&kept.head(&self.made[*i]), " {\n", &self.made[*i].body, "}\n"]);
        }
        out
    }

    /// What `text` names.
    fn named(&self, text: &str) -> impl Iterator<Item = usize> {
        tags(text).filter_map(|t| self.known.get(t)).flatten().copied()
    }

    /// The tags of all that the C in `works` can reach. Whatever knows the type of a pointer to a function may have any of
    /// that type, which `pointed` lists. All else that can be called is named where it is made, and an isolate takes none
    /// of it in.
    pub fn reached(&self, works: &[String], pointed: &[(String, String)]) -> HashSet<String> {
        let mut seen: HashSet<usize> = HashSet::new();
        // A place belongs to whoever is around the work as well.
        let named = |text: &str| self.named(&text.replace("at$$", "")).collect::<Vec<_>>();
        let mut todo: Vec<usize> = works.iter().flat_map(|w| named(w)).collect();
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            match self.items.get(n) {
                Some(item) => {
                    todo.extend(named(&item.text));
                    todo.extend(pointed.iter().filter(|p| p.0 == item.name).flat_map(|p| named(&p.1)));
                }
                None => {
                    let made = &self.made[n - self.items.len()];
                    todo.extend([&made.head, &made.body].into_iter().flat_map(|t| named(t)));
                }
            }
        }
        seen.into_iter().filter_map(|n| self.made.get(n.wrapping_sub(self.items.len()))).map(|m| tag(&m.name).to_string()).collect()
    }

    /// How long a function is with all that belongs to it.
    fn size(&self, i: usize) -> usize {
        let (mut all, mut size, mut next) = (vec![i], 0, 0);
        while let Some(i) = all.get(next) {
            let body = &self.made[*i].body;
            size += body.len();
            for n in self.named(body).filter_map(|n| n.checked_sub(self.items.len())).filter(|n| self.is_part(*n)) {
                if !all.contains(&n) {
                    all.push(n);
                }
            }
            next += 1;
        }
        size
    }

    /// Whether a piece that uses it has one of its own. So is what Clang builds in wherever it is called.
    fn is_part(&self, i: usize) -> bool {
        tag(&self.made[i].name).len() > TAG || self.made[i].head.starts_with("INLINE ")
    }

    /// The program in pieces, of which the first has what they share and `main`. None if it is too short for more than one.
    pub fn pieces(&self, w: &World, cut: Cut, runtime: &str, start: &str, main: &str) -> Vec<String> {
        let sizes: Vec<usize> = (0..self.made.len()).map(|i| self.size(i)).collect();
        let mut own: Vec<usize> = (0..self.made.len()).filter(|i| !self.is_part(*i)).collect();
        let all: usize = own.iter().map(|i| sizes[*i]).sum();
        if cut == Cut::Usual && all < 2 * PIECE {
            return vec![];
        }
        // Rounded, or every change would move all ends.
        let piece = PIECE.max(all.next_power_of_two() / MOST);
        // As they stand in the source, and then what nobody wrote.
        own.sort_by_cached_key(|i| {
            let made = &self.made[*i];
            (made.at.is_none(), made.at.map(|at| (w.source.path(at), at.start)), made.name.as_str())
        });
        let (mut pieces, mut size) = (vec![vec![]], 0);
        for i in own {
            pieces.last_mut().unwrap().push(i);
            size += sizes[i];
            // A long one is more likely to be the last. Its length is rounded, so that a small change of it changes nothing.
            let last = usize::from_str_radix(&short(&self.made[i].name)[..4], 36).unwrap() % piece < sizes[i].next_power_of_two();
            if cut == Cut::Each || last && size > piece / 2 || size > 2 * piece {
                pieces.push(vec![]);
                size = 0;
            }
        }
        let short = |i: usize| if sizes[i] <= SHORT { Kept::Copy } else { Kept::Named };
        let mut all = vec![self.piece(&[], start, &|_| Kept::Named)];
        all.extend(pieces.iter().filter(|c| !c.is_empty()).map(|c| self.piece(c, "", &short)));
        let foreign: HashSet<usize> = all.iter().flat_map(|p| &p.1).filter(|m| matches!(m.1, Kept::Copy | Kept::Named)).map(|m| m.0).collect();
        for m in all.iter_mut().flat_map(|p| &mut p.1).filter(|m| m.1 == Kept::Own && !foreign.contains(&m.0)) {
            m.1 = Kept::Alone;
        }
        let (first, others) = shared(runtime);
        let mut texts: Vec<String> = all.iter().enumerate().map(|(i, (items, made))| self.written(if i == 0 { &first } else { &others }, items, made)).collect();
        texts[0] += &format!("\n{}{main}", self.tables(w, SHARED));
        texts
    }

    /// The functions `own`, with all that they and `text` need. `other` says how to have a function of another piece.
    fn piece(&self, own: &[usize], text: &str, other: &dyn Fn(usize) -> Kept) -> (Vec<usize>, Vec<(usize, Kept)>) {
        let mut items = vec![false; self.items.len()];
        let mut made: BTreeMap<usize, Kept> = own.iter().map(|i| (*i, Kept::Own)).collect();
        let mut todo: Vec<usize> = self.named(text).chain(own.iter().flat_map(|i| self.of(*i, Kept::Own))).collect();
        while let Some(n) = todo.pop() {
            if let Some(item) = self.items.get(n) {
                if !std::mem::replace(&mut items[n], true) {
                    todo.extend(self.named(&item.text));
                }
            } else {
                let i = n - self.items.len();
                made.entry(i).or_insert_with(|| {
                    let kept = if self.is_part(i) { Kept::Part } else { other(i) };
                    todo.extend(self.of(i, kept));
                    kept
                });
            }
        }
        let items: Vec<usize> = (0..items.len()).filter(|i| items[*i]).collect();
        let mut made: Vec<(usize, Kept)> = made.into_iter().collect();
        made.sort_by_key(|m| &self.made[m.0].name);
        (items, made)
    }

    fn of(&self, i: usize, kept: Kept) -> Vec<usize> {
        let made = &self.made[i];
        self.named(&made.head).chain(self.named(if kept == Kept::Named { "" } else { &made.body })).collect()
    }
}

impl Kept {
    fn head(self, made: &Made) -> String {
        let bare = made.head.strip_prefix("static ").unwrap_or(&made.head);
        match self {
            Kept::Part | Kept::Alone => made.head.clone(),
            Kept::Own => format!("{SHARED}{bare}"),
            Kept::Copy => format!("extern inline __attribute__((gnu_inline)) {SHARED}{bare}"),
            Kept::Named => format!("extern {SHARED}{bare}"),
        }
    }
}

/// A file as texts of C, a line for every 64 bytes. Clang reads this faster than a list of numbers, by far, and the C stays
/// whole without a file beside it. A `.` is written as a number too, so that no file looks like assembly that reads another.
fn in_lines(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for line in bytes.chunks(64) {
        out.push('"');
        for &b in line {
            match b {
                b'"' | b'\\' | b'?' => out.extend(['\\', b as char]),
                b' '..=b'~' if b != b'.' => out.push(b as char),
                _ => out.extend(['\\', char::from(b'0' + (b >> 6)), char::from(b'0' + (b >> 3 & 7)), char::from(b'0' + (b & 7))]),
            }
        }
        out.push_str("\"\n");
    }
    if bytes.is_empty() {
        out.push_str("\"\"");
    }
    out
}

/// The items in an order that C takes. Two of them stand in the same order in every program that has both.
fn sorted(items: &[Item]) -> Vec<&Item> {
    let mut known: Table<(Part, &str), Vec<usize>> = Table::default();
    for (i, item) in items.iter().enumerate() {
        known.entry((item.part, &item.name)).or_default().push(i);
        if item.after.is_none() {
            known.entry((item.part, tag(&item.name))).or_default().push(i);
        }
    }
    /// The length of the longest chain of items that come before this one.
    fn deep(items: &[Item], known: &Table<(Part, &str), Vec<usize>>, i: usize, depths: &mut [Option<usize>]) -> usize {
        if let Some(depth) = depths[i] {
            return depth;
        }
        let item = &items[i];
        depths[i] = Some(0);
        let before: Vec<&str> = item.after.as_ref().map_or_else(|| tags(&item.text).collect(), |a| a.iter().map(String::as_str).collect());
        let before = before.iter().filter_map(|n| known.get(&(item.part, *n))).flatten().filter(|b| **b != i);
        let depth = before.map(|b| deep(items, known, *b, depths) + 1).max().unwrap_or(0);
        depths[i] = Some(depth);
        depth
    }
    let mut depths = vec![None; items.len()];
    let mut order: Vec<usize> = (0..items.len()).collect();
    order.sort_by_cached_key(|i| (items[*i].part, deep(items, &known, *i, &mut depths), &items[*i].name));
    order.into_iter().map(|i| &items[i]).collect()
}

/// The runtime for the first piece and for all others: its variables are in the first one alone.
fn shared(runtime: &str) -> (String, String) {
    let (mut first, mut others) = (String::with_capacity(runtime.len()), String::with_capacity(runtime.len()));
    let mut lines = runtime.lines();
    while let Some(line) = lines.next() {
        let mut all = bare(line).to_string();
        // One whose type is written right there.
        if all.starts_with("static struct") && all.ends_with('{') {
            for more in lines.by_ref() {
                all.extend(["\n", bare(more)]);
                if more.starts_with('}') {
                    break;
                }
            }
        }
        match variable(&all) {
            Some(v) => {
                first.extend([SHARED, all.strip_prefix("static ").unwrap(), "\n"]);
                others.extend(["extern ", SHARED, v, ";\n"]);
            }
            None => [&mut first, &mut others].into_iter().for_each(|out| out.extend([line, "\n"])),
        }
    }
    (first, others)
}

/// A line of the runtime without what it says to people.
fn bare(line: &str) -> &str {
    line.split("//").next().unwrap().trim_end()
}

/// The declaration in the definition of a variable that can change, without its value.
fn variable(definition: &str) -> Option<&str> {
    let definition = definition.strip_prefix("static ")?.strip_suffix(';')?;
    let mut deep = 0;
    let value = definition.char_indices().find(|(_, c)| {
        deep += match c { '{' => 1, '}' => -1, _ => 0 };
        *c == '=' && deep == 0
    });
    let declared = definition[..value.map_or(definition.len(), |v| v.0)].trim_end();
    let own = declared.rsplit(['*', '}']).next().unwrap();
    (!declared.ends_with(')') && !own.contains("const ")).then_some(declared)
}
