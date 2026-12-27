//! What a package promises to those who use it: what stands in front of the body of each public definition, and the code that
//! this in turn relies on. `spec.lock` holds it for the package itself, and `wave update` and `wave publish` compare two
//! versions by it.

use crate::ast::{self, ClauseKind, FnDef, FnKind, Generic, Item, ItemKind, Mode, Span};
use crate::check::peel;
use crate::context::{self, Node};
use crate::defs::{self, Def};
use crate::hir::{Ex, ExKind, Program};
use crate::lex::Tok;
use crate::project::Project;
use crate::sha256::sha256;
use crate::source::Source;
use crate::types::{CROSSES, ShapeTy, Sig, THREADS, Ty, World, vouched};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// What a line of a promise says.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Is,
    Needs,
    Fails,
    Requires,
    Ensures,
    Example,
    Derives,
    Stays,
    Value,
}

/// How far a change goes, as SPEC.md has it under "The spec lock".
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    Strengthened,
    Unknown,
    Weakened,
}

impl Class {
    pub fn word(self) -> &'static str {
        match self {
            Class::Strengthened => "strengthened",
            Class::Unknown => "unknown",
            Class::Weakened => "weakened",
        }
    }
}

/// How each kind is written, and what one more, one less, and one in the place of another is.
const KINDS: &[Row] = &[
    (Kind::Is, "is", Class::Weakened, Class::Weakened, Class::Weakened),
    (Kind::Needs, "needs", Class::Weakened, Class::Strengthened, Class::Weakened),
    (Kind::Fails, "fails", Class::Weakened, Class::Weakened, Class::Weakened),
    (Kind::Requires, "requires", Class::Weakened, Class::Weakened, Class::Unknown),
    (Kind::Ensures, "ensures", Class::Strengthened, Class::Weakened, Class::Unknown),
    (Kind::Example, "example", Class::Strengthened, Class::Weakened, Class::Unknown),
    (Kind::Derives, "derives", Class::Strengthened, Class::Weakened, Class::Weakened),
    (Kind::Stays, "stays", Class::Weakened, Class::Strengthened, Class::Weakened),
    (Kind::Value, "value", Class::Unknown, Class::Unknown, Class::Unknown),
];
type Row = (Kind, &'static str, Class, Class, Class);

fn row(kind: Kind) -> &'static Row {
    KINDS.iter().find(|k| k.0 == kind).expect("each kind has a row")
}

/// The promise of one definition.
#[derive(Clone, Default, PartialEq)]
pub struct Promise {
    /// In the order of the source, which is that of the layout for a type that C knows.
    pub lines: Vec<(Kind, String)>,
    /// The hash of its body with all that it calls. It is no promise, and `spec.lock` has none.
    pub code: String,
    /// The types it speaks of, by their names here.
    pub types: Vec<String>,
}

/// By the name that others write: `png.chunk.length`.
pub type Promises = BTreeMap<String, Promise>;

pub struct Change {
    pub def: String,
    pub class: Class,
    pub what: String,
}

/// What is different, by definition.
pub fn compare(old: &Promises, new: &Promises) -> Vec<Change> {
    let names: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
    names.into_iter().flat_map(|def| {
        let one = |class, what: String| vec![Change { def: def.clone(), class, what }];
        match (old.get(def), new.get(def)) {
            (Some(old), Some(new)) => lines(old, new).into_iter().flat_map(|(class, what)| one(class, what)).collect(),
            (Some(_), None) => one(Class::Weakened, "is gone, or no longer public".into()),
            (None, Some(_)) => one(Class::Strengthened, "is new".into()),
            (None, None) => unreachable!("it is one of theirs"),
        }
    }).collect()
}

fn lines(old: &Promise, new: &Promise) -> Vec<(Class, String)> {
    let mut out = Vec::new();
    for (kind, word, more, less, other) in KINDS {
        // What it is needs no word in front.
        let word = if *kind == Kind::Is { String::new() } else { format!("{word} ") };
        let of = |p: &Promise, other: &Promise| p.lines.iter().filter(|l| l.0 == *kind && !other.lines.contains(l)).map(|l| told(&l.1).to_string()).collect::<Vec<_>>();
        let (gone, come) = (of(old, new), of(new, old));
        let both = gone.len().min(come.len());
        for (was, is) in gone.iter().zip(&come) {
            out.push((*other, if was == is { format!("{word}`{is}` calls something that was changed") } else { format!("{word}`{is}`, and before `{was}`") }));
        }
        out.extend(gone[both..].iter().map(|was| (*less, format!("{word}`{was}` no longer"))));
        out.extend(come[both..].iter().map(|is| (*more, format!("{word}`{is}` is new"))));
    }
    if out.is_empty() && old.lines != new.lines {
        out.push((Class::Weakened, "has the same parts in another order".into()));
    }
    out
}

/// A line without the hash behind it.
fn told(line: &str) -> &str {
    line.rsplit_once(HASH).map_or(line, |l| l.0)
}

/// Stands before the hash of what a clause calls.
const HASH: &str = "  # ";

const HEAD: &str = "What this package promises to others. `wave accept` writes it, and `wave check` compares.\n";

/// The text of `spec.lock`.
pub fn text(all: &Promises) -> String {
    let one = |(def, promise): (&String, &Promise)| {
        let lines: String = promise.lines.iter().map(|(kind, text)| format!("    {} {text}\n", row(*kind).1)).collect();
        format!("\n{def}\n{lines}")
    };
    HEAD.to_string() + &all.iter().map(one).collect::<String>()
}

/// The other way round.
pub fn read(text: &str) -> Option<Promises> {
    let mut all = Promises::new();
    let mut last = None;
    for line in text.strip_prefix(HEAD)?.lines().filter(|l| !l.is_empty()) {
        match line.strip_prefix("    ") {
            None => last = Some(all.entry(line.to_string()).or_default()),
            Some(line) => {
                let (word, text) = line.split_once(' ')?;
                last.as_mut()?.lines.push((KINDS.iter().find(|k| k.1 == word)?.0, text.into()));
            }
        }
    }
    Some(all)
}

/// What the package with that number promises, or the first thing that is wrong with it.
pub fn of(project: &Project, package: usize) -> Result<Promises, String> {
    let (outside, name) = (project.seen(package), project.packages[package].name.clone());
    let project = Arc::new(outside);
    let mut all = Promises::new();
    for module in project.packages[1 + package].modules() {
        // A program that only imports it, since what nobody calls counts as well.
        let known = HashMap::from([(String::new(), format!("import {module}\n"))]);
        let source = Arc::new(Source::load(&name, &known, project.clone()));
        let (w, p, _) = crate::check(source.clone()).map_err(|r| crate::first_error(&source, &r.diags))?;
        let part = source.parts.iter().find(|p| p.package == 1 + package && source.import_of(p, Span::default()).as_deref() == Some(module.as_str())).expect("it was imported");
        let defs = source.defs();
        let cx = Reader { w: &w, p: &p, defs: &defs, nodes: context::nodes(&w, &p, &defs), names: Names::new(&project, 1 + package) };
        for item in part.file.items.iter() {
            if let Some((own, promise)) = cx.promise(&part.module, item) {
                all.insert(format!("{module}.{own}"), promise);
            }
        }
    }
    Ok(all)
}

/// Names of a package as others write them, without its version.
pub struct Names {
    label: String,
    name: String,
}

impl Names {
    pub fn new(project: &Project, package: usize) -> Names {
        let p = &project.packages[package];
        Names { label: format!("{}.", p.label), name: format!("{}.", p.name) }
    }

    /// The plain name, if it is one of this package.
    pub fn own(&self, name: &str) -> Option<String> {
        name.starts_with(&self.label).then(|| self.plain(name))
    }

    pub fn plain(&self, text: &str) -> String {
        let (mut out, mut rest) = (String::new(), text);
        while let Some(i) = rest.find(&self.label) {
            // `png@1.` also ends `apng@1.`.
            let inside = rest[..i].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
            out += &rest[..i];
            out += if inside { &self.label } else { &self.name };
            rest = &rest[i + self.label.len()..];
        }
        out + rest
    }
}

struct Reader<'a> {
    w: &'a World,
    p: &'a Program,
    defs: &'a [Def],
    nodes: Vec<Node<'a>>,
    names: Names,
}

impl Reader<'_> {
    /// The name of an item in its module and what it promises, if others can use it.
    fn promise(&self, module: &str, item: &Item) -> Option<(String, Promise)> {
        // What gives a type to an interface is as public as both of them, and has no word for it.
        let implements = matches!(item.kind, ItemKind::Impl { .. });
        let own = |name: &str| if module.is_empty() { name.to_string() } else { format!("{module}.{name}") };
        let def = self.defs.iter().find(|d| d.at == item.at)?;
        let mut lines = Vec::new();
        let name = match &item.kind {
            ItemKind::Test(..) => return None,
            _ if !item.public && !implements => return None,
            ItemKind::Fn(f) | ItemKind::ExternC(_, f) => {
                let sig = self.w.fns.get(&(module.into(), f.head.name.text.clone()))?;
                self.sig(sig, "", &mut lines);
                self.clauses(f, def, &mut lines);
                f.head.name.text.clone()
            }
            ItemKind::Type(t) => {
                let full = own(&t.name.text);
                let info = self.w.types.get(&full)?;
                let ty = Ty::Named(full.clone(), info.generics.iter().map(|g| Ty::Param(g.name.text.clone())).collect());
                let head = format!("{:?} {:?} type{}", info.kind, self.w.class(&ty), generics(&info.generics)).to_lowercase();
                lines.push((Kind::Is, if matches!(info.shape, ShapeTy::Struct(_)) && info.closed() { head + " with private fields" } else { head }));
                match &info.shape {
                    // C sees every field, wherever it is.
                    ShapeTy::Struct(fields) => lines.extend(fields.iter().filter(|(name, _)| info.shows(name) || matches!(info.kind, ast::Kind::Extern { .. })).map(|(name, ty)| (Kind::Is, format!("field {name}: {ty}")))),
                    ShapeTy::Enum(variants) => lines.extend(variants.iter().map(|(name, parts)| (Kind::Is, format!("variant {name}({})", parts.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(", "))))),
                    ShapeTy::Id => lines.push((Kind::Is, "id".into())),
                }
                lines.extend(info.derives.iter().map(|d| (Kind::Derives, d.clone())));
                // No declaration says it, and one more private field can decide it for all who have such a value in an isolate.
                let mut known = info.generics.clone();
                known.iter_mut().for_each(|g| g.bounds.push(ast::Path { at: g.name.at, parts: vec![CROSSES.into()] }));
                if self.w.stays_out(&ty, &known).is_some() {
                    lines.push((Kind::Stays, "out of isolates".into()));
                }
                // An `invariant` speaks only of private fields, and what nobody outside can see is no promise.
                t.name.text.clone()
            }
            ItemKind::Interface(name, _) => {
                for sig in self.w.interfaces.get(&own(&name.text))? {
                    // Whoever has such a type has to follow each change, so all of a method is one line.
                    let mut all = Vec::new();
                    self.sig(sig, &format!(" {}", sig.name), &mut all);
                    lines.push((Kind::Is, all.into_iter().map(|(kind, text)| if kind == Kind::Is { text } else { format!("{} {text}", row(kind).1) }).collect::<Vec<_>>().join(" ")));
                }
                name.text.clone()
            }
            ItemKind::Const(name, _, value) => {
                lines.push((Kind::Is, format!("const {}", self.w.consts.get(&own(&name.text))?)));
                let made = self.p.consts.iter().find(|c| c.0 == own(&name.text));
                lines.push((Kind::Value, self.clause("", value.at, made.iter().map(|c| &c.2).collect(), def) + &self.held(def.at)));
                name.text.clone()
            }
            ItemKind::Impl { interface, target, .. } => {
                lines.push((Kind::Is, "implemented".into()));
                format!("{} for {}", interface.text(), target.name())
            }
        };
        let lines = lines.into_iter().map(|(kind, text)| (kind, self.names.plain(&text))).collect();
        let types = self.nodes.iter().filter(|n| n.def.name == def.name).flat_map(|n| n.types.iter().map(|t| self.names.plain(&t.0))).collect();
        Some((name, Promise { lines, code: self.reached([def.name.clone()].into(), None), types }))
    }

    fn sig(&self, s: &Sig, name: &str, lines: &mut Vec<(Kind, String)>) {
        let params = s.params.iter().map(|(name, mode, ty)| format!("{name}: {}{ty}", match mode { Mode::Read => "", Mode::Mut => "mut ", Mode::Move => "move " }));
        let lends = match s.lends {
            None => String::new(),
            Some((mutable, absent)) => format!("{}{}", if mutable { "mut " } else { "ref " }, if absent { "? " } else { "" }),
        };
        let from = if s.from.is_empty() { String::new() } else { format!(" from {}", s.from.iter().map(|r| r.written.as_str()).collect::<Vec<_>>().join(", ")) };
        let kind = match s.kind {
            FnKind::Plain => "fn", FnKind::Access => "access", FnKind::Iter => "iter", FnKind::Interrupt => "interrupt", FnKind::Extern | FnKind::Callback | FnKind::Handler => "extern fn", FnKind::C => "fn of c",
        };
        lines.push((Kind::Is, format!("{kind}{name}{}({}) -> {lends}{}{from}", generics(&s.generics), params.collect::<Vec<_>>().join(", "), s.ret)));
        lines.extend(s.fails.iter().map(|f| f.to_string()).chain(s.fails_like.iter().cloned()).map(|f| (Kind::Fails, f)));
        lines.extend(s.needs.iter().filter(|n| !vouched(n)).map(|n| (Kind::Needs, n.clone())));
        // No signature says it, and it decides what may be done with the function all the same.
        if let Some(c) = s.needs.iter().find(|n| vouched(n)) {
            lines.push((Kind::Needs, "C, for which the package answers".into()));
            if c != THREADS {
                lines.push((Kind::Needs, "one thread at a time for its C".into()));
            }
        }
    }

    fn clauses(&self, f: &FnDef, def: &Def, lines: &mut Vec<(Kind, String)>) {
        let made = self.p.fns.iter().find(|m| m.at == f.head.name.at || defs::around(self.defs, m.at).is_some_and(|d| d.name == def.name));
        let all: Vec<&Ex> = made.iter().flat_map(|m| m.clauses().chain(m.examples.iter().map(|e| &e.value))).collect();
        for c in &f.clauses {
            let (kind, word) = match (&c.kind, c.audit) {
                (ClauseKind::Requires(_), false) => (Kind::Requires, ""),
                (ClauseKind::Requires(_), true) => (Kind::Requires, "audit "),
                (ClauseKind::Ensures(_), false) => (Kind::Ensures, ""),
                (ClauseKind::Ensures(_), true) => (Kind::Ensures, "audit "),
                (ClauseKind::Example(_), _) => (Kind::Example, ""),
                (ClauseKind::Traps(_), _) => (Kind::Example, "traps "),
                (ClauseKind::Changes(_), _) => (Kind::Ensures, ""),
            };
            if let ClauseKind::Changes(paths) = &c.kind {
                let mut told: Vec<String> = paths.iter().map(|p| self.changed(f, def, p)).collect();
                // Neither the order nor how many private fields there are is told.
                told.sort();
                told.dedup();
                lines.push((kind, format!("changes {}", told.join(", "))));
                continue;
            }
            let at = match &c.kind {
                ClauseKind::Requires(e) | ClauseKind::Ensures(e) | ClauseKind::Example(e) | ClauseKind::Traps(e) => e.at,
                ClauseKind::Changes(_) => unreachable!("it was told"),
            };
            let inside = all.iter().filter(|x| at.start <= x.at.start && x.at.end <= at.end).copied().collect();
            lines.push((kind, self.clause(word, at, inside, def)));
        }
    }

    /// A path that `changes` lists, as far as others can see it.
    fn changed(&self, f: &FnDef, def: &Def, path: &ast::Path) -> String {
        let made = self.p.fns.iter().find(|m| m.at == f.head.name.at || defs::around(self.defs, m.at).is_some_and(|d| d.name == def.name));
        let param = made.and_then(|m| m.sig.params.iter().find(|p| p.0 == path.parts[0]));
        let (mut ty, mut open) = (param.map(|p| p.2.clone()), path.parts[0].clone());
        for part in &path.parts[1..] {
            let Some(now) = ty.as_ref().map(peel) else { break };
            if let Ty::Named(name, _) = now && !self.w.open_field(name, part) {
                return format!("something private of {open}");
            }
            ty = self.w.fields(now).and_then(|all| all.into_iter().find(|f| f.0 == *part)).map(|f| f.1);
            open += &format!(".{part}");
        }
        open
    }

    /// The text of a clause, and behind it the hash of all that it calls but `except`.
    fn clause(&self, word: &str, at: Span, values: Vec<&Ex>, except: &Def) -> String {
        let mut called = BTreeSet::new();
        for v in values {
            v.walk(&mut |x| called.extend(context::used(self.w, self.p, self.defs, x)));
        }
        let hash = self.reached(called, Some(&except.name));
        let text = self.written(at);
        if hash.is_empty() { format!("{word}{text}") } else { format!("{word}{text}{HASH}{hash}") }
    }

    /// The hash of the file that the constant in this definition holds, which its source only names.
    fn held(&self, def: Span) -> String {
        let file = self.p.consts.iter().filter(|c| def.start <= c.2.at.start && c.2.at.end <= def.end).find_map(|c| if let ExKind::File(file) = &c.2.kind { Some(file) } else { None });
        file.map_or(String::new(), |f| format!("{HASH}{}", &sha256(f.bytes())[..16]))
    }

    /// The hash of the source of these definitions and of all that they call, or nothing where they are of the library.
    fn reached(&self, names: BTreeSet<String>, except: Option<&str>) -> String {
        let within = |name: &str, def: &Def| name == def.name || name.strip_prefix(&def.name).is_some_and(|rest| rest.starts_with('.'));
        let mut todo: Vec<String> = names.into_iter().collect();
        let mut found: BTreeMap<String, String> = BTreeMap::new();
        while let Some(name) = todo.pop() {
            for n in self.nodes.iter().filter(|n| within(&name, n.def) && Some(n.def.name.as_str()) != except) {
                let own = self.names.plain(&n.def.name);
                if !found.contains_key(&own) {
                    let written = self.written(n.def.at);
                    // It does the same for whoever may call it.
                    found.insert(own, format!("{}{}", written.strip_prefix("pub ").unwrap_or(&written), self.held(n.def.at)));
                    todo.extend(n.uses.iter().map(|u| u.0.clone()));
                }
            }
        }
        if found.is_empty() { String::new() } else { sha256(format!("{found:?}").as_bytes())[..16].into() }
    }

    /// The source there without its comments and in one line. Only the words count for the spaces, not how somebody wrote it.
    fn written(&self, at: Span) -> String {
        let (source, part) = (&self.w.source, self.w.source.part(at).expect("it is in a file"));
        let mut out = String::new();
        let mut last = &Tok::Newline;
        for t in part.toks.iter().filter(|t| at.start <= t.at.start && t.at.end <= at.end && t.tok != Tok::Newline) {
            let close = match (last, &t.tok) {
                (Tok::Newline | Tok::Sym("(" | "[" | "."), _) | (_, Tok::Sym(")" | "]" | "," | "." | ":")) | (Tok::Name(_), Tok::Sym("(" | "[")) => true,
                _ => false,
            };
            out += if close { "" } else { " " };
            // Only a raw text has lines.
            out += &source.text[t.at.start..t.at.end].replace('\n', "\\n");
            last = &t.tok;
        }
        out
    }
}

fn generics(all: &[Generic]) -> String {
    // In an interface it stands for the type itself, and is not written.
    let all: Vec<&Generic> = all.iter().filter(|g| g.name.text != "self").collect();
    let one = |g: &&Generic| [g.name.text.clone()].into_iter().chain((!g.bounds.is_empty()).then(|| g.bounds.iter().map(|b| b.text()).collect::<Vec<_>>().join(" + "))).collect::<Vec<_>>().join(": ");
    if all.is_empty() { String::new() } else { format!("[{}]", all.iter().map(one).collect::<Vec<_>>().join(", ")) }
}
