//! Compares what a program says of C with the headers that C itself is told by.
//!
//! Clang is asked twice, and never builds anything that runs. The first time it says which types the names have in the headers.
//! The second time it is given one question a line, made of those types, and each line it refuses is a difference. So no
//! rule of C is known here a second time.

use crate::ast::{FnDef, FnKind, ItemKind, Kind, Mode, Span, TypeDef};
use crate::callback::behind;
use crate::diag::{Class, Diag, Edit};
use crate::hir::{Callee, Ex, ExKind, Program};
use crate::interp::{Files, Interp, Value};
use crate::json::Json;
use crate::native;
use crate::lex::{FREE, KEYWORDS, Tok};
use crate::settings::C;
use crate::source::{Part, apart};
use crate::types::{FnTy, Sig, Ty, World, varies};
use std::collections::{HashMap, HashSet};
use std::process::{Command, Stdio};

/// What a program can count on where its C library is that of the system: C11 and POSIX. A name that comes with another
/// header is looked for in those that `wave.toml` lists. One that a system lacks is passed over.
const STANDARD: &[&str] = &[
    "assert", "ctype", "errno", "fenv", "float", "inttypes", "limits", "locale", "math", "setjmp", "signal", "stdbool", "stddef", "stdint", "stdio",
    "stdlib", "string", "time", "wchar", "wctype", "arpa/inet", "dirent", "dlfcn", "fcntl", "fnmatch", "ftw", "glob", "grp", "ifaddrs", "langinfo", "libgen",
    "net/if", "netdb", "netinet/in", "netinet/tcp", "poll", "pthread", "pwd", "regex", "sched", "semaphore", "spawn", "strings", "sys/file", "sys/ioctl",
    "sys/mman", "sys/random", "sys/resource", "sys/select", "sys/socket", "sys/stat", "sys/statvfs", "sys/time", "sys/times", "sys/types", "sys/uio",
    "sys/un", "sys/utsname", "sys/wait", "syslog", "termios", "unistd", "utime",
];

/// The numbers of both languages. The first that fits a type of C is what a hint offers for it.
const NUMBERS: &[(&str, &str)] = &[
    ("c_char", "char"), ("c_short", "short"), ("c_ushort", "unsigned short"), ("c_int", "int"), ("c_uint", "unsigned int"), ("c_long", "long"), ("c_ulong", "unsigned long"),
    ("c_size", "size_t"), ("c_longlong", "long long"), ("c_ulonglong", "unsigned long long"), ("bool", "_Bool"), ("f32", "float"), ("f64", "double"), ("i8", "signed char"), ("u8", "unsigned char"),
    ("i16", "int16_t"), ("i32", "int32_t"), ("i64", "int64_t"), ("u16", "uint16_t"), ("u32", "uint32_t"), ("u64", "uint64_t"),
];

/// What the questions are made of. `H` is a type of the header, `W` one of Wave, and `P` a pointer.
const RULES: &str = r#"
#define IS(H, T) _Generic((H)1, T: 1, default: 0)
#define SAME(A, B) __builtin_types_compatible_p(A, B)
#define VOID(P) _Generic((P)0, void *: 1, const void *: 1, default: 0)
#define BYTE(H) (IS(H, char) || IS(H, signed char) || IS(H, unsigned char))
#define CONST(P) _Generic((P)0, const __typeof__(*(P)0) *: 1, default: 0)
#define VOLATILE(P) _Generic((P)0, volatile __typeof__(*(P)0) *: 1, default: 0)
#define EITHER(c, A, B) __typeof__(*__builtin_choose_expr(c, (A *)0, (B *)0))
#define WHOLE(W, H) ((H)1.5 == (H)1 && !IS(H, _Bool) && IS(H, char) == IS(W, char) && sizeof(H) == sizeof(W) && ((H)-1 < (H)0) == ((W)-1 < (W)0))
#define SAID(c) _Static_assert(c, "")
#pragma clang diagnostic error "-Wmissing-field-initializers"
"#;

/// Line numbers of what Clang refuses, with what it says and notes.
type Refusals = HashMap<usize, String>;

/// A text for Clang, whose lines are counted.
#[derive(Default, Clone)]
struct Asked {
    text: String,
    lines: usize,
}

impl Asked {
    /// Adds a line, and gives its number.
    fn line(&mut self, line: impl AsRef<str>) -> usize {
        self.text.push_str(line.as_ref());
        self.text.push('\n');
        self.lines += 1 + line.as_ref().matches('\n').count();
        self.lines
    }
}

/// What the headers have under the name of a function.
enum Real {
    Missing,
    Macro,
    /// Something else, with its type.
    Value(String),
    Function { text: String, params: Vec<[String; 2]>, open: bool },
}

/// One way in which both sides may differ: the line that asks, and what is said if Clang refuses it.
struct Question {
    line: usize,
    diag: Diag,
    /// Whether Clang notes the two numbers that it compared, those of C first.
    counts: bool,
}

pub enum Wrong {
    /// The program says something else than the headers.
    Program(Vec<Diag>),
    /// The headers that `wave.toml` lists cannot be used.
    Settings(Diag),
}

/// The name that something has in C, which knows no modules. One that is a word of Wave has a `_` behind it here.
pub fn in_c(name: &str) -> &str {
    let name = apart(name).1;
    name.strip_suffix('_').filter(|n| KEYWORDS.contains(n) || FREE.contains(n) || crate::types::is_builtin(n)).unwrap_or(name)
}

/// Where two files declare the same function or type of C and say different things of it. Most of it no header says, such as
/// which function ends something, so each would be right by itself.
pub fn differing(w: &World) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut seen: HashMap<(bool, &str), (Vec<&str>, Span)> = HashMap::new();
    for part in &w.source.parts {
        for item in &part.file.items {
            let (is_type, name, said) = match &item.kind {
                ItemKind::ExternC(_, f) => (false, &f.head.name, words(w, part, f.at)),
                ItemKind::Type(t) if let Kind::Extern { linear } = t.kind => (true, &t.name, if linear { vec!["linear"] } else { vec![] }),
                _ => continue,
            };
            let Some((first, at)) = seen.get(&(is_type, in_c(&name.text))) else {
                seen.insert((is_type, in_c(&name.text)), (said, name.at));
                continue;
            };
            if *first != said {
                let why = if is_type { "only one of them is `linear`, so only there it has to be ended" } else { "the two have to be the same word for word, but for the modules in front of types" };
                let mut d = Diag::new("E0813", name.at, format!("`{}` of C is declared in another file too, and {why}", in_c(&name.text)));
                d.because.push((*at, "the other declaration".into()));
                d.hint("declare it in one file with `pub`, and import that one");
                diags.push(d);
            }
        }
    }
    diags
}

/// What stands there, without comments, ends of lines, and modules in front of names.
fn words<'a>(w: &'a World, part: &Part, at: Span) -> Vec<&'a str> {
    let toks: Vec<_> = part.toks.iter().filter(|t| (at.start..at.end).contains(&t.at.start) && t.tok != Tok::Newline).collect();
    let text = |i: usize| toks.get(i).map_or("", |t| &w.source.text[t.at.start..t.at.end]);
    let in_front = |i: usize| part.names.contains_key(text(i)) && text(i + 1) == ".";
    (0..toks.len()).filter(|i| !in_front(*i) && !(*i > 0 && in_front(i - 1))).map(text).collect()
}

/// Compares every extern, every extern struct and every constant with a number of C. Gives what the linker calls each
/// function. No header may have one of the names in `shown`, which are those of a library that is made here. Each package has
/// headers of its own, so this is done for the files of one.
pub fn compare(w: &World, p: &Program, shown: &[(String, Span)], package: usize) -> std::io::Result<Result<HashMap<String, String>, Wrong>> {
    let c = w.source.project.packages[package].c.as_ref();
    let here = |at: Span| w.source.part(at).is_some_and(|p| p.package == package);
    let items = || w.source.parts.iter().filter(|p| p.package == package).flat_map(|p| &p.file.items);
    let externs: Vec<(&Sig, &FnDef)> = items().filter_map(|i| if let ItemKind::ExternC(_, f) = &i.kind { Some((&*w.fns[&w.function_key(&f.head.name)], f)) } else { None }).collect();
    let reached = |kind: FnKind| -> HashSet<String> {
        let sigs = w.fns.values().filter(|sig| sig.kind == kind);
        sigs.flat_map(|sig| sig.params.iter().map(|p| &p.2).chain([&sig.ret])).flat_map(|ty| w.inside(ty)).collect()
    };
    // One that only exports pass on is the program's own, and stands in the header of the library that is made here.
    let (theirs, ours) = (reached(FnKind::C), reached(FnKind::Extern));
    let known_there = |name: &String| theirs.contains(name) || !ours.contains(name);
    let types: Vec<(String, &TypeDef)> = items().filter_map(|i| if let ItemKind::Type(t) = &i.kind { Some((w.mine(&t.name), t)) } else { None })
        .filter(|(name, t)| matches!(t.kind, Kind::Extern { .. }) && known_there(name)).collect();
    if externs.is_empty() && types.is_empty() && (shown.is_empty() || c.is_none()) {
        return Ok(Ok(HashMap::new()));
    }
    let mut asked = Asked::default();
    let own: Vec<(usize, Span)> = c.iter().flat_map(|c| &c.headers).map(|(name, at)| (asked.line(format!("#include {name}")), *at)).collect();
    for name in STANDARD {
        asked.line(format!("#if __has_include(<{name}.h>)\n#include <{name}.h>\n#endif"));
    }
    let before = asked.lines;
    let names: Vec<&str> = externs.iter().map(|(_, f)| in_c(&f.head.name.text)).collect();
    let mut again = asked.clone();
    let free: Vec<usize> = shown.iter().enumerate().map(|(i, (n, _))| asked.line(format!("#ifndef {n}\nextern __typeof__({n}) wave_free_{i};\n#endif")) - 1).collect();
    for (i, n) in names.iter().enumerate() {
        asked.line(format!("#ifdef {n}\nextern int wave_macro_{i};\n#undef {n}\n#endif"));
        again.line(format!("#undef {n}"));
    }
    let functions: Vec<usize> = names.iter().enumerate().map(|(i, n)| asked.line(format!("extern __typeof__({n}) wave_ask_{i};"))).collect();
    // A tag that is known as another kind is refused, and one in a list of parameters stays there.
    let kinds: Vec<[usize; 3]> = types.iter().map(|(name, _)| in_c(name)).enumerate().map(|(i, n)| [
        asked.line(format!("typedef {n} wave_type_{i};")), asked.line(format!("void wave_union_{i}(union {n} *);")), asked.line(format!("void wave_struct_{i}(struct {n} *);")),
    ]).collect();
    // Most of them have a name that no header has, which is nothing to refuse.
    let constants: Vec<(usize, String, Span)> = p.consts.iter().filter(|k| varies(&k.2.ty) && here(k.2.at)).filter_map(|(name, _, value)| {
        let Ok(Value::Int(n, _)) = Interp::new(w, p, Files::in_memory()).known(name) else { return None };
        let number = if n < 0 { format!("(-{}LL - 1)", -(n + 1)) } else { format!("{n}ULL") };
        Some((asked.line(format!("_Static_assert(({}) == ({}){number}, \"\");", in_c(name), in_number(&value.ty).unwrap())), name.clone(), value.at))
    }).collect();
    let (dumped, refused, said) = clang(&asked.text, &["-fsyntax-only", "-H", "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter", "-Xclang", "wave_"], c)?;
    if let Some((line, why)) = refused.iter().filter(|r| *r.0 <= before).min_by_key(|r| r.0) {
        // One of the program may also upset a later one of the system.
        return match own.iter().find(|h| h.0 >= *line).or(own.first()) {
            Some((_, at)) => Ok(Err(Wrong::Settings(Diag::new("E0810", *at, format!("Clang refuses this header: {}", why.lines().next().unwrap()))))),
            None => Err(std::io::Error::other(format!("the headers of C cannot be read: {why}"))),
        };
    }
    let real = found(&dumped, &functions, &refused);
    let known = |[typedef, a_union, a_struct]: &[usize; 3], name: &str| match [typedef, a_union, a_struct].map(|l| refused.contains_key(l)) {
        [false, ..] => Some(name.to_string()),
        [_, true, false] => Some(format!("struct {name}")),
        [_, false, true] => Some(format!("union {name}")),
        [_, true, true] => Some(format!("enum {name}")),
        [_, false, false] => None,
    };
    let known: HashMap<&str, Option<String>> = types.iter().zip(&kinds).map(|((name, _), k)| (name.as_str(), known(k, in_c(name)))).collect();
    let unknown = types.iter().filter(|(name, _)| known[name.as_str()].is_none() && !w.opaque(&Ty::named(name))).map(|(name, t)| (name.as_str(), t.name.at)).collect();
    let mut second = Second { w, asked: again, questions: Vec::new(), diags: Vec::new(), known, unknown, uses: HashMap::new(), count: 0, has_own: c.is_some() };
    second.asked.line(RULES);
    types.iter().enumerate().filter(|(_, t)| !w.opaque(&Ty::named(&t.0))).for_each(|(i, (name, t))| second.structure(i, name, t));
    for (i, (sig, f)) in externs.iter().enumerate() {
        // Where two files declare it, only the first question about it finds the macro.
        let first = names.iter().position(|n| *n == names[i]).unwrap();
        second.function(i, names[i], sig, f, &real[first]);
    }
    let mut all: Vec<&Ex> = p.fns.iter().map(|f| &f.body).chain(p.tests.iter().map(|t| &t.3)).flat_map(|body| body.exprs()).collect();
    p.fns.iter().flat_map(|f| f.clauses()).for_each(|c| c.walk(&mut |e| all.push(e)));
    for e in all.into_iter().filter(|e| here(e.at)) {
        if let ExKind::Call { callee: Callee::Fn(module, name, _), types, .. } = &e.kind && (module.as_str(), name.as_str()) == ("string", "from_c") {
            second.text(&types[0], e.at);
        }
    }
    let Second { asked, questions, mut diags, .. } = second;
    let (code, differ, _) = clang(&asked.text, &["-S", "-emit-llvm", "-o", "-", "-Xclang", "-disable-llvm-passes", "-MMD", "-MF", "-", "-MT", "wave_made_of"], c)?;
    for mut q in questions {
        let Some(why) = differ.get(&q.line) else { continue };
        // The first thing that is wrong at one place says enough.
        if diags.iter().any(|d: &Diag| d.at == q.diag.at) {
            continue;
        }
        if let Some((theirs, ours)) = numbers(why).filter(|_| q.counts) {
            q.diag.message.push_str(&format!(": {theirs} in C, and {ours} here"));
        }
        diags.push(q.diag);
    }
    for ((name, at), _) in shown.iter().zip(free).filter(|(_, line)| !refused.contains_key(line)) {
        let mut d = Diag::new("E0805", *at, format!("the library would show `{name}`, and a header of C has something of that name"));
        d.hint("`-o` gives the library another name, which every name in it begins with");
        diags.push(d);
    }
    for (line, name, at) in constants {
        if let Some(why) = refused.get(&line).filter(|why| ["static assertion failed", "static_assert failed"].iter().any(|s| why.starts_with(s))) {
            let said = numbers(why).map_or(String::new(), |(theirs, ours)| format!(": {theirs} there, and {ours} here"));
            diags.push(Diag::new("E0811", at, format!("`{name}` is another number in C{said}")));
        }
    }
    // What a header includes lies below the folder too. Clang lists the files only where nothing else is wrong.
    if let (Some(c), Some(at)) = (c, code.find("wave_made_of: ")) {
        let list = code[at..].split_inclusive('\n').scan(true, |goes_on, line| std::mem::replace(goes_on, line.ends_with("\\\n")).then_some(line));
        // `-H` puts a point in front for each header around one.
        let entered = said.lines().filter_map(|l| l.split_once(' ')).filter(|(points, _)| points.bytes().all(|b| b == b'.')).map(|(_, name)| name);
        if let Some(file) = native::outside(&c.folder, &list.collect::<String>(), entered) {
            return Ok(Err(Wrong::Settings(Diag::new("E0810", c.headers[0].1, format!("this header or one after it includes `{file}`, which is outside of the folder of `wave.toml`")))));
        }
    }
    // There is no code as long as anything is wrong.
    let (mut symbols, written) = (HashMap::new(), if diags.is_empty() && differ.is_empty() { &*externs } else { &[] });
    if let Some((line, why)) = differ.iter().next().filter(|_| diags.is_empty()) {
        return Err(std::io::Error::other(format!("a question about the headers was refused, which is a mistake in `wave`: {line}: {why}")));
    }
    for (i, (_, f)) in written.iter().enumerate() {
        match symbol(&code, i) {
            Some(name) => drop(symbols.insert(f.head.name.text.clone(), name)),
            None => {
                let mut d = Diag::new("E0811", f.head.name.at, format!("`{}` is `static` in its header, so there is no function to be linked with", names[i]));
                d.hint(AROUND);
                diags.push(d);
            }
        }
    }
    diags.sort_by_key(|d| d.at.start);
    Ok(if diags.is_empty() { Ok(symbols) } else { Err(Wrong::Program(diags)) })
}

/// What to do about C that cannot be called from here.
const AROUND: &str = "write a small C function that does it, and list it in `sources` of `wave.toml`";

/// Has Clang read `text` as it reads C that it compiles, and gives what it writes, which lines it refuses, and all that it says.
fn clang(text: &str, how: &[&str], c: Option<&C>) -> std::io::Result<(String, Refusals, String)> {
    let mut clang = Command::new("clang");
    c.map(|c| clang.current_dir(&c.folder).args(native::FINDS));
    // Clang knows some functions by itself, and here only the headers count.
    clang.args(crate::CLANG.iter().filter(|a| !["-lm", "-w"].contains(a))).args(["-fno-builtin", "-ferror-limit=0", "-fno-color-diagnostics", "-fno-caret-diagnostics"]).args(how);
    let out = crate::fed(clang.stdout(Stdio::piped()).stderr(Stdio::piped()), text)?.wait_with_output()?;
    let (mut refused, mut last, mut from) = (Refusals::new(), None, 1);
    let line = |place: &str| place.split(':').next()?.parse().ok();
    let all = String::from_utf8_lossy(&out.stderr).into_owned();
    for said in all.lines() {
        if let Some(n) = said.strip_prefix("In file included from <stdin>:").and_then(line) {
            from = n;
        }
        let of = |mark| said.split_once(mark).map(|(place, why): (&str, &str)| (place.to_string(), why.to_string()));
        if let Some((place, why)) = of(": error: ").or_else(|| of(": fatal error: ")) {
            // What is wrong in a header counts for the line that includes it.
            let (line, why) = match place.strip_prefix("<stdin>:").and_then(line) {
                Some(line) => (line, why),
                None => (from, format!("{place}: {why}")),
            };
            last = Some(line);
            refused.entry(line).or_insert(why);
        } else if let (Some((_, note)), Some(line)) = (of(": note: "), last) {
            refused.get_mut(&line).unwrap().push_str(&format!("\n{note}"));
        }
    }
    if !out.status.success() && refused.is_empty() {
        return Err(std::io::Error::other(format!("it could not read the headers of C: {all}")));
    }
    Ok((String::from_utf8_lossy(&out.stdout).into_owned(), refused, all))
}

/// The two numbers of a comparison that was false.
fn numbers(why: &str) -> Option<(&str, &str)> {
    let note = why.lines().find_map(|l| l.strip_prefix("expression evaluates to '"))?;
    note.trim_end_matches('\'').trim_matches(['(', ')']).split_once(" == ")
}

/// Reads what Clang says about each `wave_ask_`.
fn found(dumped: &str, lines: &[usize], refused: &Refusals) -> Vec<Real> {
    // One object after the other, with a line between them that names it. What is inside of one is indented.
    let objects = dumped.split_inclusive("\n}\n").filter_map(|one| Json::read(&one[one.find("{\n")?..]));
    let all: HashMap<String, Json> = objects.map(|decl| (decl.str("name").unwrap_or_default().to_string(), decl)).collect();
    let one = |(i, line): (usize, &usize)| {
        let Some(decl) = all.get(&format!("wave_ask_{i}")).filter(|_| !refused.contains_key(line)) else {
            return if all.contains_key(&format!("wave_macro_{i}")) { Real::Macro } else { Real::Missing };
        };
        let [_, text] = texts(decl);
        if decl.str("kind") != Some("FunctionDecl") {
            return Real::Value(text);
        }
        let inner = if let Some(Json::List(all)) = decl.get("inner") { all.as_slice() } else { &[] };
        let params = inner.iter().filter(|p| p.str("kind") == Some("ParmVarDecl")).map(texts).collect();
        // `int f()` says nothing about what it takes.
        let open = decl.get("variadic") == Some(&Json::Bool(true));
        Real::Function { open: open || no_list(&text), text, params }
    };
    lines.iter().enumerate().map(one).collect()
}

/// Whether the type of a function is written like `int ()`, which says nothing about what it takes.
fn no_list(text: &str) -> bool {
    text.contains(" ()") || text.contains("*()")
}

/// What the function that a pointer of the type `text` leads to gives back and takes, as C writes both: `int (*)(void *, int)`.
/// Nothing for what is no such pointer, takes any number of arguments, or is called in a way of its own.
fn pointed(text: &str) -> Option<(String, Vec<String>)> {
    let (ret, rest) = text.split_once("(*")?;
    let (qualifiers, rest) = rest.split_once(")(")?;
    let list = rest.strip_suffix(')')?;
    if qualifiers.contains('(') {
        return None;
    }
    let (mut parts, mut deep) = (vec![String::new()], 0);
    for c in list.chars() {
        match c {
            '(' | '[' | '{' => deep += 1,
            // The list has ended, and an attribute says that it is called in another way.
            ')' | ']' | '}' if deep == 0 => return None,
            ')' | ']' | '}' => deep -= 1,
            _ => {}
        }
        match c {
            ',' if deep == 0 => parts.push(String::new()),
            c => parts.last_mut().unwrap().push(c),
        }
    }
    let parts: Vec<String> = parts.iter().map(|p| p.trim().to_string()).collect();
    match &parts[..] {
        [one] if one == "void" => Some((ret.trim().into(), vec![])),
        // Without a list it says nothing about what it takes.
        [one] if one.is_empty() => None,
        all if all.iter().any(|p| p == "...") => None,
        _ => Some((ret.trim().into(), parts)),
    }
}

/// The type of a declaration as its header has it, and what that stands for.
fn texts(decl: &Json) -> [String; 2] {
    let Some(ty) = decl.get("type") else { return Default::default() };
    let written = ty.str("qualType").unwrap_or_default();
    [written, ty.str("desugaredQualType").unwrap_or(written)].map(String::from)
}

/// What the runtime's C writes for the name that the linker has for function `i`, or nothing if it lies in the header.
fn symbol(code: &str, i: usize) -> Option<String> {
    let line = code.lines().find_map(|l| l.strip_prefix(&format!("@wave_symbol_{i} = ")))?;
    let name = line.split_once('@')?.1;
    let name = match name.strip_prefix('"') {
        Some(quoted) => &quoted[..quoted.find('"')?],
        None => &name[..name.find(|c: char| !(c.is_ascii_alphanumeric() || "_$.".contains(c))).unwrap_or(name.len())],
    };
    let own = |l: &str| l.starts_with("define internal") && (l.contains(&format!("@{name}(")) || l.contains(&format!("@\"{name}\"(")));
    if code.lines().any(own) {
        return None;
    }
    // A name that C gave with `__asm__` is whole, and the others get what the system puts in front of each.
    Some(match name.strip_prefix("\\01") {
        Some(whole) => format!("__asm__(\"{whole}\")"),
        None => format!("C_NAME(\"{name}\")"),
    })
}

struct Second<'a> {
    w: &'a World,
    asked: Asked,
    questions: Vec<Question>,
    diags: Vec<Diag>,
    /// What each extern struct is in C, for those that a header knows.
    known: HashMap<&'a str, Option<String>>,
    /// Where those stand that no header knows, but for the opaque ones.
    unknown: HashMap<&'a str, Span>,
    /// For an opaque type that no header knows, the last name for what it stands for, and who used it first.
    uses: HashMap<String, (String, String)>,
    count: usize,
    has_own: bool,
}

impl Second<'_> {
    /// Refuses `line` with `diag`, if Clang does.
    fn ask(&mut self, line: String, diag: Diag) {
        self.put(line, diag, false);
    }

    /// The same, where Clang says which two numbers it compared.
    fn count(&mut self, theirs: &str, ours: &str, diag: Diag) {
        self.put(format!("SAID({theirs} == {ours});"), diag, true);
    }

    fn put(&mut self, line: String, diag: Diag, counts: bool) {
        let line = self.asked.line(line);
        self.questions.push(Question { line, diag, counts });
    }

    /// A name for a type, which Clang refuses with `diag` if it is none.
    fn name(&mut self, ty: &str, diag: &Diag) -> String {
        self.count += 1;
        let name = format!("wave_{}", self.count);
        self.ask(format!("typedef __typeof__({ty}) {name};"), diag.clone());
        name
    }

    /// Asks whether C has the struct `name` where it has a type `h`, which `any` allows to be another one. A struct that no
    /// header knows is the program's own. C promises nothing about it only where it takes a `void *`.
    fn same(&mut self, h: &str, name: &str, any: Option<&str>, diag: &Diag) {
        let theirs = self.known.get(name).cloned().flatten();
        let mut diag = diag.clone();
        if let Some(at) = self.unknown.get(name) {
            let mut d = Diag::new("E0812", *at, format!("no header in reach has a type `{}`, so nothing says whether this is right", in_c(name)));
            d.because.push((diag.at, "without a header C may have it only as a `void *`, and may not count how many there are".into()));
            d.hint("give it the name that it has in C, and list its header in `wave.toml` unless it is one of C or POSIX");
            diag = d;
        }
        let any = any.map(|pointer| format!("VOID({pointer})"));
        let same = theirs.map(|t| format!("SAME({h}, {t})"));
        self.ask(format!("SAID({});", any.into_iter().chain(same).reduce(|a, b| format!("{a} || {b}")).unwrap_or("0".into())), diag);
    }

    /// Asks whether a type of the header, called `h`, is what `ty` says: in a field, or in memory that a pointer leads to.
    /// There a `u8` is any byte.
    fn element(&mut self, h: &str, ty: &Ty, diag: &Diag) {
        let Ty::Named(name, args) = ty else { return };
        match in_number(ty) {
            Some(_) if name == "u8" => self.ask(format!("SAID(BYTE({h}));"), diag.clone()),
            Some(_) => self.number(h, ty, diag),
            None if name == "array" => {
                let one = self.name(&format!("(*({h} *)0)[0]"), diag);
                self.ask(format!("SAID(!SAME({h}, __typeof__(&(*({h} *)0)[0])) && sizeof({h}) == {} * sizeof({one}));", args[1]), diag.clone());
                self.element(&one, &args[0], diag);
            }
            None => self.same(h, name, None, diag),
        }
    }

    fn number(&mut self, h: &str, ty: &Ty, diag: &Diag) {
        let ours = in_number(ty).expect("a number");
        let said = if ["bool", "f32", "f64"].iter().any(|n| ty.is(n)) { format!("IS({h}, {ours})") } else { format!("WHOLE({ours}, {h})") };
        self.ask(format!("SAID({said});"), diag.clone());
    }

    /// Asks whether `pointer` leads to the C that the opaque type `of` stands for. One that no header knows by its name
    /// stands for the first type it is used for, and for no other.
    fn opaque(&mut self, pointer: &str, of: &str, by: &str, diag: &Diag) {
        let target = self.name(&format!("*({pointer})0"), diag);
        // The one target that is no type of the headers.
        let theirs = if of == "c_char" { Some("char".to_string()) } else { self.known.get(of).cloned().flatten() };
        if let Some(theirs) = theirs {
            return self.ask(format!("SAID(VOID({pointer}) || SAME({target}, {theirs}));"), diag.clone());
        }
        let Some((before, first)) = self.uses.get(of).cloned() else {
            return drop(self.uses.insert(of.into(), (target, by.into())));
        };
        let mut twice = diag.clone();
        twice.message.push_str(&format!(". No header has a type `{of}`, and for `{first}` it stands for another one"));
        // A byte is a byte, whatever its sign.
        self.ask(format!("SAID(VOID({pointer}) || VOID({before} *) || SAME({target}, {before}) || __builtin_choose_expr(SAME({target}, char) || SAME({target}, unsigned char), SAME({before}, char) || SAME({before}, unsigned char), 0));"), twice);
        let both = self.name(&format!("EITHER(VOID({before} *), {target}, {before})"), diag);
        self.uses.insert(of.into(), (both, first));
    }

    /// Asks about something that is passed: a parameter, or with `Mode::Move` a result.
    fn passed(&mut self, h: &str, mode: Mode, ty: &Ty, by: &str, diag: &Diag) {
        let Ty::Named(name, args) = ty else { return };
        if ty.is("unit") {
            return self.ask(format!("SAID(SAME({h}, void));"), diag.clone());
        }
        if in_number(ty).is_some() {
            return self.number(h, ty, diag);
        }
        if name == "option" && args[0].is("cptr") && mode == Mode::Mut {
            // C puts a pointer there.
            let place = self.name(&format!("*({h})0"), diag);
            self.ask(format!("SAID(!CONST({h}));"), diag.clone());
            return self.passed(&place, Mode::Read, ty, by, diag);
        }
        let ty = if name == "option" { &args[0] } else { ty };
        let Ty::Named(name, args) = ty else { return };
        if name == "cptr" {
            return self.opaque(h, &args[0].to_string(), by, diag);
        }
        let mut keeps = diag.clone();
        keeps.message.push_str(if mode == Mode::Mut { ". C says that it only reads it" } else { ". C does not say that it only reads it" });
        keeps.hint(if mode == Mode::Mut { "leave the `mut` out" } else { "write `mut`, unless its documentation says that C changes nothing there; then a C function around it can say so" });
        let element = match name.as_str() {
            "cstr" => Ty::named("c_char"),
            "slice" => args[0].clone(),
            _ => ty.clone(),
        };
        let target = self.name(&format!("*({h})0"), diag);
        let ours = in_number(&element).unwrap_or("char");
        let seen = self.name(&format!("EITHER(VOID({h}), {ours}, {target})"), diag);
        if in_number(&element).is_some() {
            self.element(&seen, &element, diag);
        } else {
            self.same(&target, &element.to_string(), Some(h), diag);
        }
        self.ask(format!("SAID({}CONST({h}));", if mode == Mode::Mut { "!" } else { "" }), keeps);
        let mut watched = diag.clone();
        watched.message.push_str(". C expects that something else changes it meanwhile");
        self.ask(format!("SAID(!VOLATILE({h}));"), watched);
    }

    /// Asks whether C calls a function that it is given, of the type `text`, in the way that `f` says.
    fn called(&mut self, text: &str, f: &FnTy, by: &str, diag: &Diag) {
        let Some((ret, list)) = pointed(text) else {
            let mut d = diag.clone();
            d.hint(AROUND);
            return self.diags.push(d);
        };
        let slice = |ty: &Ty| ty.is("slice");
        let wants: usize = f.params.iter().map(|p| 1 + usize::from(slice(&p.1))).sum();
        if list.len() != wants {
            let mut d = diag.clone();
            d.message.push_str(&format!(". C calls it with {}, and not with {wants}", list.len()));
            d.hint("write its parameters as they stand there; a `slice` is a pointer and the number of its elements");
            return self.diags.push(d);
        }
        let names: Vec<String> = list.iter().map(|p| self.name(p, diag)).collect();
        let mut left = names.iter();
        for (mode, ty) in &f.params {
            let h = left.next().unwrap();
            if behind(*mode, ty).is_some() {
                let mut first = diag.clone();
                first.message.push_str(". What C hands back has to come first");
                first.hint(AROUND);
                self.ask(format!("SAID(VOID({h}));"), first);
            } else if in_number(ty).is_some() {
                self.number(h, ty, diag);
            } else if ty.is("cptr") || ty.is("option") {
                self.passed(h, *mode, ty, by, diag);
            } else {
                let element = if let Ty::Named(_, of) = ty && slice(ty) { &of[0] } else { ty };
                let target = self.name(&format!("*({h})0"), diag);
                // Where C has a `void *`, only the program knows what lies there. But the length of a list counts elements.
                let any = !slice(ty) || ["u8", "i8", "c_char"].iter().any(|n| element.is(n));
                if let Some(ours) = in_number(element) {
                    let same = if element.is("u8") { format!("BYTE({target})") } else { format!("SAME({target}, {ours})") };
                    self.ask(format!("SAID({}{same});", if any { format!("VOID({h}) || ") } else { String::new() }), diag.clone());
                } else {
                    self.same(&target, &element.to_string(), any.then_some(h), diag);
                }
                if *mode == Mode::Mut {
                    let mut keeps = diag.clone();
                    keeps.message.push_str(". C says that the function only reads it");
                    keeps.hint("leave the `mut` out");
                    self.ask(format!("SAID(!CONST({h}));"), keeps);
                }
                self.ask(format!("SAID(!VOLATILE({h}));"), diag.clone());
            }
            if slice(ty) {
                let n = left.next().unwrap();
                self.ask(format!("SAID(WHOLE(int64_t, {n}) || WHOLE(uint64_t, {n}));"), diag.clone());
            }
        }
        let given = self.name(&ret, diag);
        if f.ret.is("unit") {
            self.ask(format!("SAID(SAME({given}, void));"), diag.clone());
        } else {
            self.number(&given, &f.ret, diag);
        }
    }

    fn function(&mut self, i: usize, name: &str, sig: &Sig, f: &FnDef, real: &Real) {
        let at = f.head.name.at;
        let mut not = |code, why: String, hint: &str| {
            let mut d = Diag::new(code, at, why);
            d.hint(hint);
            self.diags.push(d);
        };
        let (text, params) = match real {
            Real::Missing => {
                let hint = if self.has_own { "list the header that has it in `wave.toml`" } else { "name its library in a `wave.toml` beside this file, with `[c]`, `library`, `headers` and either `sources` or `system = true`" };
                return not("E0812", format!("no header in reach has a function `{name}`, so nothing says whether this is right"), hint);
            }
            Real::Macro => return not("E0811", format!("`{name}` is only a macro in C, and no function that could be called"), AROUND),
            Real::Value(text) => return not("E0811", format!("`{name}` is no function in C, but `{text}`"), AROUND),
            Real::Function { text, open: true, .. } if no_list(text) => return not("E0811", format!("`{name}` is `{text}` in C, which does not say what it takes"), AROUND),
            Real::Function { text, open: true, .. } => return not("E0811", format!("`{name}` is `{text}` in C. It takes any number of arguments, which are passed in another way than those of a call from here"), AROUND),
            Real::Function { text, params, .. } if params.len() != sig.params.len() => {
                return not("E0811", format!("`{name}` is `{text}` in C, which takes {} and not {}", params.len(), sig.params.len()), "write the parameters as they stand there");
            }
            Real::Function { text, params, .. } => (text, params),
        };
        let mut called = Vec::new();
        for (((_, mode, ty), param), theirs) in sig.params.iter().zip(&f.head.params).zip(params) {
            let word = match mode { Mode::Read => "", Mode::Mut => "mut ", Mode::Move => "move " };
            let mut diag = Diag::new("E0811", param.ty.at, format!("`{name}` takes `{}` here in C, which is no `{word}{ty}`", theirs[0]));
            suggest(&mut diag, param.ty.at, theirs);
            let h = self.name(&theirs[0], &diag);
            match ty {
                Ty::Fn(f) => self.called(&theirs[1], f, &format!("a function that `{name}` takes"), &diag),
                // It is a number for the program, and C hands it back as it is.
                ty if behind(*mode, ty).is_some() => self.ask(format!("SAID(VOID({h}));"), diag),
                ty => self.passed(&h, *mode, ty, name, &diag),
            }
            called.push(h);
        }
        let ret = f.head.ret.as_ref();
        let mut diag = Diag::new("E0811", ret.map_or(at, |r| r.ty.at), if ret.is_some() { format!("`{name}` is `{text}` in C, which gives back no `{}`", sig.ret) } else { format!("`{name}` is `{text}` in C, and what it gives back is not mentioned here") });
        if let Some(r) = ret {
            let theirs = text.split(" (").next().unwrap();
            suggest(&mut diag, r.ty.at, &[theirs.into(), theirs.into()]);
        }
        let given: Vec<String> = called.iter().map(|h| format!("*({h} *)0")).collect();
        let h = self.name(&format!("((__typeof__({name}) *)0)({})", given.join(", ")), &diag);
        self.passed(&h, Mode::Move, &sig.ret, name, &diag);
        // What the first answer said, put together again, has to be the function. A call of another kind is not.
        let list = if called.is_empty() { "void".into() } else { called.join(", ") };
        self.ask(format!("SAID(SAME(__typeof__({name}), {h}({list})));"), Diag::new("E0811", at, format!("`{name}` is `{text}` in C, and is called in another way than functions are from here")));
        self.asked.line(format!("const void *const wave_symbol_{i} = (const void *)&{name};"));
    }

    /// Asks whether a pointer to `to` leads to text, as `string.from_c` reads it.
    fn text(&mut self, to: &Ty, at: Span) {
        if let Ty::Param(t) = to {
            let mut d = Diag::new("E0811", at, format!("nothing says here whether a `cptr[{t}]` leads to text in C"));
            d.hint("write the type that it points to, and no type parameter");
            return self.diags.push(d);
        }
        let name = to.to_string();
        // What no function of C uses has no pointer either.
        let Some(theirs) = self.known.get(name.as_str()).cloned().flatten().or_else(|| self.uses.get(&name).map(|u| u.0.clone())) else { return };
        self.ask(format!("SAID(SAME({theirs}, char) || SAME({theirs}, unsigned char));"), Diag::new("E0811", at, format!("a `cptr[{name}]` does not lead to a `char` in C, so there is no text to read")));
    }

    fn structure(&mut self, i: usize, name: &str, t: &TypeDef) {
        let Some(theirs) = self.known[name].clone() else { return };
        let crate::ast::Shape::Struct(written) = &t.shape else { return };
        let fields = self.w.fields(&Ty::named(name)).unwrap_or_default();
        let inside: String = fields.iter().map(|(n, ty)| self.field(ty, &format!("f_{n}"))).collect();
        self.asked.line(format!("struct wave_ours_{i} {{ {inside}}};"));
        for ((n, ty), at) in fields.iter().zip(written.iter().map(|f| f.ty.at)) {
            let c = in_c(n);
            let place = format!("(({theirs} *)0)->{c}");
            let h = self.name(&place, &Diag::new("E0812", at, format!("`{theirs}` has no field `{c}` in C that has a place of its own")));
            let diag = Diag::new("E0811", at, format!("`{c}` of `{theirs}` is no `{ty}` in C"));
            match ty {
                Ty::Named(o, of) if o == "option" && of[0].is("cptr") => {
                    let Ty::Named(_, to) = &of[0] else { unreachable!("a `cptr`") };
                    self.opaque(&h, &to[0].to_string(), &format!("{name}.{n}"), &diag);
                }
                _ => self.element(&h, ty, &diag),
            }
            self.count(&format!("__builtin_offsetof({theirs}, {c})"), &format!("__builtin_offsetof(struct wave_ours_{i}, f_{n})"), Diag::new("E0811", at, format!("`{c}` of `{theirs}` begins at another byte")));
        }
        let at = t.name.at;
        // Clang warns of a field that gets no value, and `RULES` makes an error of that.
        let all = vec!["{0}"; fields.len()].join(", ");
        self.ask(format!("static const {theirs} wave_all_{i} = {{{all}}};"), Diag::new("E0811", at, format!("`{theirs}` has more fields in C than here")));
        self.count(&format!("sizeof({theirs})"), &format!("sizeof(struct wave_ours_{i})"), Diag::new("E0811", at, format!("`{theirs}` has another size in bytes")));
        self.count(&format!("_Alignof({theirs})"), &format!("_Alignof(struct wave_ours_{i})"), Diag::new("E0811", at, format!("`{theirs}` is aligned to another number of bytes")));
    }

    /// A field as the program lays it out.
    fn field(&self, ty: &Ty, name: &str) -> String {
        let Ty::Named(n, args) = ty else { return String::new() };
        match in_number(ty) {
            Some(c) => format!("{c} {name}; "),
            None if n == "array" => self.field(&args[0], &format!("{name}[{}]", args[1])),
            None if n == "option" => format!("void *{name}; "),
            None => {
                let fields = self.w.fields(ty).unwrap_or_default();
                format!("struct {{ {}}} {name}; ", fields.iter().map(|(n, t)| self.field(t, &format!("f_{n}"))).collect::<String>())
            }
        }
    }
}

fn in_number(ty: &Ty) -> Option<&'static str> {
    NUMBERS.iter().find(|n| ty.is(n.0)).map(|n| n.1)
}

/// Offers the type that stands for one of C, as it is written or for what that stands, where there is no doubt.
fn suggest(diag: &mut Diag, at: Span, theirs: &[String; 2]) {
    let number = theirs.iter().find_map(|t| NUMBERS.iter().find(|n| n.1 == t)).map(|n| n.0);
    if let Some(ours) = number.or((theirs[1] == "const char *").then_some("cstr")) {
        diag.fix(Class::Semantic, format!("it is `{ours}`"), vec![Edit::Replace(at, ours.into())]);
    }
}
