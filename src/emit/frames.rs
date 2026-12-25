//! Functions that wait, as state machines.
//!
//! The walk writes the same C for them as for any other function. What differs is how a pause is written, that parameters
//! and the result lie in a frame, and what `step` does with the finished text: every variable that is needed after a pause
//! moves into the frame. The names are made here and every way through the C goes down the page, except for loops, so the
//! text itself says from where to where a variable is needed.

use super::*;

/// What the frame of a function holds besides its own variables, gathered while the function is written.
#[derive(Default)]
pub(super) struct Frame {
    /// How many places there are to go on from.
    pauses: usize,
    /// The C type and the name of all that lies in the room for callees. One at a time is in use.
    callees: Vec<(String, String)>,
    /// The functions whose frames are part of this one.
    holds: Vec<String>,
}

impl Frame {
    pub(super) fn hold(&mut self, name: &str) {
        self.holds.push(name.into());
    }
}

/// A function that waits, once its code is written.
pub(super) struct Step<'s> {
    pub name: &'s str,
    pub inline: &'s str,
    /// Definitions that its frame needs.
    pub before: String,
    /// The first fields, which whoever starts it fills in, and those among them that the code uses as variables.
    pub head: String,
    pub fixed: &'s [&'s str],
    /// What is looked up again whenever it goes on.
    pub top: String,
    pub code: String,
    /// What it answers at its end.
    pub ends: &'s str,
}

/// How a function that waits is reached.
pub(super) enum Reached {
    /// By its name. Its frame lies in the caller's.
    Here(String),
    /// By its name, with a frame of its own.
    Boxed(String),
    /// Through a value of this C type: its code, what it captured, and room that was lent for its frame. `told` says in C
    /// whether a signature allows for a frame from the heap.
    Value { c: String, code: String, env: String, room: String, told: String },
}

/// What a `yield` leads to, or what a library function gives its elements to.
pub(super) enum Given {
    /// A C value that is called, or nothing.
    Plain(String),
    /// A block that waits: its name, and what it refers to.
    Block { name: String, env: Option<String> },
    /// A function value that waits, as an argument, and `told` as in `Reached::Value`.
    Value(String, Ty, String),
}

/// What a function value is made from: a function, with a first argument of its own, or a value of another type in `f`.
pub(super) enum Bridged {
    Name(String, Option<String>),
    Value(Ty),
}

/// How a function ends that whoever called it asks about a cancel.
pub(super) const ENDS: &str = "t->gone ? GONE : DONE";

impl<'a> Emit<'a> {
    fn frame(&mut self) -> &mut Frame {
        self.bodies.last_mut().unwrap().frame.as_mut().expect("only a function that waits pauses")
    }

    /// Room for a callee. What was there before has ended.
    fn callee(&mut self, c: String, name: &str, holds: &[&str]) -> String {
        let frame = self.frame();
        if !frame.callees.iter().any(|m| m.1 == name) {
            frame.callees.push((c, name.into()));
        }
        frame.holds.extend(holds.iter().map(|h| h.to_string()));
        format!("frame->callee.{name}")
    }

    /// A new place to go on from.
    fn place(&mut self) -> usize {
        let frame = self.frame();
        frame.pauses += 1;
        frame.pauses
    }

    /// The variable for the next operation of the runtime, which has the C type `c` and begins with a `wave_wait`.
    pub(super) fn waiter(&mut self, c: &str, name: &str, holds: &[&str]) -> String {
        if self.machine { self.callee(c.into(), name, holds) } else { self.name(name) }
    }

    /// Runs an operation of the runtime that may let others go first. `t->gone` says afterwards whether it was cut off.
    /// This is all that differs between the two lowerings where a function waits by itself.
    pub(super) fn pause(&mut self, c: &str, wait: &str, operation: &str) -> String {
        if !self.machine {
            return format!("{c} {wait}; PAUSE((wave_wait *)&{wait}, {operation});");
        }
        let k = self.place();
        format!("if ((s = {operation}) == PAUSED) {{\nframe->at = {k};\nreturn PAUSED;\nresume${k}: s = wave_waited((const wave_wait *)&{wait});\n}}\nt->gone = s == GONE;\n")
    }

    /// Goes on in a function that waits, and comes back to it for as long as it has not ended.
    fn follow(&mut self, run: &str) {
        let k = self.place();
        self.line(format!("resume${k}: ;\nif ((s = {run}) <= CALLS) {{\nframe->at = {k};\nreturn s;\n}}"));
    }

    /// Calls a function that waits, with the block that it lends to if there is one. Gives what `outcome` does.
    pub(super) fn awaited(&mut self, to: Reached, sig: &Signature, args: &[String], block: Given) -> String {
        let depth = self.bodies.last().unwrap().depth;
        let block = if let Given::Block { name, env } = block { Some((name, env)) } else { None };
        let (mut parts, mut holds) = (String::new(), vec![]);
        if let Reached::Here(name) = &to {
            parts.push_str(&format!(" {name}_frame call;"));
            holds.push(name.as_str());
        }
        if let Some((name, _)) = &block {
            parts.push_str(&format!(" {name}_frame block;"));
            holds.push(name);
        }
        let room = match (&to, &block) {
            (Reached::Here(name), None) => self.callee(format!("{name}_frame"), name, &holds),
            (_, Some(_)) => {
                let open = self.name("open");
                self.callee(format!("struct {{{parts} }}"), &open, &holds)
            }
            (Reached::Boxed(_) | Reached::Value { .. }, None) => String::new(),
        };
        let (it, boxed) = match &to {
            Reached::Here(_) if block.is_some() => (format!("{room}.call."), None),
            Reached::Here(_) => (format!("{room}."), None),
            Reached::Boxed(_) | Reached::Value { .. } => {
                let (c, code, lent, told) = match &to {
                    Reached::Value { c, code, room, told, .. } => (c.clone(), code.clone(), room.clone(), told.clone()),
                    Reached::Boxed(name) | Reached::Here(name) => (name.clone(), format!("&code${name}"), "0".into(), "true".into()),
                };
                let name = self.name("called");
                let declared = self.declare(&format!("{c}_frame *"), &name);
                self.line(format!("{declared} = wave_box_open(t, {code}, {lent}, {told});"));
                (format!("{name}->"), Some(name))
            }
        };
        let mut start = format!("{it}at = 0; {it}depth = {depth};");
        if let Reached::Value { env, .. } = &to {
            start.push_str(&format!(" {it}env = {env};"));
        }
        for (i, v) in args.iter().enumerate() {
            start.push_str(&format!(" {it}p{i} = {v};"));
        }
        if let Some((name, env)) = block {
            start.push_str(&format!(" {it}block = (void *)&{room}.block; {}", Self::block_start(&format!("{room}.block"), &name, env)));
        }
        self.line(start);
        match (&to, &boxed) {
            (Reached::Here(name), _) => {
                let place = it.strip_suffix('.').unwrap().to_string();
                self.follow(&format!("{name}(t, &{place})"));
            }
            _ => {
                let k = self.place();
                self.line(format!("frame->at = {k};\nreturn CALLS;\nresume${k}: ;"));
            }
        }
        let out = if gives_nothing(sig) { "0".into() } else {
            let out = self.out_type(sig);
            let (name, c) = (self.name("out"), self.c(&out));
            let declared = self.declare(&c, &name);
            self.line(format!("{declared} = {it}ret;"));
            name
        };
        if let Some(boxed) = boxed {
            self.line(format!("wave_box_close({boxed});"));
        }
        out
    }

    fn block_start(place: &str, name: &str, env: Option<String>) -> String {
        format!("{place}.run = {name};{}", env.map_or(String::new(), |env| format!(" {place}.env = {env};")))
    }

    /// Lends `v` to a block that waits, and goes on when the block has ended.
    pub(super) fn lend_to(&mut self, block: &str, v: &str) {
        let depth = self.bodies.last().unwrap().depth;
        self.line(format!("{block}->at = 0; {block}->depth = {depth}; {block}->stop = false; {block}->lent = {v};"));
        self.follow(&format!("{block}->run(t, {block})"));
    }

    /// Gives an element to `to`. `head` is the loop around it, or nothing.
    pub(super) fn each_given(&mut self, to: &Given, head: &str, element: &str) -> String {
        let depth = self.bodies.last().unwrap().depth;
        if let Given::Plain(f) = to {
            return format!("{head}{f}.call({f}.env, {}, {element});", self.passed(depth));
        }
        // The variable that the loop declares.
        if let Some((c, name)) = head.strip_prefix("for (").and_then(|h| h.split([';', '=']).next()).and_then(|d| d.trim_end().rsplit_once(' ')) {
            self.declare(c, name);
        }
        let mut first = String::new();
        let ((), code) = self.nested(|cx| match to {
            Given::Block { name, env } => {
                // What the row waited with before lay in the same place.
                let place = cx.callee(format!("{name}_frame"), name, &[name]);
                first = Self::block_start(&place, name, env.clone());
                cx.lend_to(&format!("(&{place})"), element);
            }
            Given::Value(f, ty, told) => {
                let Ty::Fn(of) = ty else { unreachable!("a function") };
                let to = cx.through(f, ty, told.clone());
                cx.awaited(to, &Signature::of_type(of), &[element.to_string()], Given::Plain(String::new()));
            }
            Given::Plain(_) => unreachable!("done above"),
        });
        format!("{{\n{first}\n{head}{{\n{code}}}\n}}\n")
    }

    /// The function behind a value of type `ty`.
    pub(super) fn through(&mut self, value: &str, ty: &Ty, told: String) -> Reached {
        let c = self.c(ty);
        match ty {
            Ty::Fn(f) if f.pointer => Reached::Value { c, code: value.into(), env: "0".into(), room: "0".into(), told },
            _ => Reached::Value { c, code: format!("{value}.code"), env: format!("{value}.env"), room: format!("{value}.room"), told },
        }
    }

    /// Whether what the checker knows of the function `e` says that its frame may come from the heap. What an open type
    /// stands for is the caller's to say, so there it is enough that anything in the program does.
    pub(super) fn told(&self, e: &Ex) -> String {
        let alloc = |needs: &[String]| needs.iter().any(|n| n == "alloc");
        e.origins().iter().any(|o| match (peel(&o.ty), &o.kind) {
            (_, ExKind::Closure { .. }) => false,
            // Only one that is named right in the call has room.
            (_, ExKind::FnName(_)) => !matches!(e.kind, ExKind::FnName(_)),
            (Ty::Fn(f), _) => f.needs.as_ref().map_or_else(|| !self.p.tests.is_empty() || self.p.fns.iter().any(|f| alloc(&f.sig.needs)), |n| f.pointer || alloc(n)),
            _ => false,
        }).to_string()
    }

    /// The first fields of a frame that is started like any function: parameters by their number, and the result.
    pub(super) fn call_head(&mut self, params: &[(Mode, Ty)], ret: &str, env: bool) -> String {
        let mut out = format!("int at; wave_deep depth;{}", if env { " void *env;" } else { "" });
        for (i, (mode, ty)) in params.iter().enumerate() {
            // Other pointers may lead to the same place while this one waits.
            let c = match ty {
                ty if *mode == Mode::Mut && ty.is("slice") => self.c(ty),
                ty => self.param_types(*mode, ty).remove(0).replace(" *restrict", " *"),
            };
            out.push_str(&format!(" {c} p{i};"));
        }
        out + &format!(" {ret} ret;")
    }

    /// The first fields of the frame of a block that is lent a `lent`.
    pub(super) fn block_head(lent: &str) -> String {
        format!("step (*run)(task *, void *); int at; wave_deep depth; bool stop; {lent} lent;")
    }

    /// Writes a function that waits, and its frame.
    pub(super) fn step(&mut self, s: Step, frame: Frame) {
        let name = s.name;
        let declared = std::mem::take(&mut self.declared);
        let done = moved(&s.code, &declared, s.fixed);
        let mut fields: String = done.saved.iter().map(|(c, name)| format!("  {c} {name};\n")).collect();
        if !frame.callees.is_empty() {
            let callees: String = frame.callees.iter().map(|(c, name)| format!(" {c} {name};")).collect();
            fields.push_str(&format!("  union {{{callees} }} callee;\n"));
        }
        self.define_frame(name, frame.holds, &s.before, &format!("\n  {}\n{fields}", s.head));
        self.heads.push_str(&format!("{}static step {name}(task *, void *);\nstatic const wave_code code${name} = {{{name}, sizeof({name}_frame)}};\n", s.inline));
        if let Root::Measured(_) = self.root {
            // Its size, and in how many states it can be: about to begin, or waiting at one of its places.
            self.heads.push_str(&format!("const uint64_t {name}{MEASURE}[2] = {{sizeof({name}_frame), {}}};\n", done.places.len() + 1));
        }
        let places: String = done.places.iter().map(|k| format!("case {k}: goto resume${k};\n")).collect();
        let places = if places.is_empty() { places } else { format!("switch (frame->at) {{\n{places}}}\n") };
        self.functions.push_str(&format!("{}static step {name}(task *t, void *frame_) {{\n{name}_frame *frame = frame_;\nstep s;\n{}{places}{}return {};\n}}\n", s.inline, s.top, done.code, s.ends));
        self.declared = declared;
    }

    /// Defines the frame of what is called `name`, and the room in which one is lent. Pointers to both may come before.
    pub(super) fn define_frame(&mut self, name: &str, holds: Vec<String>, before: &str, fields: &str) {
        self.forward.push_str(&format!("typedef struct {name}_frame {name}_frame;\ntypedef struct {name}_room {name}_room;\n"));
        self.frames.push((name.into(), holds, format!("{before}struct {name}_frame {{{fields}}};\nstruct {name}_room {{ wave_box box; {name}_frame frame; }};\n")));
    }

    /// Every frame, after those that are part of it. The checker keeps a frame from being part of itself.
    pub(super) fn all_frames(&self) -> String {
        fn add<'f>(all: &'f [(String, Vec<String>, String)], name: &str, done: &mut HashSet<&'f str>, out: &mut String) {
            let Some((name, holds, text)) = all.iter().find(|f| f.0 == name) else { return };
            if done.insert(name) {
                holds.iter().for_each(|h| add(all, h, done, out));
                out.push_str(text);
            }
        }
        let (mut done, mut out) = (HashSet::new(), String::new());
        self.frames.iter().for_each(|f| add(&self.frames, &f.0, &mut done, &mut out));
        out
    }
}

/// Whether a call gives nothing to look at.
pub(super) fn gives_nothing(sig: &Signature) -> bool {
    sig.err == Ty::Never && (sig.ret.is("unit") || sig.ret == Ty::Never)
}

// ---- what a pause leaves alone

/// Code whose variables are where they have to be.
struct Moved<'c> {
    code: String,
    /// The C type and the name of each field that they are in.
    saved: Vec<(&'c str, &'c str)>,
    /// The places to go on from that are left in the code.
    places: Vec<&'c str>,
}

/// A word of the C, outside of texts.
struct Word<'c> {
    text: &'c str,
    at: usize,
    /// Whether a pointer into it is made here.
    lent: bool,
}

impl Word<'_> {
    fn end(&self) -> usize {
        self.at + self.text.len()
    }
}

/// Every word that is no field of something, and every bracket and semicolon.
fn words(code: &str) -> (Vec<Word<'_>>, Vec<(usize, u8)>) {
    let b = code.as_bytes();
    let (mut words, mut marks, mut i) = (vec![], vec![], 0);
    let part = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$';
    while i < b.len() {
        let from = i;
        match b[i] {
            b'"' | b'\'' => {
                i += 1;
                while b[i] != b[from] {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
                i += 1;
            }
            b'/' if b.get(i + 1) == Some(&b'*') => i += code[i..].find("*/").unwrap() + 2,
            c if part(c) => {
                while i < b.len() && part(b[i]) {
                    i += 1;
                }
                let before = code[..from].trim_end_matches('(');
                let field = code[..from].ends_with('.') || code[..from].ends_with("->");
                if !field && !c.is_ascii_digit() {
                    words.push(Word { text: &code[from..i], at: from, lent: into(code, i, before.ends_with('&')) });
                }
            }
            c => {
                if b"(){};".contains(&c) {
                    marks.push((i, c));
                }
                i += 1;
            }
        }
    }
    (words, marks)
}

/// Whether what follows a variable up to `i` names a part of it that gets a pointer: one that is asked for with `&`, or an
/// array that is not indexed. A pointer or list in it leads elsewhere.
fn into(code: &str, mut i: usize, asked: bool) -> bool {
    let b = code.as_bytes();
    let mut last = "";
    loop {
        match b.get(i) {
            Some(b'.') => {
                let end = code[i + 1..].find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).map_or(code.len(), |n| i + 1 + n);
                last = &code[i + 1..end];
                i = end;
            }
            Some(b'[') if last == "at" => {
                let mut deep = 0;
                loop {
                    deep += match b[i] { b'[' => 1, b']' => -1, _ => 0 };
                    i += 1;
                    if deep == 0 {
                        break;
                    }
                }
                last = "";
            }
            Some(b'[') => return false,
            Some(b'-') if b[i + 1] == b'>' => return false,
            _ => return asked || last == "at",
        }
    }
}

/// The other bracket of the one at mark `i`, or that mark itself.
fn closed(marks: &[(usize, u8)], i: usize) -> usize {
    let mut deep = 0;
    let other = marks[i..].iter().position(|(_, c)| {
        deep += match c { b'(' | b'{' => 1, b')' | b'}' => -1, _ => 0 };
        deep <= 0
    });
    i + other.expect("the brackets agree")
}

/// Moves the variables that are needed after a pause into the frame, where `fixed` are already.
fn moved<'c>(code: &'c str, declared: &'c HashMap<String, String>, fixed: &[&str]) -> Moved<'c> {
    let (words, marks) = words(code);
    let places: Vec<(usize, &str)> = words.iter().filter(|w| code[w.end()..].starts_with(':')).filter_map(|w| Some((w.at, w.text.strip_prefix("resume$")?))).collect();
    // From where to where each loop goes, and where its head ends.
    let loops: Vec<(usize, usize, usize)> = words.iter().filter(|w| w.text == "for").map(|w| {
        let open = marks.partition_point(|m| m.0 < w.at);
        let mut head = closed(&marks, open);
        let body = code[marks[head].0 + 1..].trim_start();
        if body.starts_with("if ") {
            head = closed(&marks, head + 1);
        }
        (w.at, marks[head].0, marks[closed(&marks, head + 1)].0)
    }).collect();
    let scope_end = |at: usize| {
        let (mut deep, from) = (0, marks.partition_point(|m| m.0 < at));
        let close = marks[from..].iter().find(|(_, c)| {
            deep += match c { b'{' => 1, b'}' => -1, _ => 0 };
            deep < 0
        });
        close.map_or(code.len(), |m| m.0)
    };
    let mut uses: HashMap<&str, Vec<&Word>> = HashMap::new();
    let mut order: Vec<&str> = vec![];
    for w in words.iter().filter(|w| declared.contains_key(w.text)) {
        uses.entry(w.text).or_insert_with(|| {
            order.push(w.text);
            vec![]
        }).push(w);
    }
    let declares = |w: &Word| code[..w.at].strip_suffix(' ').is_some_and(|b| b.ends_with(declared[w.text].as_str()) && !b[..b.len() - declared[w.text].len()].ends_with(|c: char| c.is_ascii_alphanumeric() || "_$".contains(c)));
    // From where to where a variable is needed, if that is across a pause. What is written several times, such as a `defer`,
    // declares it several times.
    let needed = |all: &[&Word]| {
        let starts: Vec<usize> = (0..all.len()).filter(|i| *i == 0 || declares(all[*i])).collect();
        let ways = starts.iter().enumerate().map(|(k, first)| {
            let these = &all[*first..starts.get(k + 1).copied().unwrap_or(all.len())];
            let from = these[0].at;
            let mut to = these.last().unwrap().at;
            if these.iter().any(|w| w.lent) {
                to = to.max(scope_end(from));
            }
            // A loop comes back to what it uses from outside.
            for (start, _, end) in loops.iter().filter(|l| from < l.1) {
                if these.iter().any(|w| (*start..*end).contains(&w.at)) {
                    to = to.max(*end);
                }
            }
            (from, to)
        });
        let ways: Vec<(usize, usize)> = ways.collect();
        let crosses = ways.iter().any(|(from, to)| places.iter().any(|p| *from < p.0 && p.0 < *to));
        crosses.then(|| (ways[0].0, ways.iter().map(|w| w.1).max().unwrap()))
    };
    // Variables of one type share a field when the one is not needed any more before the other is there.
    let mut fields: Vec<(&str, &str, usize)> = vec![];
    let mut saved: HashMap<&str, &str> = fixed.iter().map(|f| (*f, *f)).collect();
    for name in order.into_iter().filter(|n| !fixed.contains(n)) {
        let Some((from, to)) = needed(&uses[name]) else { continue };
        let c = declared[name].as_str();
        let field = match fields.iter_mut().find(|f| f.0 == c && f.2 < from) {
            Some(free) => {
                free.2 = to;
                free.1
            }
            None => {
                fields.push((c, name, to));
                name
            }
        };
        saved.insert(name, field);
    }
    let mut out = String::new();
    let mut done = 0;
    for w in words.iter().filter(|w| saved.contains_key(w.text)) {
        let own = !fixed.contains(&w.text) && declares(w);
        out.push_str(&code[done..if own { w.at - declared[w.text].len() - 1 } else { w.at }]);
        done = w.end();
        if own && code[done..].starts_with(';') {
            continue;
        }
        out.push_str(&format!("frame->{}", saved[w.text]));
        if own && code[done..].starts_with(" = {") {
            out.push_str(&format!(" = ({}){{", declared[w.text]));
            done += 4;
        }
    }
    out.push_str(&code[done..]);
    Moved { code: out, saved: fields.into_iter().map(|f| (f.0, f.1)).collect(), places: places.iter().map(|p| p.1).collect() }
}
