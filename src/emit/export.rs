//! What C calls in a library: for each export a function with the types and the name that C knows, which looks at what it was
//! given, makes room for tasks where any are needed, and calls the function behind it.

use super::*;
use crate::export::{self, Passes, c_name, free_of, passes};
use crate::facts::{self, Uses};

/// What C gives to a function: the parameters that it sees, what is checked of them, and what the function behind gets.
#[derive(Default)]
pub(super) struct FromC {
    pub list: Vec<String>,
    pub checks: String,
    pub args: Vec<String>,
}

impl<'a> Emit<'a> {
    /// All that is seen from outside of the library `library`.
    pub(super) fn exports(&mut self, library: &str) -> String {
        let p = self.p;
        let mut out = String::new();
        for f in export::exports(p) {
            out.push_str(&self.export(f, library));
        }
        for ty in self.w.objects.clone() {
            let drop = self.drop_of(&Ty::of("box", ty.clone()), "p");
            let c = self.c(&Ty::of("box", ty.clone()));
            out.push_str(&self.visible("void", &format!("{c} p"), &free_of(self.w, library, &ty), &drop));
        }
        let hook = "void (*hook)(const wave_trapped *)";
        out.push_str(&self.visible("void", hook, &c_name(library, export::ON_TRAP), "atomic_store(&wave_on_trap, hook);"));
        out + &self.visible("void", "void", &c_name(library, export::TELL_CRASHES), &format!("{TELL}\nwave_tell_crashes();"))
    }

    /// A function that C sees as `called`. In here it has another name, since the runtime may use that one. It stays on the stack
    /// for as long as anything of the library runs, by which a crash in here is known.
    fn visible(&mut self, ret: &str, params: &str, called: &str, body: &str) -> String {
        let name = self.name("export");
        format!("__attribute__((visibility(\"default\"), disable_tail_calls)) WAVE_CODE(WAVE_BEGINS) {ret} {name}({params}) C_NAME({});\n{ret} {name}({params}) {{\n{body}\n}}\n", quoted(called))
    }

    fn export(&mut self, f: &'a Func, library: &str) -> String {
        let (name, sig) = self.instance(f, &[], &[], false, false);
        let uses = facts::uses(self.w, self.p, f);
        let how: Vec<Passes> = sig.params.iter().map(|(mode, ty)| passes(self.w, &self.w.objects, *mode, ty).expect("the checker looked at it")).collect();
        let FromC { mut list, mut checks, args } = self.from_c(f, &sig, &how, 0);
        let fails = sig.err != Ty::Never;
        let gives = if sig.ret.is("unit") { "void".into() } else { self.c(&sig.ret) };
        if fails && gives != "void" {
            list.push(format!("{gives} *out"));
            checks += &self.insist(f, "!out", "a null pointer for its result");
        }

        let depth = if uses.contains(&Uses::Stack) { "wave_depth_here()" } else { "0" };
        let tasks = uses.contains(&Uses::Tasks);
        let (open, close) = match (self.p.tasks, tasks) {
            (true, true) => self.playing(),
            (true, false) => ("task *t = NULL; ", ""),
            (false, _) => ("", ""),
        };
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        let nothing = !fails && gives == "void";
        let run = if sig.waits {
            Self::driven(&name, depth, &args) + &if nothing { String::new() } else { format!("{ret} ret = frame.ret; ") }
        } else {
            let args: String = args.iter().map(|a| format!(", {a}")).collect();
            format!("{}{name}({}{args}); ", if nothing { String::new() } else { format!("{ret} ret = ") }, self.passed(depth))
        };
        let end = match (fails, gives.as_str()) {
            (true, given) => {
                let done = if given == "void" { "" } else { "*out = ret.ok;\n" };
                // Zero is for success.
                format!("if (ret.failed) return (int32_t){} + 1;\n{done}return 0;", self.tag(&sig.err, "ret.err"))
            }
            (false, "void") => String::new(),
            (false, _) => "return ret;".into(),
        };
        let list = if list.is_empty() { "void".into() } else { list.join(", ") };
        self.visible(if fails { "int32_t" } else { &gives }, &list, &c_name(library, &f.name), &format!("{checks}{open}{run}{close}\n{end}"))
    }

    /// A check of what C gave to `f`.
    fn insist(&self, f: &Func, wrong: &str, why: &str) -> String {
        format!("if (UNLIKELY({wrong})) wave_trap({}, \"%s\", {});\n", self.at(f.at), quoted(&format!("`{}` was called from outside with {why}", f.name)))
    }

    /// How C gives the parameters of `f` from place `first` on.
    pub(super) fn from_c(&mut self, f: &Func, sig: &Signature, how: &[Passes], first: usize) -> FromC {
        let FromC { mut list, mut checks, mut args } = FromC::default();
        for (i, (((mode, ty), (own, ..)), how)) in sig.params.iter().zip(&f.sig.params).skip(first).zip(how).enumerate() {
            let p = format!("p{i}");
            let read = if *mode == Mode::Read { "const " } else { "" };
            match how {
                Passes::Number => {
                    list.push(format!("{} {p}", self.c(ty)));
                    args.push(p);
                }
                Passes::Pointer => {
                    let Ty::Named(name, of) = ty else { unreachable!("a pointer") };
                    if name == "option" {
                        list.push(format!("{} {p}", self.c(&of[0])));
                        args.push(format!("(({}){{.as.v1._0 = {p}}})", self.c(ty)));
                        continue;
                    }
                    list.push(format!("{} {p}", self.c(ty)));
                    checks += &self.insist(f, &format!("!{p}"), &format!("a null pointer for `{own}`"));
                    args.push(p);
                }
                Passes::List => {
                    let Ty::Named(_, of) = ty else { unreachable!("a slice") };
                    let elem = self.c(&of[0]);
                    list.push(format!("{read}{elem} *{p}, int64_t {p}_len"));
                    checks += &self.insist(f, &format!("{p}_len < 0"), &format!("a negative length for `{own}`"));
                    checks += &self.insist(f, &format!("{p}_len > WAVE_MOST(sizeof *{p})"), &format!("a length for `{own}` that no list has"));
                    checks += &self.insist(f, &format!("!{p} && {p}_len"), &format!("a null pointer for `{own}`"));
                    // Nothing in here is ever null.
                    checks += &format!("if (!{p}) {p} = (void *)wave_nowhere;\n");
                    args.push(if *mode == Mode::Mut && !sig.waits { format!("{p}, {p}_len") } else { format!("({}){{({elem} *){p}, {p}_len}}", self.c(ty)) });
                }
                Passes::Struct | Passes::Object | Passes::Back => {
                    let c = if *mode == Mode::Move { self.c(ty) } else { format!("{read}{} *", self.c(ty)) };
                    list.push(format!("{c} {p}"));
                    checks += &self.insist(f, &format!("!{p}"), &format!("a null pointer for `{own}`"));
                    let copied = *mode == Mode::Read && !self.by_pointer(ty, false);
                    args.push(if copied { format!("*{p}") } else { p });
                }
            }
        }
        FromC { list, checks, args }
    }
}
