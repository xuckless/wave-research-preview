//! What C calls back: for each `extern fn` without `pub` a function with the types that C knows, which finds the state or the
//! context behind the number that C hands it, and calls the function behind it. `hook.h` has what a number leads to.

use super::export::FromC;
use super::*;
use crate::callback;
use crate::facts::{self, Uses};

impl<'a> Emit<'a> {
    /// The C function for the callback `name`, as a value of type `want`. `context` says that C hands back a number for its
    /// first parameter, which the call that takes the function lends.
    pub(super) fn callback(&mut self, name: &str, want: &Ty, context: bool) -> String {
        let f = self.fns[&apart(name)];
        let key = format!("called back {name} {context}");
        if !self.instances.contains_key(&key) {
            let thunk = known("called_back", &key);
            self.instances.insert(key.clone(), thunk.clone());
            self.writing(&thunk, Some(f.at), |cx| cx.thunk(&thunk, f, context));
        }
        let c = self.c(want);
        format!("(({c}){})", self.instances[&key])
    }

    /// Two types behind numbers are never taken for each other, whatever C does with the numbers.
    pub(super) fn kind(&mut self, ty: &Ty) -> usize {
        let ty = format!("{ty:?}");
        self.kinds.iter().position(|k| *k == ty).unwrap_or_else(|| {
            self.kinds.push(ty);
            self.kinds.len() - 1
        })
    }

    fn thunk(&mut self, thunk: &str, f: &'a Func, context: bool) {
        let (clause, bare) = (std::mem::take(&mut self.clause), std::mem::take(&mut self.bare));
        let (name, sig) = self.instance(f, &[], &[], false, false);
        (self.clause, self.bare) = (clause, bare);
        let behind = usize::from(context || f.sig.kind == FnKind::Handler);
        let how: Vec<_> = sig.params[behind..].iter().map(|(mode, ty)| callback::given(self.w, *mode, ty).expect("the checker looked at it")).collect();
        let FromC { mut list, checks, mut args } = self.from_c(f, &sig, &how, behind, "wave_trap");
        let gives = if sig.ret.is("unit") { "void".into() } else { self.c(&sig.ret) };
        let (mut before, mut after) = (String::new(), String::new());
        if behind > 0 {
            list.insert(0, "void *id".into());
            let (mode, ty) = sig.params[0].clone();
            let (kind, c) = (self.kind(&ty), self.c(&ty));
            let state = if mode == Mode::Mut || self.by_pointer(&ty, false) { "state" } else { "*state" };
            let (at, how) = (self.at(f.at), if mode == Mode::Mut { "ALONE" } else { "TOGETHER" });
            before = match &f.fallback {
                Some(e) => format!("wave_hook *hook = wave_handler_enter(id, {kind}, {how}, {at});\nif (UNLIKELY(!hook)) return {};\n", self.beforehand(e, &sig.ret)),
                None => format!("wave_hook *hook = wave_lent_enter(id, {kind}, {at});\n"),
            };
            before.push_str(&format!("{c} *state = hook->state;\n"));
            after = format!("wave_hook_leave(hook, (uint64_t)id, {how});\n");
            args.insert(0, state.into());
        }
        let depth = if facts::uses(self.w, self.p, f).contains(&Uses::Stack) { "wave_depth_here()" } else { "0" };
        let t = if self.p.tasks { "task *t = NULL; (void)t;\n" } else { "" };
        let args: String = args.iter().map(|a| format!(", {a}")).collect();
        let (ret, back) = if gives == "void" { (String::new(), "") } else { (format!("{gives} ret = "), "return ret;\n") };
        let run = format!("{ret}{name}({}{args});\n", self.passed(depth));
        let tested = if matches!(self.root, Root::Tests) { format!("wave_called_in_test({});\n", self.at(f.at)) } else { String::new() };
        // Without anything to drop and any need it leaves nothing behind on a thread of C.
        let over = if behind == 0 && f.sig.needs.is_empty() { "" } else { "wave_thread_over();\n" };
        let list = if list.is_empty() { "void".into() } else { list.join(", ") };
        // C may have other names for the types, by which a sanitizer in it would tell this function from the one it expects. It stays
        // on the stack while Wave runs, by which a crash in there is known.
        self.function(thunk, &format!("static __attribute__((no_sanitize(\"function\"), disable_tail_calls)) WAVE_CODE(WAVE_BACK) {gives} {thunk}({list})"), &format!("{tested}{}{before}{checks}{t}{run}{over}{after}{back}", self.alone()));
    }

    /// What C gets without the handler, which is known now.
    fn beforehand(&mut self, e: &'a Ex, ty: &Ty) -> String {
        if ty.is("unit") {
            return String::new();
        }
        let known = Interp::new(self.w, self.p, Files::Memory(HashMap::new())).alone(0, "else", |cx| cx.example(e)).ok().expect("`check` computed it before");
        self.data_of(&known, ty).expect("a number")
    }
}
