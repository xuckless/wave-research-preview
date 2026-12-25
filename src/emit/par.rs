//! `par for`: its body as a function of one item, the loop over a run of items that a thread takes, and the call of
//! `wave_par` that shares them out.

use super::*;

/// What a loop goes over, for the thread that has some of its items.
struct Over {
    /// The C type and value of what `over` points to.
    c: String,
    value: String,
    count: String,
    /// Said at the start of each round, to find the item with number `i`.
    find: String,
    /// The parts of the item.
    places: Vec<String>,
}

impl<'a> Emit<'a> {
    pub(super) fn par(&mut self, seq: &'a Ex, item: &'a Ex) {
        let ExKind::Closure { captures, params, body, .. } = &item.kind else { unreachable!("the checker made one") };
        let Ty::Fn(f) = self.real(&item.ty) else { unreachable!("a closure is a function") };
        let mutable = f.params.iter().any(|p| p.0 == Mode::Mut);
        let Some(over) = self.over(seq, mutable) else { return };
        if self.state.dead {
            return;
        }
        let (name, sig) = (self.name("item"), Signature { waits: false, ..Signature::of_type(&f) });
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        let (list, code, Body { captures: used, .. }) = self.within(&sig, captures, params, body, true, |_| {});
        let env = self.env(&name, used);
        let first = env.as_ref().map_or("(void)env_;\n", |e| &e.1);
        self.function(&format!("static inline {ret} {name}(void *env_, {}{list})", self.context()), &format!("{first}{ret} ret;\n{code}return ret;\n"));

        let mut given = String::new();
        for ((mode, ty), place) in f.params.iter().zip(&over.places) {
            given.push_str(", ");
            given.push_str(&match self.param_types(*mode, ty).len() {
                2 => format!("{place}.data, {place}.len"),
                _ if self.by_pointer(ty, *mode == Mode::Mut) => format!("&{place}"),
                _ => place.clone(),
            });
        }
        let (mine, own) = match &env {
            Some((c, ..)) => (format!("{c} mine = *({c} *)loop->env; // its own, so that C sees that no item changes it\n"), "&mine"),
            None => (String::new(), "0"),
        };
        let context = self.passed("loop->depth");
        let start = if self.p.tasks { "task *t = loop->task; (void)t;\n" } else { "" };
        let call = format!("{name}({own}, {context}{given});");
        let round = if sig.err == Ty::Never { call } else {
            let error = self.c(&sig.err);
            let drop = |cx: &mut Self, v: &str| cx.drop_of(&sig.err, v);
            let (old, new) = (drop(self, &format!("(*({error} *)loop->error)")), drop(self, "ret.err"));
            format!(
                "if (loop->failed < i) return;\n{ret} ret = {call}\nif (UNLIKELY(ret.failed)) {{\n\
                 if (wave_failed_first(loop, i)) {{\nif (loop->failed != NONE_FAILED) {{ {old} }}\n*({error} *)loop->error = ret.err;\nloop->failed = i;\n}} else {{ {new} }}\n\
                 wave_failed_done();\nreturn;\n}}"
            )
        };
        let mark = mark(seq.at);
        let from = format!("{} over = *({} *)loop->over;\n", over.c, over.c);
        self.function(
            &format!("static void {name}_run(wave_items *loop, int64_t i, int64_t to)"),
            &format!("{start}{mine}{from}{mark} for (; i < to; i++) {{\n{}{round}\n{mark}\n}}\n", over.find),
        );

        let (loop_, error) = (self.name("loop"), self.name("error"));
        let mut before = format!("{} {name}_over = {};\n", over.c, over.value);
        let count = over.count.replace("over.", &format!("{name}_over.")).replace("over->", &format!("{name}_over->"));
        let mut fields = format!(".run = {name}_run, .count = {count}, .over = &{name}_over, .depth = {}, .failed = NONE_FAILED", self.bodies.last().unwrap().depth);
        if let Some((c, _, value)) = &env {
            before.push_str(&format!("{c} {name}_here = {value};\n"));
            fields.push_str(&format!(", .env = &{name}_here"));
        }
        if self.p.tasks {
            fields.push_str(", .task = t");
        }
        let failed = self.name("failed");
        if sig.err != Ty::Never {
            let c = self.c(&sig.err);
            let (error, failed) = (self.declare(&c, &error), self.declare("bool", &failed));
            self.line(format!("{error}; {failed};"));
            fields.push_str(&format!(", .error = &{error}", error = error.rsplit(' ').next().unwrap()));
        }
        let after = if sig.err == Ty::Never { String::new() } else { format!("{failed} = {loop_}.failed != NONE_FAILED;\n") };
        self.braces("", format!("{before}wave_items {loop_} = {{{fields}}};\nwave_par(&{loop_});\n{after}"));
        if sig.err != Ty::Never {
            let before = self.state.clone();
            let ((), code) = self.nested(|cx| cx.fail_with(&error, &sig.err));
            self.state = before;
            self.line(format!("if (UNLIKELY({failed})) {{\n{code}}}"));
        }
    }

    fn over(&mut self, seq: &'a Ex, mutable: bool) -> Option<Over> {
        if let ExKind::Range(a, b) = &seq.kind {
            let ty = self.real(&a.ty);
            let (a, b) = (self.value(a, &ty, How::Own), self.value(b, &ty, How::Own));
            let c = self.c(&ty);
            // More than an `int64_t` can count will never all have run.
            let count = format!("({a} < {b} ? (int64_t)WAVE_LEAST((big){b} - {a}, INT64_MAX) : 0)");
            return Some(Over { value: a, count, find: String::new(), places: vec![format!("(({c})(over + ({c})i))")], c });
        }
        let ty = peel(&self.real(&seq.ty)).clone();
        let Ty::Named(kind, args) = &ty else { return None };
        let how = How::Lend(mutable);
        let list = Ty::of("slice", args[0].clone());
        Some(match kind.as_str() {
            "vec" | "slice" | "array" | "buf" => {
                let value = self.value(seq, &list, how);
                Over { c: self.c(&list), value, count: "over.len".into(), find: String::new(), places: vec!["over.data[i]".into()] }
            }
            "items" => {
                let (value, piece) = (self.value(seq, &ty, how), self.c(&args[0]));
                let find = format!("{piece} piece = {{over.left.data + i * over.size, WAVE_LEAST(over.size, over.left.len - i * over.size)}};\n");
                Over { c: self.c(&ty), value, count: "((over.left.len - 1) / over.size + (over.left.len > 0))".into(), find, places: vec!["piece".into()] }
            }
            "map" => {
                let value = self.value(seq, &ty, how);
                let carried = self.carried(&ty, how);
                Over { c: self.c(&carried), value, count: "over->len".into(), find: "if (!over->data[i].live) continue;\n".into(), places: vec!["over->data[i].key".into(), "over->data[i].value".into()] }
            }
            _ => unreachable!("the checker allows no other"),
        })
    }
}
