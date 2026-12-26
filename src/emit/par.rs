//! `par for`: its body as a function of one item, the loop over a run of items that a thread takes, and the call of
//! `wave_par` that shares them out.

use super::*;

/// What a loop goes over, for the thread that has some of its items.
struct Over {
    /// The C type and value of what `over` points to.
    c: String,
    value: String,
    count: String,
    /// When there is no item with this number.
    gap: Option<String>,
    /// The C type and value of an item that is made on the way.
    piece: Option<(String, String)>,
    /// The parts of the item.
    places: Vec<String>,
}

/// The `await par for` whose tasks are being written, when several threads do its items.
pub(super) struct Shared {
    /// The variables that hold how many items there are, and the number of the next one.
    count: String,
    next: String,
    /// The `wave_across`, and the body that it is in. Set once its tasks are.
    pub(super) loop_of: Option<(String, usize)>,
}

impl<'a> Emit<'a> {
    /// The tasks of an `await par for`: a function that starts some of them, on this thread or another. The frame of each
    /// begins with a copy of what `value` holds.
    pub(super) fn share_out(&mut self, name: &str, across: &str, nursery: &str, value: &str, at: &str) {
        let env = format!("struct {name}_env");
        let frame = format!("{name}_frame");
        let body = format!("while (hands--) {{\n{frame} *{name}_here = wave_spawn(t, n, {name}, {at});\n{name}_here->at = 0; {name}_here->env = *(const {env} *)env;\n}}\n");
        self.function(name, &format!("static void {name}_hire(task *t, nursery *n, const void *env, int hands)"), &body);
        let here = self.room("shared", &env);
        // It is defined with the frame of the task.
        self.part_of_home(name);
        self.line(format!("{here} = {value};"));
        let Shared { count, next, .. } = self.shared.as_ref().expect("its loop is being written");
        self.line(format!("wave_share_out(t, &{across}, &{nursery}, {name}_hire, &{here}, sizeof({frame}), &{next}.f_value, {count}, {at});"));
    }

    pub(super) fn par(&mut self, seq: &'a Ex, item: &'a Ex) {
        let ExKind::Closure { captures, params, body, .. } = &item.kind else { unreachable!("the checker made one") };
        let Ty::Fn(f) = self.real(&item.ty) else { unreachable!("a closure is a function") };
        let mutable = f.params.iter().any(|p| p.0 == Mode::Mut);
        let Some(over) = self.over(params, seq, mutable, ["over", "i", "piece"]) else { return };
        if self.state.dead {
            return;
        }
        let (name, sig) = (self.part_name("item"), Signature { waits: false, ..Signature::of_type(&f) });
        let ret = self.out_type(&sig);
        let ret = self.c(&ret);
        let (list, code, Body { captures: used, .. }) = self.within(&sig, captures, params, body, true, |_| {});
        let env = self.env(&name, used);
        let first = env.as_ref().map_or("(void)env_;\n", |e| &e.1);
        self.function(&name, &format!("static inline {ret} {name}(void *env_, {}{list})", self.context()), &format!("{first}{ret} ret;\n{code}return ret;\n"));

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
        let context = self.passed("depth");
        let start = format!("int64_t depth = WAVE_ON_THIS(loop->depth);\n{}", if self.p.tasks { "task *t = loop->task; (void)t;\n" } else { "" });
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
        let mut find = over.gap.map_or(String::new(), |g| format!("if ({g}) continue;\n"));
        find.extend(over.piece.map(|(c, v)| format!("{c} piece = {v};\n")));
        let mark = self.marked(mark(seq.at));
        let from = format!("{} over = *({} *)loop->over;\n", over.c, over.c);
        self.function(
            &name,
            &format!("static void {name}_run(wave_items *loop, int64_t i, int64_t to)"),
            &format!("{start}{mine}{from}{mark} for (; i < to; i++) {{\n{}{round}\n{mark}\n}}\n", find),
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

    /// The nursery of an `await par for`, and what its tasks share.
    pub(super) fn await_par(&mut self, seq: &'a Ex, over: &'a [usize], next: usize, run: &'a Ex) {
        let scope = self.scopes.len() - 1;
        let values = if let ExKind::Range(a, b) = &seq.kind {
            let ty = self.real(&a.ty);
            vec![self.value(a, &ty, How::Own), self.value(b, &ty, How::Own)]
        } else {
            let ty = peel(&self.real(&seq.ty)).clone();
            vec![self.value(seq, &ty, self.bound(over[0]))]
        };
        if self.state.dead {
            return;
        }
        over.iter().zip(values).for_each(|(i, v)| self.bind(*i, &v, scope));
        let c = self.c(&self.local_type(next));
        self.bind(next, &format!("({c}){{0}}"), scope);
        let outer = self.shared.take();
        if self.across {
            // How many items there are decides how many threads and tasks take part.
            let (_, binds, seq, _) = St::shared(run);
            let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
            let (name, count) = (self.name("over"), self.name("count"));
            let Some(over) = self.over(binds, seq, mutable, [&name, "", ""]) else { return };
            let declared = self.declare("int64_t", &count);
            self.line(format!("{declared};"));
            self.braces("", format!("{} {name} = {}; (void){name};\n{count} = {};\n", over.c, over.value, over.count));
            self.shared = Some(Shared { count, next: self.local(next), loop_of: None });
        }
        self.value(run, &unit(), How::Own);
        self.shared = outer;
    }

    /// A loop over the items whose numbers it draws from the counter `next`. None begins once the loop is cancelled.
    pub(super) fn turns(&mut self, binds: &'a [usize], seq: &'a Ex, body: &'a Block, next: &'a Ex) {
        let ExKind::Local(next) = next.kind else { unreachable!("the checker made it") };
        let mutable = binds.iter().any(|b| self.locals[*b].origin == Origin::Ref { mutable: true });
        let (name, i, piece, count) = (self.name("over"), self.name("i"), self.name("piece"), self.name("count"));
        let Some(over) = self.over(binds, seq, mutable, [&name, &i, &piece]) else { return };
        let next = self.local(next);
        for (c, name, value) in [(over.c.as_str(), &name, over.value), ("int64_t", &count, over.count), ("int64_t", &i, "0".into())] {
            let declared = self.declare(c, name);
            self.line(format!("{declared} = {value};"));
        }
        let ((), code) = self.nested(|cx| cx.scoped(Kind::Block, |cx| {
            if let Some((c, value)) = &over.piece {
                let declared = cx.declare(c, &piece);
                cx.line(format!("{declared} = {value};"));
            }
            for (b, place) in binds.iter().zip(&over.places) {
                let ty = cx.local_type(*b);
                let pointer = matches!(cx.bound(*b), How::Lend(mutable) if cx.by_pointer(&ty, mutable));
                cx.bind(*b, &if pointer { format!("&{place}") } else { place.clone() }, cx.scopes.len() - 1);
            }
            cx.round(body, LOOP);
        }));
        let gap = over.gap.map_or(String::new(), |g| format!("if ({g}) continue;\n"));
        let draw = format!("if (t->scope->cancelled || ({i} = __atomic_fetch_add(&{next}.f_value, 1, __ATOMIC_SEQ_CST)) >= {count}) break;\n");
        self.looped(self.marked(mark(seq.at)), "for (;;) ", format!("{draw}{gap}{code}"));
        if let Some((name, owner)) = self.shared.as_ref().and_then(|s| s.loop_of.clone()) {
            let l = self.reach(self.bodies.len() - 1, owner, &name, "wave_across");
            self.line(format!("wave_none_left(t, &{l});"));
        }
    }

    /// `o`, `i` and `piece` are the names of what it goes over, of the number and of the item.
    fn over(&mut self, binds: &[usize], seq: &'a Ex, mutable: bool, [o, i, piece]: [&str; 3]) -> Option<Over> {
        if let ExKind::Range(a, b) = &seq.kind {
            let ty = self.real(&a.ty);
            let (a, b) = (self.value(a, &ty, How::Own), self.value(b, &ty, How::Own));
            let c = self.c(&ty);
            // More than an `int64_t` can count will never all have run.
            let count = format!("({a} < {b} ? (int64_t)WAVE_LEAST((big){b} - {a}, INT64_MAX) : 0)");
            return Some(Over { value: a, count, gap: None, piece: None, places: vec![format!("(({c})({o} + ({c}){i}))")], c });
        }
        let ty = peel(&self.real(&seq.ty)).clone();
        let Ty::Named(kind, args) = &ty else { return None };
        let how = How::Lend(mutable);
        let list = Ty::of("slice", args[0].clone());
        let mut over = match kind.as_str() {
            "vec" | "slice" | "array" | "buf" => {
                let value = self.value(seq, &list, how);
                Over { c: self.c(&list), value, count: format!("{o}.len"), gap: None, piece: None, places: vec![format!("{o}.data[{i}]")] }
            }
            "items" => {
                let (value, c) = (self.value(seq, &ty, how), self.c(&args[0]));
                let made = format!("({c}){{{o}.left.data + {i} * {o}.size, WAVE_LEAST({o}.size, {o}.left.len - {i} * {o}.size)}}");
                Over { c: self.c(&ty), value, count: format!("(({o}.left.len - 1) / {o}.size + ({o}.left.len > 0))"), gap: None, piece: Some((c, made)), places: vec![piece.into()] }
            }
            "map" => {
                let value = self.value(seq, &ty, how);
                let carried = self.carried(&ty, how);
                let places = vec![format!("{o}->data[{i}].key"), format!("{o}->data[{i}].value")];
                Over { c: self.c(&carried), value, count: format!("{o}->len"), gap: Some(format!("!{o}->data[{i}].live")), piece: None, places }
            }
            _ => unreachable!("the checker allows no other"),
        };
        if place_of(binds, seq).is_some() {
            over.places.insert(0, i.into());
        }
        Some(over)
    }
}
