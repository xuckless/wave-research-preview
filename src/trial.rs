//! Runs functions on made-up inputs: to try their contracts, to see what a broken body gets past, and to look for traps.

use crate::ast::{Mode, Span};
use crate::crew;
use crate::diag::Diag;
use crate::hir::*;
use crate::interp::inputs::{Outcome, Rng};
use crate::interp::{Files, Interp, Trap, Value};
use crate::mutants::{Mutant, mutants};
use crate::types::{Ty, World, covers};
use std::collections::HashMap;

/// How many inputs each function with a contract is tried on, and how long one may run.
const INPUTS: usize = 100;
const STEPS: u64 = 20_000;
/// How many of those inputs each changed body runs on.
const PER_MUTANT: usize = 24;
/// How many inputs `check --fuzz` tries on each function.
const FUZZED: usize = 5_000;

pub fn vacuity(w: &World, p: &Program) -> Vec<Diag> {
    let promising: Vec<usize> = (0..p.fns.len()).filter(|i| w.source.own(p.fns[*i].at) && pure(&p.fns[*i]) && p.fns[*i].clauses().next().is_some()).collect();
    crew::all(promising.len(), || None, |broken, i| try_clauses(w, p, promising[i], broken)).into_iter().flatten().collect()
}

/// Only what needs at most `alloc` gives the same answer for the same input.
fn pure(f: &Func) -> bool {
    f.sig.needs.iter().all(|n| covers("alloc", n))
}

/// The definition decides its own inputs, so nothing changes until it does.
fn seed(f: &Func) -> u64 {
    let clauses: Vec<&Ex> = f.clauses().collect();
    let text = format!("{:?}{clauses:?}{:?}", f.sig, f.body);
    crate::defs::number(&text)
}

fn remark(f: &Func, word: &'static str, at: Span, why: String) -> Diag {
    Diag { def: f.name.clone(), ..Diag::new(word, at, why) }
}

fn interp<'a>(w: &'a World, p: &'a Program) -> Interp<'a> {
    Interp::new(w, p, Files::Memory(HashMap::new()))
}

/// Makes up `n` inputs, and gives those that `f` returned from, with what went wrong if anything did.
fn tried(w: &World, p: &Program, f: &Func, n: usize, mut rng: Rng) -> (Vec<Vec<Value>>, Option<Diag>) {
    let untested = |why| Some(remark(f, "untested", f.clauses().next().map_or(f.at, |c| c.at), why));
    let unmade = |what: String| untested(format!("no input can be made for {what}, so this was never tried"));
    let (mut fine, mut trap) = (Vec::new(), None);
    if !pure(f) {
        return (fine, untested(format!("it needs {}, so only a `test` can run it", f.sig.needs.join(", "))));
    }
    let mut cx = interp(w, p);
    let Some(map) = cx.stand_ins(f) else { return (fine, unmade("a type parameter".into())) };
    let tys: Vec<Ty> = f.sig.params.iter().map(|p| p.2.with(&map)).collect();
    for _ in 0..n {
        let mut args = Vec::new();
        for (ty, p) in tys.iter().zip(&f.sig.params) {
            let Some(v) = cx.input(ty, &mut rng, 0) else { return (fine, unmade(format!("`{}: {ty}`", p.0))) };
            args.push(v);
        }
        match cx.trial(f, &args, STEPS) {
            Outcome::Refused => {}
            Outcome::Fine | Outcome::Exhausted => fine.push(args),
            Outcome::Trapped(_) if trap.is_some() => {}
            Outcome::Trapped(_) => {
                let t = cx.shrink(f, &tys, &mut args, STEPS).expect("it trapped before");
                let call = format!("{}({})", f.name, args.iter().map(|v| cx.written(v, f.at)).collect::<Vec<_>>().join(", "));
                trap = Some(trapped(w, f, call, &t));
            }
        }
    }
    if fine.is_empty() && trap.is_none() {
        trap = untested(format!("none of {n} inputs satisfies `requires`, so nothing was tried"));
    }
    (fine, trap)
}

fn trapped(w: &World, f: &Func, call: String, t: &Trap) -> Diag {
    let because = vec![(t.at, t.message.clone())];
    let message = format!("`{}` allows this call, and it traps: {call}", f.name);
    let mut fix = "fix the body, or say in `requires` what it cannot take".to_string();
    // What it should give is for the author to say: the value it gives now may be the bug.
    if f.sig.params.iter().all(|p| p.1 != Mode::Mut && literal(w, &p.2)) && w.meets(&f.sig.ret, "eq", &f.sig.generics) && !f.sig.ret.is("unit") {
        fix += &format!("; then add `example {call} == ?`");
    }
    let mut d = Diag { def: f.name.clone(), because, ..Diag::new("E0614", f.at, message) };
    d.hint(fix);
    d
}

/// Whether every value of the type can be written down in an `example`.
fn literal(w: &World, ty: &Ty) -> bool {
    let Ty::Named(name, args) = ty else { return false };
    let fields = w.fields(ty).unwrap_or_default().into_iter().map(|f| f.1);
    let parts: Vec<Ty> = fields.chain(w.variants(ty).into_iter().flat_map(|v| v.3)).collect();
    match name.as_str() {
        "slice" | "array" => literal(w, &args[0]),
        "string" | "str" | "bool" => true,
        _ => crate::types::is_number(ty) || (w.variants(ty).len() + parts.len() > 0 && parts.iter().all(|t| literal(w, t))),
    }
}

/// The clauses that come out false when function `i` runs on `inputs`. Each makes way for those after it.
fn notice(w: &World, p: &mut Program, i: usize, inputs: &[Vec<Value>]) -> Vec<Span> {
    let mut out = Vec::new();
    let mut from = 0;
    loop {
        // One interpreter for all inputs up to the next clause that goes: it takes longer to set up than most of them run.
        let mut cx = interp(w, p);
        let broken = inputs.iter().enumerate().skip(from).find_map(|(n, args)| {
            let Outcome::Trapped(t) = cx.trial(&p.fns[i], args, STEPS) else { return None };
            let at = p.fns[i].clauses().map(|c| c.at).find(|at| t.clause.is_some_and(|c| c.0 == *at))?;
            Some((n, at))
        });
        drop(cx);
        let Some((n, at)) = broken else { return out };
        let f = &mut p.fns[i];
        [&mut f.requires, &mut f.ensures, &mut f.audit_requires, &mut f.audit_ensures].into_iter().for_each(|cs| cs.retain(|c| c.at != at));
        out.push(at);
        from = n;
    }
}

/// `broken` is a copy of the program, made for the first function that needs one, and left as it was.
fn try_clauses(w: &World, p: &Program, i: usize, broken: &mut Option<Program>) -> Vec<Diag> {
    let f = &p.fns[i];
    let (mut inputs, wrong) = tried(w, p, f, INPUTS, Rng(seed(f)));
    if let Some(d) = wrong {
        return vec![d];
    }
    inputs.truncate(PER_MUTANT);
    let mut open: Vec<Span> = f.all_ensures().map(|c| c.at).collect();
    let broken = broken.get_or_insert_with(|| p.clone());
    for Mutant { func, .. } in mutants(w, f) {
        if open.is_empty() {
            break;
        }
        broken.fns[i] = func;
        let found = notice(w, broken, i, &inputs);
        open.retain(|at| !found.contains(at));
    }
    broken.fns[i] = f.clone();
    open.into_iter().map(|at| remark(f, "untested", at, "no small change to the body made this clause false".into())).collect()
}

/// `check --mutate`: which clauses and examples notice that a body was broken.
pub fn mutate(w: &World, p: &Program) -> Vec<Diag> {
    let promised: Vec<usize> = (0..p.fns.len()).filter(|i| w.source.own(p.fns[*i].at)).filter(|i| p.fns[*i].public || p.fns[*i].clauses().next().is_some() || !p.fns[*i].examples.is_empty()).collect();
    crew::all(promised.len(), || p.clone(), |broken, i| noticed(w, p, promised[i], broken)).into_iter().flatten().collect()
}

/// `broken` is a copy of the program, and left as it was.
fn noticed(w: &World, p: &Program, i: usize, broken: &mut Program) -> Vec<Diag> {
    let f = &p.fns[i];
    let (inputs, wrong) = tried(w, p, f, INPUTS, Rng(seed(f)));
    if let (true, true, Some(d)) = (inputs.is_empty(), f.examples.is_empty(), wrong) {
        return vec![d];
    }
    let mut found: Vec<(Span, usize)> = f.all_ensures().map(|c| (c.at, 0)).chain(f.examples.iter().map(|e| (e.at, 0))).collect();
    let (mut all, mut survived) = (0, Vec::new());
    for Mutant { at, what, func } in mutants(w, f) {
        broken.fns[i] = func;
        let wrong = |e: &Example| {
            let got = interp(w, broken).alone(f.locals.len(), "example", |cx| cx.example(&e.value));
            if e.traps { got.is_ok() } else { !matches!(got, Ok(Value::Bool(true))) }
        };
        let mut noticed: Vec<Span> = f.examples.iter().filter(|e| wrong(e)).map(|e| e.at).collect();
        noticed.extend(notice(w, broken, i, &inputs));
        all += 1;
        found.iter_mut().filter(|c| noticed.contains(&c.0)).for_each(|c| c.1 += 1);
        if noticed.is_empty() {
            survived.push(remark(f, "survived", at, format!("{what}, and no clause or example noticed")));
        }
    }
    broken.fns[i] = f.clone();
    if f.public && all > 0 && survived.len() == all {
        return vec![remark(f, "unspecified", f.at, format!("no clause or example notices any of {all} small changes to this public function"))];
    }
    found.into_iter().map(|(at, n)| remark(f, "notices", at, format!("{n} of {all} small changes to the body"))).chain(survived).collect()
}

/// `check --fuzz`: looks for a call that `requires` allows and that traps or breaks a promise.
pub fn fuzz(w: &World, p: &Program, chosen: u64) -> Vec<Diag> {
    let say = |mut d: Diag| {
        if d.refuses() {
            d.message += &format!(" (seed {chosen})");
        }
        d
    };
    let own: Vec<&Func> = p.fns.iter().filter(|f| w.source.own(f.at)).collect();
    crew::all(own.len(), || (), |(), i| tried(w, p, own[i], FUZZED, Rng(seed(own[i]) ^ chosen)).1.map(say)).into_iter().flatten().collect()
}
