//! Tries contracts on made-up inputs. What was never tried, or never came out false, is reported as untested.

use crate::ast::Span;
use crate::diag::Diag;
use crate::hir::*;
use crate::interp::inputs::{Outcome, Rng};
use crate::interp::{Files, Interp, Trap, Value};
use crate::mutants::mutants;
use crate::types::{Ty, World, covers};
use std::collections::HashMap;

/// How many inputs each function with a contract is tried on, and how long one may run.
const INPUTS: usize = 100;
const STEPS: u64 = 20_000;
/// How many of those inputs each changed body runs on.
const PER_MUTANT: usize = 24;

pub fn vacuity(w: &World, p: &Program) -> Vec<Diag> {
    p.fns.iter().filter(|f| pure(f) && !(f.requires.is_empty() && f.ensures.is_empty())).flat_map(|f| try_clauses(w, p, f)).collect()
}

/// Only what needs at most `alloc` gives the same answer for the same input.
fn pure(f: &Func) -> bool {
    f.sig.needs.iter().all(|n| covers("alloc", n))
}

/// The definition decides its own inputs, so nothing changes until it does.
fn seed(f: &Func) -> u64 {
    let text = format!("{:?}{:?}{:?}{:?}", f.sig, f.requires, f.ensures, f.body);
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

fn interp<'a>(w: &'a World, p: &'a Program) -> Interp<'a> {
    Interp::new(w, p, Files::Memory(HashMap::new()))
}

/// The types to make inputs of, or the parameter that none can be made for.
fn types(cx: &Interp, f: &Func) -> Result<Vec<Ty>, String> {
    let Some(map) = cx.stand_ins(f) else { return Err("a type parameter".into()) };
    Ok(f.sig.params.iter().map(|p| p.2.with(&map)).collect())
}

fn one(cx: &mut Interp, f: &Func, tys: &[Ty], rng: &mut Rng) -> Result<Vec<Value>, String> {
    tys.iter().zip(&f.sig.params).map(|(ty, p)| cx.input(ty, rng, 0).ok_or_else(|| format!("`{}: {ty}`", p.0))).collect()
}

fn written(cx: &Interp, f: &Func, args: &[Value]) -> String {
    format!("{}({})", f.name, args.iter().map(|v| cx.written(v)).collect::<Vec<_>>().join(", "))
}

fn trapped(f: &Func, call: String, t: &Trap) -> Diag {
    let because = vec![(t.at, t.message.clone())];
    let message = format!("`{}` allows this call, and it traps: {call}", f.name);
    Diag { def: f.name.clone(), because, fix: Some("fix the body, or say in `requires` what it cannot take".into()), ..Diag::new("E0614", f.at, message) }
}

fn try_clauses(w: &World, p: &Program, f: &Func) -> Vec<Diag> {
    let untested = |at: Span, why: String| Diag { def: f.name.clone(), ..Diag::new("untested", at, why) };
    let first = f.requires.iter().chain(&f.ensures).next().unwrap().at;
    let mut cx = interp(w, p);
    let mut rng = Rng(seed(f));
    let mut allowed = Vec::new();
    let tys = match types(&cx, f) {
        Ok(tys) => tys,
        Err(what) => return vec![untested(first, format!("no input can be made for {what}, so these clauses were never tried"))],
    };
    for _ in 0..INPUTS {
        let mut args = match one(&mut cx, f, &tys, &mut rng) {
            Ok(args) => args,
            Err(what) => return vec![untested(first, format!("no input can be made for {what}, so these clauses were never tried"))],
        };
        match cx.trial(f, &args, STEPS) {
            Outcome::Refused => {}
            Outcome::Fine | Outcome::Exhausted => allowed.push(args),
            Outcome::Trapped(_) => {
                let t = cx.shrink(f, &tys, &mut args, STEPS).expect("it trapped before");
                return vec![trapped(f, written(&cx, f, &args), &t)];
            }
        }
    }
    if allowed.is_empty() {
        return vec![untested(first, format!("none of {INPUTS} inputs satisfies `requires`, so nothing was tried"))];
    }
    allowed.truncate(PER_MUTANT);
    let mut open: Vec<&Ex> = f.ensures.iter().collect();
    for m in mutants(w, f) {
        let mut cx = interp(w, p);
        for args in &allowed {
            if let Outcome::Trapped(t) = cx.trial(&m.func, args, STEPS) {
                open.retain(|c| !t.broke(c));
            }
        }
        if open.is_empty() {
            break;
        }
    }
    open.iter().map(|c| untested(c.at, "no small change to the body made this clause false".into())).collect()
}
