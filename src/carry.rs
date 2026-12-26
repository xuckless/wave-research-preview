//! A function that lacks an effect is one mistake, though everything that calls it lacks it next, and has to `await` what
//! can pause now. The advice shows all of that at once. No tool makes the change by itself, since effects are permissions.

use crate::ast::Span;
use crate::diag::{Class, Diag, Edit};
use crate::source::Source;
use std::sync::Arc;

/// An effect that a function lacks.
const LACKS: &str = "E0502";
/// What a caller is told once a function says that it needs more, and where one change mends it.
const FOLLOWS: &[&str] = &[LACKS, "E0701"];
/// More changes than this are no advice any more.
const MOST: usize = 64;

/// The first change that is offered for it. Without one only the owner of the program may decide.
fn offered(d: &Diag) -> Option<&[Edit]> {
    d.fixes.iter().find(|f| f.class != Class::Authority && !f.edits.is_empty()).map(|f| f.edits.as_slice())
}

/// Lets each of `diags` about a missing effect offer all that follows from it. `found` checks a program.
pub fn effects(source: &Arc<Source>, diags: &mut [Diag], found: impl Fn(Arc<Source>) -> Vec<Diag>) {
    let before = diags.to_vec();
    let mut done: Vec<(String, Vec<Edit>)> = Vec::new();
    for d in diags.iter_mut().filter(|d| d.code == LACKS && offered(d).is_some()) {
        if !done.iter().any(|(def, ..)| *def == d.def) {
            let (edits, tail) = carried(source, d, &before, &found);
            d.fixes[0].note += &tail;
            done.push((d.def.clone(), edits));
        }
        let (_, edits) = done.iter().find(|(def, _)| *def == d.def).unwrap();
        d.fixes[0].edits.clone_from(edits);
    }
}

/// The changes that give the function of `d` every effect that it lacks, and its callers too, and what to say of them.
fn carried(source: &Arc<Source>, d: &Diag, before: &[Diag], found: &impl Fn(Arc<Source>) -> Vec<Diag>) -> (Vec<Edit>, String) {
    let alike = |a: &Diag, b: &Diag| (a.code, &a.def, &a.message) == (b.code, &b.def, &b.message);
    let (mut now, mut next) = (source.clone(), Some(d.clone()));
    let mut left = before.to_vec();
    let (mut callers, mut owners): (Vec<String>, Vec<String>) = (vec![], vec![]);
    for _ in 0..MOST {
        let Some((cause, edits)) = next.as_ref().and_then(|n| Some((n, offered(n)?))) else { break };
        let changed = Arc::new(now.with(&now.applied(edits)));
        let mut old = before.to_vec();
        let mut new: Vec<Diag> = found(changed.clone()).into_iter().filter(|n| old.iter().position(|o| alike(o, n)).map(|i| old.swap_remove(i)).is_none_or(|o| o.def == d.def && o.code == LACKS)).collect();
        new.retain(|n| FOLLOWS.contains(&n.code));
        // What does not help once does not help again.
        let times = |of: &[Diag]| of.iter().filter(|n| alike(n, cause)).count();
        if times(&new) >= times(&left) {
            break;
        }
        now = changed;
        left.clone_from(&new);
        for n in new.iter().filter(|n| n.code == LACKS && n.def != d.def) {
            let list = if offered(n).is_some() { &mut callers } else { &mut owners };
            if !list.contains(&n.def) {
                list.push(n.def.clone());
            }
        }
        next = new.into_iter().find(|n| offered(n).is_some());
    }
    let names = |list: &[String]| list.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
    let mut tail = String::new();
    if !callers.is_empty() {
        tail += &format!(", and so for what calls it: {}", names(&callers));
    }
    if !owners.is_empty() {
        tail += &format!("; {} is public and needs it too, which is for its owner to allow", names(&owners));
    }
    (lines(&source.text, &now.text, d.at), tail)
}

/// The changes that make `new` of `old`, which has as many lines.
fn lines(old: &str, new: &str, at: Span) -> Vec<Edit> {
    let mut start = 0;
    old.split_inclusive('\n').zip(new.split_inclusive('\n')).filter_map(|(a, b)| {
        let from = start;
        start += a.len();
        let same = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
        let same = (0..=same).rev().find(|i| a.is_char_boundary(*i) && b.is_char_boundary(*i)).unwrap_or(0);
        let rest = a[same..].bytes().rev().zip(b[same..].bytes().rev()).take_while(|(x, y)| x == y).count();
        let rest = (0..=rest).rev().find(|i| a.is_char_boundary(a.len() - i) && b.is_char_boundary(b.len() - i)).unwrap_or(0);
        (a != b).then(|| Edit::Replace(Span { start: from + same, end: from + a.len() - rest, ..at }, b[same..b.len() - rest].into()))
    }).collect()
}
