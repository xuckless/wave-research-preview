//! Which functions get to C that a package answers for. No signature says so, since `ffi` ends at the public functions of such
//! a package. So this finds it by the calls, and marks it in the signatures as the checker sees them.
//!
//! A marked function may be called like any other. But its type says `ffi`, so it goes nowhere as a value where `ffi` is not
//! allowed, and neither a `par for`, an isolate nor anything that is computed while checking takes it unseen.

use crate::diag::Diag;
use crate::facts;
use crate::hir::{Func, Program};
use crate::settings::Vouched;
use crate::types::{THREADS, VOUCHED, World, covers};
use std::sync::Arc;

/// Marks every function of `p` that gets to such C and does not say `ffi`. What comes back is wrong. Whether any was marked
/// says whether the bodies have to be checked again.
pub fn mark(w: &mut World, p: &Program) -> (bool, Vec<Diag>) {
    let source = w.source.clone();
    let packages = &source.project.packages;
    if packages.iter().all(|k| k.vouched() == Vouched::No) {
        return (false, vec![]);
    }
    let home = |f: &Func| &packages[source.part(f.at).expect("a function is in a file").package];
    let (mut diags, mut marks) = (Vec::new(), Vec::new());
    for f in p.fns.iter().filter(|f| !f.sig.needs.iter().any(|n| covers(n, "ffi"))) {
        let ways = facts::ways_to_c(w, p, f);
        let Some(first) = ways.iter().min_by_key(|way| home(way.last().unwrap()).vouched()) else { continue };
        let path: Vec<String> = first.iter().map(|f| f.name.clone()).collect();
        let (c, own) = (home(first.last().unwrap()), home(f));
        // Whoever only calls such a function learns of it there.
        if c.vouched() == Vouched::No && own.vouched() != Vouched::No {
            let mut d = Diag::new("E0502", f.at, format!("this gets to C of {} without saying `ffi`: {}", if c.name.is_empty() { "the program".into() } else { format!("`{}`", c.name) }, path.join(" -> ")));
            d.def = f.name.clone();
            d.hint(format!("`{}` answers only for its own C, so say `ffi` here", own.name));
            diags.push(d);
        }
        marks.push(((f.module.clone(), f.name.clone()), if c.vouched() == Vouched::Threads { THREADS } else { VOUCHED }, path));
        // What an interface allows is all that somebody knows who calls it by that.
        let allows = f.module.split_once(" for ").and_then(|(interface, _)| w.interfaces.get(interface)?.iter().find(|s| s.name == f.name));
        if allows.is_some_and(|s| !s.needs.iter().any(|n| covers(n, "ffi"))) {
            let path = &marks.last().unwrap().2;
            let mut d = Diag::new("E0503", f.at, format!("`{}` gets to C, which `{}` does not allow: {}", f.name, f.module.split(" for ").next().unwrap(), path.join(" -> ")));
            d.def = f.name.clone();
            d.hint("let the interface say `ffi` for it; that costs only whoever does not know which type it has");
            diags.push(d);
        }
    }
    let any = !marks.is_empty();
    for (key, mark, path) in marks {
        if let Some(sig) = w.fns.get_mut(&key) {
            Arc::make_mut(sig).needs.push(mark.into());
        }
        w.reach.insert(key, path);
    }
    (any, diags)
}
