//! The items of a `par for`, one at a time. In order they run on the stack of whoever has the loop. A seed gives the loop
//! several hands, which take runs of neighbours, and changes from one to another between items and at each atomic. So it can
//! do whatever cores can do that see one order of all atomics, as they do.

use super::*;

/// The most neighbours that a hand takes at once.
const RUN: usize = 8;

pub(super) struct Loop {
    at: Span,
    next: i128,
    count: i128,
    /// What an item is given.
    item: Rc<dyn Fn(i128) -> Vec<Value>>,
    body: Value,
    /// The first item that failed, by its place, and what with. All before it still run, so it is the same in any order.
    failed: Option<(i128, Value)>,
    /// How many there are besides the one whose loop it is.
    pub(super) hands: usize,
}

impl Interp<'_> {
    pub(super) fn par(&mut self, seq: &Ex, item: &Ex) -> Run<()> {
        let (count, given): (i128, Rc<dyn Fn(i128) -> Vec<Value>>) = if seq.ty.is("range") {
            let Value::Range(a, b, k) = self.eval(seq)? else { unreachable!("a range") };
            ((b - a).max(0), Rc::new(move |i| vec![Value::Int(a + i, k)]))
        } else {
            let ExKind::Closure { params, .. } = &item.kind else { unreachable!("the checker made one") };
            let all = self.placed(params, seq)?;
            (all.len() as i128, Rc::new(move |i| all[i as usize].clone()))
        };
        self.begin_items();
        let l = self.tasks.loops.len();
        let body = Value::Closure(self.base, item, vec![]);
        self.tasks.loops.push(Loop { at: seq.at, next: 0, count, item: given, body, failed: None, hands: 0 });
        if count > 1 && self.has_hands() {
            for _ in 0..self.some_hands() {
                self.tasks.loops[l].hands += 1;
                self.hire(l);
            }
        }
        self.work_on(l)?;
        while self.tasks.loops[l].hands > 0 {
            self.any_hand()?;
        }
        self.end_items();
        let done = &mut self.tasks.loops[l];
        done.item = Rc::new(|_| vec![]);
        match done.failed.take() {
            Some((_, error)) => Err(Leave::Fail(error)),
            None => Ok(()),
        }
    }

    /// What each item of a loop over `seq` binds, with its place in front where that has a name.
    fn placed(&mut self, binds: &[usize], seq: &Ex) -> Run<Vec<Vec<Value>>> {
        let mut all = self.elements(seq)?;
        if place_of(binds, seq).is_some() {
            all.iter_mut().zip(0..).for_each(|(item, i)| item.insert(0, library::whole(i)));
        }
        Ok(all)
    }

    /// Does items of loop `l` until none is left to begin.
    pub(super) fn work_on(&mut self, l: usize) -> Run<()> {
        loop {
            self.any_hand()?;
            let run = self.tasks.some_of(RUN) as i128;
            let all = &mut self.tasks.loops[l];
            if all.next >= all.count || all.failed.is_some() {
                return Ok(());
            }
            let first = all.next;
            all.next += run;
            for i in first..all.next.min(all.count) {
                let all = &self.tasks.loops[l];
                if all.failed.as_ref().is_some_and(|f| f.0 < i) {
                    break;
                }
                let (at, body, given) = (all.at, all.body.clone(), (all.item)(i));
                self.spend(1, at)?;
                let mark = self.slots.len();
                let out = self.apply(&body, given)?;
                self.slots.truncate(mark);
                let failed = &mut self.tasks.loops[l].failed;
                if let (Err(error), true) = (out, failed.as_ref().is_none_or(|f| f.0 > i)) {
                    *failed = Some((i, error));
                }
                self.between()?;
            }
        }
    }

    /// `await par for`: what its tasks share, and the nursery that runs them.
    pub(super) fn await_par(&mut self, seq: &Ex, over: &[usize], next: usize, run: &Ex) -> Run<()> {
        let ends = if seq.ty.is("range") {
            let Value::Range(a, b, k) = self.eval(seq)? else { unreachable!("a range") };
            vec![Value::Int(a, k), Value::Int(b, k)]
        } else {
            vec![Value::Ref(self.lent(seq)?)]
        };
        for (i, v) in over.iter().zip(ends) {
            self.slots[self.base + i] = Some(v);
        }
        self.atomics.push(library::whole(0));
        self.slots[self.base + next] = Some(Value::Atomic(self.atomics.len() - 1));
        self.eval(run).map(drop)
    }

    /// The loop of one of those tasks. It begins no item once the loop is cancelled.
    pub(super) fn turns(&mut self, binds: &[usize], seq: &Ex, body: &Block, next: &Ex) -> Run<()> {
        let Value::Atomic(next) = self.eval(next)? else { unreachable!("the counter") };
        let (count, given): (i128, Box<dyn Fn(i128) -> Vec<Value>>) = if let ExKind::Range(..) = &seq.kind {
            let Value::Range(a, b, k) = self.eval(seq)? else { unreachable!("a range") };
            (b - a, Box::new(move |i| vec![Value::Int(a + i, k)]))
        } else {
            let all = self.placed(binds, seq)?;
            (all.len() as i128, Box::new(move |i| all[i as usize].clone()))
        };
        let mark = self.slots.len();
        while !self.tasks.is_cancelled(self.tasks.me) {
            let Value::Int(i, _) = &mut self.atomics[next] else { unreachable!("a counter") };
            let mine = *i;
            *i += 1;
            if mine >= count {
                break;
            }
            self.spend(1, seq.at)?;
            for (b, v) in binds.iter().zip(given(mine)) {
                self.slots[self.base + b] = Some(v);
            }
            self.round(body)?;
            self.slots.truncate(mark);
        }
        Ok(())
    }
}
