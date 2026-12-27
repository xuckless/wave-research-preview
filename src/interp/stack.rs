//! Where every task keeps its locals and temporaries.

use super::Value;
use std::ops::{Index, IndexMut};

/// A slot's number names the task and the place on its stack, so that a task can refer to what another one owns.
const OWN: u32 = 32;

/// Whether the thread that asks has used most of its stack. Each of ours that interprets has `STACK`, and asks first where
/// little of it is used.
pub fn is_low() -> bool {
    #[inline(never)]
    fn here() -> usize {
        let local = 0u8;
        std::hint::black_box(&local) as *const u8 as usize
    }
    thread_local!(static FLOOR: usize = here() - crate::STACK / 8 * 7);
    FLOOR.with(|floor| here() < *floor)
}

#[derive(Default)]
pub struct Stack {
    /// The slots of the task that runs, and the number of the first of them.
    mine: Vec<Option<Value>>,
    first: usize,
    /// Those of the others, by task.
    others: Vec<Vec<Option<Value>>>,
}

impl Stack {
    pub fn new(mine: Vec<Option<Value>>) -> Stack {
        Stack { mine, ..Stack::default() }
    }

    /// The number that the next slot will have.
    pub fn len(&self) -> usize {
        self.first + self.mine.len()
    }

    pub fn push(&mut self, v: Option<Value>) {
        self.mine.push(v);
    }

    pub fn extend(&mut self, vs: impl IntoIterator<Item = Option<Value>>) {
        self.mine.extend(vs);
    }

    pub fn resize(&mut self, to: usize) {
        self.mine.resize(to - self.first, None);
    }

    /// What was made last goes first, which can be seen when it is the end of a channel.
    pub fn truncate(&mut self, to: usize) {
        while self.len() > to {
            self.mine.pop();
        }
    }

    /// Whose slot this is.
    pub fn task(slot: usize) -> usize {
        slot >> OWN
    }

    /// Whether the task that runs has this slot.
    pub fn owns(&self, slot: usize) -> bool {
        Stack::task(slot) == Stack::task(self.first)
    }

    // ---- several tasks

    /// Gives a new task its first slots, and says which number they start at.
    pub fn add(&mut self, task: usize, slots: Vec<Option<Value>>) -> usize {
        self.others.resize_with(task + 1, Vec::new);
        self.others[task] = slots;
        task << OWN
    }

    pub fn leave(&mut self, task: usize) {
        self.others[task] = std::mem::take(&mut self.mine);
    }

    pub fn come_to(&mut self, task: usize) {
        (self.mine, self.first) = (std::mem::take(&mut self.others[task]), task << OWN);
    }

    /// The slots of any task.
    pub fn of(&self, task: usize) -> &[Option<Value>] {
        if task == Stack::task(self.first) { &self.mine } else { &self.others[task] }
    }
}

impl Index<usize> for Stack {
    type Output = Option<Value>;

    fn index(&self, i: usize) -> &Option<Value> {
        self.mine.get(i.wrapping_sub(self.first)).unwrap_or_else(|| &self.of(Stack::task(i))[i & ((1 << OWN) - 1)])
    }
}

impl IndexMut<usize> for Stack {
    fn index_mut(&mut self, i: usize) -> &mut Option<Value> {
        let mine = i.wrapping_sub(self.first);
        if mine < self.mine.len() { &mut self.mine[mine] } else { &mut self.others[Stack::task(i)][i & ((1 << OWN) - 1)] }
    }
}
