/-
  Hook.lean: C may keep a callback forever and call it from any thread, at any time, with any id it was
  ever given. The state is still never touched after it is freed, never shared while someone changes
  it, and freed at most once per generation.

  The steps are the atomic steps of src/hook.h, for one slot, and each has its name there. Any number of
  threads take them in any order. `calls` lists the callbacks that are inside, with the generation of
  their id. `hook.state` is one of them too: the owner takes `enterW` and `leaveW` with the id it has.
  A slot that is retired, and a handler that is refused though it could go in, only take fewer steps.
  Not in here: how the list of free slots is kept, that a hook belongs to one type of state, and what
  the memory of the machine may reorder. For these there are tests/c/hooks.py and the sanitizers.
-/
namespace Hook

structure S where
  gen : Nat                       -- these four are the atomic word
  closed : Bool
  rd : Nat
  wr : Bool
  mem : Option Nat                -- the generation whose state is allocated
  calls : List (Nat × Bool)       -- callbacks inside; true = holds the state `mut`
  freeing : Nat                   -- threads about to free
  publishing : Nat                -- threads that have freed and will start the next generation
  avail : Bool                    -- on the free list
  opening : Bool                  -- state in place, not yet open

def start : S := ⟨0, true, 0, false, none, [], 0, 0, true, false⟩

/-- 1 if leaving or closing with these values makes this thread the one that frees. -/
def last (closed : Bool) (rd : Nat) (wr : Bool) : Nat := if closed = true ∧ rd = 0 ∧ wr = false then 1 else 0

inductive Step : S → S → Prop
  | init {s} : s.avail = true → Step s { s with avail := false, mem := some s.gen, opening := true }
  | opens {s} : s.opening = true → Step s { s with opening := false, closed := false }
  /- `g` is whatever id C holds; the word is all that is compared. -/
  | enterR {s} (g : Nat) : g = s.gen → s.closed = false → s.wr = false →
      Step s { s with rd := s.rd + 1, calls := (g, false) :: s.calls }
  | enterW {s} (g : Nat) : g = s.gen → s.closed = false → s.wr = false → s.rd = 0 →
      Step s { s with wr := true, calls := (g, true) :: s.calls }
  | leaveR {s g} : (g, false) ∈ s.calls → Step s { s with
      rd := s.rd - 1, calls := s.calls.erase (g, false), freeing := s.freeing + last s.closed (s.rd - 1) s.wr }
  | leaveW {s g} : (g, true) ∈ s.calls → Step s { s with
      wr := false, calls := s.calls.erase (g, true), freeing := s.freeing + last s.closed s.rd false }
  | close {s} : s.closed = false → Step s { s with closed := true, freeing := s.freeing + last true s.rd s.wr }
  | free {s} : 0 < s.freeing → Step s { s with freeing := s.freeing - 1, mem := none, publishing := s.publishing + 1 }
  | publish {s} : 0 < s.publishing → Step s { s with publishing := s.publishing - 1, gen := s.gen + 1, avail := true }

inductive Reach : S → Prop
  | start : Reach start
  | step {s t} : Reach s → Step s t → Reach t

/-- What must never happen. -/
structure Safe (s : S) : Prop where
  alive  : ∀ c ∈ s.calls, s.mem = some c.1                       -- a callback inside has its own state
  alone  : ∀ c ∈ s.calls, c.2 = true → s.calls = [c]             -- one that changes it is alone
  once   : 0 < s.freeing → s.freeing = 1 ∧ s.mem = some s.gen ∧ s.calls = []   -- no double free, none in use

def b2n (b : Bool) : Nat := if b then 1 else 0

structure Inv (s : S) : Prop where
  own  : ∀ c ∈ s.calls, c.1 = s.gen
  cnt  : s.calls.length = s.rd + b2n s.wr
  wr   : s.wr = true → s.rd = 0 ∧ s.calls = [(s.gen, true)]
  rd   : s.wr = false → ∀ c ∈ s.calls, c.2 = false
  /- Exactly one of: on the free list, opening, open or draining, freeing, publishing. -/
  one  : b2n s.avail + b2n s.opening + s.freeing + s.publishing
          + (if s.closed = false ∨ 0 < s.calls.length then 1 else 0) = 1
  shut : s.avail = true ∨ s.opening = true ∨ 0 < s.freeing ∨ 0 < s.publishing → s.closed = true
  mem  : s.avail = false → s.publishing = 0 → s.mem = some s.gen

theorem Inv.safe {s} (i : Inv s) : Safe s := by
  have o := i.one
  refine ⟨fun c hc => ?_, fun c hc h => ?_, fun h => ?_⟩
  · have l : 0 < s.calls.length := List.length_pos_of_mem hc
    rw [i.own c hc]
    refine i.mem ?_ ?_
    · rw [ite_eq_left (.inr l)] at o; cases a : s.avail
      · rfl
      · rw [a] at o; simp only [b2n, ite_true] at o; omega
    · rw [ite_eq_left (.inr l)] at o; omega
  · cases w : s.wr
    · have := i.rd w c hc; simp_all
    · have := (i.wr w).2; rw [this] at hc ⊢; simp at hc; rw [hc]
  · have z : ¬ (s.closed = false ∨ 0 < s.calls.length) := by
      intro q; rw [ite_eq_left q] at o; omega
    refine ⟨by omega, i.mem ?_ (by omega), ?_⟩
    · cases a : s.avail
      · rfl
      · rw [a] at o; simp only [b2n, ite_true] at o; omega
    · cases q : s.calls with
      | nil => rfl
      | cons => exact absurd (.inr (by simp [q])) z

theorem inv_start : Inv start := by constructor <;> simp [start, b2n]

theorem Inv.step {s t} (i : Inv s) (st : Step s t) : Inv t := by
  obtain ⟨own, cnt, wr, rd, one, shut, mem⟩ := i
  cases st with
  | init h => constructor <;> grind [b2n]
  | opens h => constructor <;> grind [b2n]
  | enterR g h1 h2 h3 => constructor <;> grind [b2n]
  | enterW g h1 h2 h3 h4 => constructor <;> grind [b2n, List.length_eq_zero_iff]
  | @leaveR g h =>
    have l := List.length_erase_of_mem h
    have p := List.length_pos_of_mem h
    have w : s.wr = false := by cases w : s.wr <;> grind
    have m : ∀ c ∈ s.calls.erase (g, false), c ∈ s.calls := fun c hc => List.mem_of_mem_erase hc
    constructor <;> grind [b2n, last]
  | @leaveW g h =>
    have w : s.wr = true := by cases w : s.wr <;> grind
    obtain ⟨r0, c1⟩ := wr w
    have e : s.calls.erase (g, true) = [] := by rw [c1] at h ⊢; simp at h; simp [h]
    constructor <;> grind [b2n, last]
  | close h =>
    have := List.length_eq_zero_iff (l := s.calls)
    constructor <;> grind [b2n, last]
  | free h => constructor <;> grind [b2n]
  | publish h => constructor <;> grind [b2n]

/-- Whatever C does with the ids it was given, and whenever the hook is closed. -/
theorem safe {s} (r : Reach s) : Safe s := by
  have : Inv s := by
    induction r with
    | start => exact inv_start
    | step _ st ih => exact ih.step st
  exact this.safe

/-- An id from an earlier generation is refused for ever: generations only grow. -/
theorem gen_mono {s t} (st : Step s t) : s.gen ≤ t.gen := by cases st <;> simp

/-- The model does something: a callback can be inside a hook that has been closed under it. -/
theorem draining : ∃ s, Reach s ∧ s.closed = true ∧ s.calls = [(0, true)] ∧ s.mem = some 0 :=
  ⟨_, .step (.step (.step (.step .start (.init rfl)) (.opens rfl)) (.enterW 0 rfl rfl rfl rfl)) (.close rfl), rfl, rfl, rfl⟩

/-- A number is never used again: once its state is freed, no step makes that generation the current one. -/
theorem never_again {s t} {g : Nat} (h : g < s.gen) (st : Step s t) : g < t.gen := Nat.lt_of_lt_of_le h (gen_mono st)

/-- All slots. An id names its slot, so each step is one of that slot, and the others stay as they are.
    In which order the program closes its hooks, and whether one handler calls into another, is not said. -/
inductive Steps : (Nat → S) → (Nat → S) → Prop
  | one {t : Nat → S} (i : Nat) {s} : Step (t i) s → Steps t (fun k => if k = i then s else t k)

inductive Reached : (Nat → S) → Prop
  | start : Reached (fun _ => start)
  | step {t u} : Reached t → Steps t u → Reached u

theorem safe_all {t} (r : Reached t) (i : Nat) : Safe (t i) := by
  have : ∀ i, Reach (t i) := by
    induction r with
    | start => exact fun _ => .start
    | step _ st ih =>
      cases st with
      | one j h =>
        intro k
        by_cases e : k = j
        · subst e; simpa using Reach.step (ih k) h
        · simpa [e] using ih k
  exact safe (this i)

end Hook
#print axioms Hook.safe
#print axioms Hook.safe_all
#print axioms Hook.draining
