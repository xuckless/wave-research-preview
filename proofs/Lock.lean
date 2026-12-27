/-
  Lock.lean: threads that share mutexes. What the rules of a `lock` block allow never has two holders of one mutex, never uses
  a value without holding it, never stands still because of mutexes, and never shows a value that a trap left half changed.

  A mutex is its number, which stands for its address. A block takes its mutexes one at a time, from the lowest number on, as
  `src/mutex.h` does, and its body uses them by their place in the block. A trap ends the thread and gives nothing back. That
  is less than the language does, where the rest of the isolate or of the program ends too, so what is shown to hold for those
  who go on holds all the more when they do not. Each thread and each mutex belongs to an isolate.

  Not in here: that the checker refuses what `ok` refuses, which of its references a program can put where (the hold rule,
  see Joined.lean), the value itself, channels and whatever else waits outside of a block, a body that runs for ever, what a
  call of C does, and the memory of the machine under the atomic word. For these there are the tests.
-/
namespace Lock

/-- What the body of a block does. A `Nat` here is the place of a mutex in the block: its reference. -/
inductive Op
  | work
  | read (r : Nat)
  | write (r : Nat)
  | keep (r : Nat)          -- puts a reference where it outlives the block
  | wait                    -- `await`, `yield`, printing: waits for somebody else
  | trap
  | leave                   -- `return`, `break` or `try` out of the block

/-- What a thread does outside of a block. -/
inductive Cmd
  | work
  | trap
  | useKept                 -- uses a reference that a block kept
  | lock (ms : List Nat) (body : List Op)

inductive Th
  | out (code : List Cmd)
  | taking (got need : List Nat) (body : List Op) (rest : List Cmd)
  | inn (held : List Nat) (body : List Op) (rest : List Cmd)
  | dead (held : List Nat)          -- it trapped with these

def Th.holds : Th → List Nat
  | .out _ => []
  | .taking got _ _ _ => got
  | .inn held _ _ => held
  | .dead held => held

structure S where
  th : Nat → Th
  owner : Nat → Option Nat
  torn : Nat → Bool                  -- changed by a block that has not been left
  kept : Nat → Option Nat            -- what a thread has kept of a block

def upd {α} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun k => if k = i then x else f k

/-- A block is left: everything it holds is free and whole. -/
def S.leave (s : S) (i : Nat) (held : List Nat) (rest : List Cmd) : S :=
  { s with th := upd s.th i (.out rest),
           owner := fun m => if m ∈ held then none else s.owner m,
           torn := fun m => if m ∈ held then false else s.torn m }

/-- One step of thread `i`. No step waits in the body of a block. -/
inductive Step (i : Nat) : S → S → Prop
  | work {s k} : s.th i = .out (.work :: k) → Step i s { s with th := upd s.th i (.out k) }
  | trapOut {s k} : s.th i = .out (.trap :: k) → Step i s { s with th := upd s.th i (.dead []) }
  | useKept {s k m} : s.th i = .out (.useKept :: k) → s.kept i = some m → Step i s { s with th := upd s.th i (.out k) }
  | begin {s ms b k} : s.th i = .out (.lock ms b :: k) → Step i s { s with th := upd s.th i (.taking [] ms b k) }
  | take {s got m need b k} : s.th i = .taking got (m :: need) b k → s.owner m = none →
      Step i s { s with th := upd s.th i (.taking (got ++ [m]) need b k), owner := upd s.owner m (some i) }
  | enter {s got b k} : s.th i = .taking got [] b k → Step i s { s with th := upd s.th i (.inn got b k) }
  | op {s h b k} : s.th i = .inn h (.work :: b) k → Step i s { s with th := upd s.th i (.inn h b k) }
  | read {s h r b k m} : s.th i = .inn h (.read r :: b) k → h[r]? = some m →
      Step i s { s with th := upd s.th i (.inn h b k) }
  | write {s h r b k m} : s.th i = .inn h (.write r :: b) k → h[r]? = some m →
      Step i s { s with th := upd s.th i (.inn h b k), torn := upd s.torn m true }
  | keep {s h r b k m} : s.th i = .inn h (.keep r :: b) k → h[r]? = some m →
      Step i s { s with th := upd s.th i (.inn h b k), kept := upd s.kept i (some m) }
  | trapIn {s h b k} : s.th i = .inn h (.trap :: b) k → Step i s { s with th := upd s.th i (.dead h) }
  | leave {s h b k} : s.th i = .inn h (.leave :: b) k → Step i s (s.leave i h k)
  | ends {s h k} : s.th i = .inn h [] k → Step i s (s.leave i h k)

/-- What the checker asks of the body of a block with `n` mutexes. -/
def okOp (n : Nat) : Op → Prop
  | .read r | .write r => r < n
  | .keep _ | .wait => False
  | .work | .trap | .leave => True

/-- Which isolate each thread and each mutex belongs to. A mutex never goes into one and never comes out. -/
structure World where
  thread : Nat → Nat
  mutex : Nat → Nat

/-- The order is that of the addresses, which the runtime makes: it sorts, and two that are the same run the `else`. -/
def okCmd (w : World) (i : Nat) : Cmd → Prop
  | .lock ms body => ms.Pairwise (· < ·) ∧ (∀ m ∈ ms, w.mutex m = w.thread i) ∧ ∀ o ∈ body, okOp ms.length o
  | .useKept => False
  | .work | .trap => True

def okTh (w : World) (i : Nat) : Th → Prop
  | .out code => ∀ c ∈ code, okCmd w i c
  | .taking got need body rest =>
      (got ++ need).Pairwise (· < ·) ∧ (∀ m ∈ got ++ need, w.mutex m = w.thread i) ∧
      (∀ o ∈ body, okOp (got ++ need).length o) ∧ ∀ c ∈ rest, okCmd w i c
  | .inn held body rest =>
      (∀ m ∈ held, w.mutex m = w.thread i) ∧ (∀ o ∈ body, okOp held.length o) ∧ ∀ c ∈ rest, okCmd w i c
  | .dead held => ∀ m ∈ held, w.mutex m = w.thread i

/-- A program that the rules accept, before it runs. -/
structure Start (w : World) (s : S) : Prop where
  code : ∀ i, ∃ code, s.th i = .out code ∧ ∀ c ∈ code, okCmd w i c
  free : ∀ m, s.owner m = none
  whole : ∀ m, s.torn m = false
  clean : ∀ i, s.kept i = none

inductive Reach (w : World) : S → Prop
  | start {s} : Start w s → Reach w s
  | step {s t i} : Reach w s → Step i s t → Reach w t

structure Inv (w : World) (s : S) : Prop where
  ok : ∀ i, okTh w i (s.th i)
  has : ∀ i m, m ∈ (s.th i).holds → s.owner m = some i
  of : ∀ i m, s.owner m = some i → m ∈ (s.th i).holds
  torn : ∀ m, s.torn m = true → s.owner m ≠ none
  clean : ∀ i, s.kept i = none

@[simp] theorem upd_same {α} (f : Nat → α) (i x) : upd f i x i = x := by simp [upd]
theorem upd_other {α} (f : Nat → α) {i k} (x) (h : k ≠ i) : upd f i x k = f k := by simp [upd, h]

theorem Inv.start {w s} (b : Start w s) : Inv w s := by
  refine ⟨fun i => ?_, fun i m h => ?_, fun i m h => ?_, fun m h => ?_, b.clean⟩
  · obtain ⟨code, e, ok⟩ := b.code i
    rw [e]; exact ok
  · obtain ⟨code, e, _⟩ := b.code i
    simp [e, Th.holds] at h
  · simp [b.free m] at h
  · simp [b.whole m] at h

/-- A step that leaves every mutex and every value alone, and what the thread holds. -/
theorem Inv.moved {w s} (v : Inv w s) (i : Nat) (t : Th) (ok : okTh w i t) (same : t.holds = (s.th i).holds) :
    Inv w { s with th := upd s.th i t } := by
  refine ⟨fun k => ?_, fun k m h => ?_, fun k m h => ?_, v.torn, v.clean⟩
  · by_cases e : k = i
    · subst e; simpa using ok
    · simpa [upd_other _ _ e] using v.ok k
  · by_cases e : k = i
    · subst e; simp [same] at h; exact v.has k m h
    · simp [upd_other _ _ e] at h; exact v.has k m h
  · by_cases e : k = i
    · subst e; simp [same]; exact v.of k m h
    · simp [upd_other _ _ e]; exact v.of k m h

theorem Inv.left {w s i h k} (v : Inv w s) (held : (s.th i).holds = h) (rest : ∀ c ∈ k, okCmd w i c) :
    Inv w (s.leave i h k) := by
  refine ⟨fun j => ?_, fun j m hm => ?_, fun j m hm => ?_, fun m hm => ?_, v.clean⟩
  · by_cases e : j = i
    · subst e; simpa [S.leave, okTh] using rest
    · simpa [S.leave, upd_other _ _ e] using v.ok j
  · by_cases e : j = i
    · subst e; simp [S.leave, Th.holds] at hm
    · simp [S.leave, upd_other _ _ e] at hm
      have own := v.has j m hm
      have : m ∉ h := fun inside => by
        have := v.has i m (held ▸ inside)
        rw [own] at this; exact e (Option.some.inj this)
      simp [S.leave, this, own]
  · simp only [S.leave] at hm
    split at hm
    · cases hm
    · rename_i out
      by_cases e : j = i
      · subst e; exact absurd (held ▸ v.of j m hm) out
      · simpa [S.leave, upd_other _ _ e] using v.of j m hm
  · simp only [S.leave] at hm ⊢
    split at hm
    · cases hm
    · rename_i out
      simpa [out] using v.torn m hm

theorem Inv.step {w s t i} (v : Inv w s) (st : Step i s t) : Inv w t := by
  have ok := v.ok i
  cases st with
  | work e =>
    rw [e] at ok
    exact v.moved i _ (fun c h => ok c (.tail _ h)) (by simp [e, Th.holds])
  | trapOut e => exact v.moved i _ (by simp [okTh]) (by simp [e, Th.holds])
  | useKept e k => rw [v.clean i] at k; cases k
  | begin e =>
    rw [e] at ok
    have this := ok _ (.head _)
    refine v.moved i _ ⟨by simpa using this.1, by simpa using this.2.1, by simpa using this.2.2, fun c h => ok c (.tail _ h)⟩ (by simp [e, Th.holds])
  | @take got m need b k e free =>
    rw [e] at ok
    refine ⟨fun j => ?_, fun j n h => ?_, fun j n h => ?_, fun n h => ?_, v.clean⟩
    · by_cases ej : j = i
      · subst ej; simpa [okTh, List.append_assoc] using ok
      · simpa [upd_other _ _ ej] using v.ok j
    · by_cases ej : j = i
      · subst ej
        simp [Th.holds] at h
        rcases h with h | h
        · have := v.has j n (by simpa [e, Th.holds] using h)
          have ne : n ≠ m := fun x => by subst x; rw [free] at this; cases this
          simpa [upd_other _ _ ne] using this
        · subst h; simp
      · simp [upd_other _ _ ej] at h
        have := v.has j n h
        have ne : n ≠ m := fun x => by subst x; rw [free] at this; cases this
        simpa [upd_other _ _ ne] using this
    · by_cases en : n = m
      · subst en
        simp at h; subst h; simp [Th.holds]
      · simp [upd_other _ _ en] at h
        have old := v.of j n h
        by_cases ej : j = i
        · subst ej
          simp [e, Th.holds] at old
          simp [Th.holds, old]
        · simpa [upd_other _ _ ej] using old
    · by_cases en : n = m
      · subst en; simp
      · simpa [upd_other _ _ en] using v.torn n h
  | enter e =>
    rw [e] at ok
    exact v.moved i _ ⟨by simpa using ok.2.1, by simpa using ok.2.2.1, ok.2.2.2⟩ (by simp [e, Th.holds])
  | op e =>
    rw [e] at ok
    exact v.moved i _ ⟨ok.1, fun o h => ok.2.1 o (.tail _ h), ok.2.2⟩ (by simp [e, Th.holds])
  | read e _ =>
    rw [e] at ok
    exact v.moved i _ ⟨ok.1, fun o h => ok.2.1 o (.tail _ h), ok.2.2⟩ (by simp [e, Th.holds])
  | @write h r b k m e at_ =>
    rw [e] at ok
    have next := v.moved i (.inn h b k) ⟨ok.1, fun o h => ok.2.1 o (.tail _ h), ok.2.2⟩ (by simp [e, Th.holds])
    refine ⟨next.ok, next.has, next.of, fun n hn => ?_, next.clean⟩
    by_cases en : n = m
    · subst en
      have : s.owner n = some i := v.has i n (by simpa [e, Th.holds] using List.mem_of_getElem? at_)
      simp [this]
    · simp [upd_other _ _ en] at hn; exact v.torn n hn
  | keep e _ =>
    rw [e] at ok
    exact (ok.2.1 _ (.head _)).elim
  | trapIn e =>
    rw [e] at ok
    exact v.moved i _ ok.1 (by simp [e, Th.holds])
  | leave e =>
    rw [e] at ok
    exact v.left (by simp [e, Th.holds]) ok.2.2
  | ends e =>
    rw [e] at ok
    exact v.left (by simp [e, Th.holds]) ok.2.2

theorem inv {w s} (r : Reach w s) : Inv w s := by
  induction r with
  | start b => exact .start b
  | step _ st ih => exact ih.step st

/-- Two never hold one mutex at once. -/
theorem exclusive {w s} (r : Reach w s) {i j m} (a : m ∈ (s.th i).holds) (b : m ∈ (s.th j).holds) : i = j := by
  have x := (inv r).has i m a
  rw [(inv r).has j m b] at x
  exact (Option.some.inj x).symm

/-- Whoever uses a reference holds what it refers to, and no thread has one outside of the block it came from. -/
theorem used_by_holder {w s} (r : Reach w s) (i : Nat) :
    s.kept i = none ∧ ∀ h o b k n, s.th i = .inn h (o :: b) k → (o = .read n ∨ o = .write n) →
      ∃ m, h[n]? = some m ∧ s.owner m = some i := by
  refine ⟨(inv r).clean i, fun h o b k n e use => ?_⟩
  have ok := (inv r).ok i
  rw [e] at ok
  have lt : n < h.length := by
    rcases use with u | u <;> subst u <;> exact ok.2.1 _ (.head _)
  refine ⟨h[n], List.getElem?_eq_getElem lt, (inv r).has i _ ?_⟩
  simp [e, Th.holds]

/-- A mutex that can be taken has a whole value: what a trap left half changed is never seen. -/
theorem whole {w s} (r : Reach w s) {m} (free : s.owner m = none) : s.torn m = false := by
  cases t : s.torn m with
  | false => rfl
  | true => exact absurd free ((inv r).torn m t)

/-- Who waits for a mutex that a trap left held belongs to the isolate that trapped, and ends with it. -/
theorem waits_for_its_own {w s} (r : Reach w s) {i j got m need b k held}
    (a : s.th i = .taking got (m :: need) b k) (d : s.th j = .dead held) (h : m ∈ held) : w.thread i = w.thread j := by
  have x := (inv r).ok i
  have y := (inv r).ok j
  rw [a] at x
  rw [d] at y
  rw [← x.2.1 m (by simp), ← y m h]

/-- The body of a block can always go on, so a holder never waits for anybody. -/
theorem holder_runs {w s} (r : Reach w s) {i h b k} (e : s.th i = .inn h b k) : ∃ t, Step i s t := by
  have ok := (inv r).ok i
  rw [e] at ok
  cases b with
  | nil => exact ⟨_, .ends e⟩
  | cons o b =>
    have this := ok.2.1 o (.head _)
    cases o with
    | work => exact ⟨_, .op e⟩
    | read n => exact ⟨_, .read e (List.getElem?_eq_getElem this)⟩
    | write n => exact ⟨_, .write e (List.getElem?_eq_getElem this)⟩
    | keep n => exact this.elim
    | wait => exact this.elim
    | trap => exact ⟨_, .trapIn e⟩
    | leave => exact ⟨_, .leave e⟩

/-- The only thread that cannot go on and has not ended: it waits for a mutex that somebody else holds. -/
theorem stuck_waits {w s} (r : Reach w s) {i} (no : ¬ ∃ t, Step i s t) :
    s.th i = .out [] ∨ (∃ h, s.th i = .dead h) ∨
    ∃ got m need b k j, s.th i = .taking got (m :: need) b k ∧ s.owner m = some j := by
  cases e : s.th i with
  | out code =>
    cases code with
    | nil => exact .inl rfl
    | cons c k =>
      have ok := (inv r).ok i
      rw [e] at ok
      cases c with
      | work => exact absurd ⟨_, .work e⟩ no
      | trap => exact absurd ⟨_, .trapOut e⟩ no
      | useKept => exact (ok _ (.head _)).elim
      | lock ms b => exact absurd ⟨_, .begin e⟩ no
  | dead h => exact .inr (.inl ⟨h, rfl⟩)
  | inn h b k => exact absurd (holder_runs r e) no
  | taking got need b k =>
    cases need with
    | nil => exact absurd ⟨_, .enter e⟩ no
    | cons m need =>
      cases o : s.owner m with
      | none => exact absurd ⟨_, .take e o⟩ no
      | some j => exact .inr (.inr ⟨got, m, need, b, k, j, rfl, o⟩)

/-- Mutexes cannot deadlock. While no thread has trapped, a thread that waits is never the end of it: among any number of
    threads that all stand still and wait, the holder of the highest one that is wanted could go on. `top` is that number. -/
theorem no_deadlock {w s} (r : Reach w s) (alive : ∀ i h, s.th i ≠ .dead h) (top : Nat)
    (bounded : ∀ i got m need b k, s.th i = .taking got (m :: need) b k → m ≤ top)
    {i} (unfinished : s.th i ≠ .out []) : ∃ j t, Step j s t := by
  refine Classical.byContradiction fun no => ?_
  have stuck : ∀ j, ¬ ∃ t, Step j s t := fun j ⟨t, st⟩ => no ⟨j, t, st⟩
  -- Who waits for a mutex leads to who waits for a higher one.
  have higher : ∀ j got m need b k, s.th j = .taking got (m :: need) b k →
      ∃ j' got' m' need' b' k', s.th j' = .taking got' (m' :: need') b' k' ∧ m < m' := by
    intro j got m need b k e
    rcases stuck_waits r (stuck j) with x | ⟨_, x⟩ | ⟨_, m1, _, _, _, o, x, held⟩
    · rw [e] at x; cases x
    · exact absurd x (alive _ _)
    rw [e] at x; cases x
    have has := (inv r).of o m held
    rcases stuck_waits r (stuck o) with y | ⟨_, y⟩ | ⟨got', m', need', b', k', _, y, _⟩
    · rw [y] at has; simp [Th.holds] at has
    · exact absurd y (alive _ _)
    have ok := (inv r).ok o
    rw [y] at ok has
    refine ⟨o, got', m', need', b', k', y, ?_⟩
    exact (List.pairwise_append.mp ok.1).2.2 m has m' (.head _)
  have none_waits : ∀ d j got m need b k, top - m = d → s.th j ≠ .taking got (m :: need) b k := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j got m need b k at_ e
      obtain ⟨j', got', m', need', b', k', e', lt⟩ := higher j got m need b k e
      have := bounded _ _ _ _ _ _ e'
      exact ih (top - m') (by omega) j' got' m' need' b' k' rfl e'
  rcases stuck_waits r (stuck i) with x | ⟨_, x⟩ | ⟨got, m, need, b, k, _, x, _⟩
  · exact unfinished x
  · exact alive _ _ x
  · exact none_waits _ i got m need b k rfl x

/- What goes wrong without the one order. -/

def crossed : S :=
  { th := fun i => .out (if i = 0 then [.lock [0, 1] []] else if i = 1 then [.lock [1, 0] []] else []),
    owner := fun _ => none, torn := fun _ => false, kept := fun _ => none }

theorem crossed_stuck (d : S) (a : d.th 0 = .taking [0] [1] [] []) (b : d.th 1 = .taking [1] [0] [] [])
    (c : ∀ i, i ≠ 0 → i ≠ 1 → d.th i = .out []) (x : d.owner 0 ≠ none) (y : d.owner 1 ≠ none) : ∀ i t, ¬ Step i d t := by
  intro i t st
  have at_ : d.th i = .taking [0] [1] [] [] ∨ d.th i = .taking [1] [0] [] [] ∨ d.th i = .out [] := by
    by_cases h : i = 0
    · subst h; exact .inl a
    by_cases k : i = 1
    · subst k; exact .inr (.inl b)
    · exact .inr (.inr (c i h k))
  cases st with
  | take e free =>
    rcases at_ with z | z | z <;> rw [z] at e <;> cases e
    · exact y free
    · exact x free
  | work e | trapOut e | useKept e _ | begin e | enter e | op e | read e _ | write e _ | keep e _ | trapIn e | leave e | ends e =>
    rcases at_ with z | z | z <;> rw [z] at e <;> cases e

/-- Two blocks that take the same two mutexes the other way round, as the rules never let them: after four steps both
    stand still for ever, and so does everything else. -/
theorem unordered_stuck :
    ∃ a b c d, Step 0 crossed a ∧ Step 1 a b ∧ Step 0 b c ∧ Step 1 c d ∧ (∀ i t, ¬ Step i d t) := by
  refine ⟨_, _, _, _, .begin (ms := [0, 1]) (b := []) (k := []) rfl,
    .begin (ms := [1, 0]) (b := []) (k := []) rfl,
    .take (got := []) (m := 0) (need := [1]) (b := []) (k := []) rfl rfl,
    .take (got := []) (m := 1) (need := [0]) (b := []) (k := []) rfl rfl, ?_⟩
  refine crossed_stuck _ rfl rfl (fun i x y => ?_) (by simp [upd]) (by simp [upd])
  simp [upd, crossed, x, y]

end Lock

#print axioms Lock.exclusive
#print axioms Lock.used_by_holder
#print axioms Lock.whole
#print axioms Lock.waits_for_its_own
#print axioms Lock.holder_runs
#print axioms Lock.no_deadlock
#print axioms Lock.unordered_stuck
