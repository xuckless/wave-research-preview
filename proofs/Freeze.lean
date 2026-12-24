/-
  Freeze.lean: soundness of the freeze rule with suspension and spawned tasks.

  A name denotes a reference (location, stamp). Writing through a reference kills every
  YOUNGER reference to the same location (what a reallocation does to interior pointers).
  Freeing kills all of them. Using a killed reference is a fault.
  Tasks interleave at every single step, which over-approximates both lowerings
  (state machines that switch at `await`, and threads that switch anywhere).

  Permissions on names: 0 none, 1 read, 2 mut, 3 own.
-/
namespace Freeze

abbrev Name := Nat
abbrev Ctx  := Name → Nat
abbrev Ref  := Nat × Nat          -- (location, stamp)
abbrev Env  := Name → Ref

def upd {α} (f : Name → α) (x : Name) (v : α) : Name → α := fun n => if n = x then v else f n

@[simp] theorem upd_same {α} (f : Name → α) (x v) : upd f x v x = v := by simp [upd]
theorem upd_ne {α} (f : Name → α) {x n} (v) (h : n ≠ x) : upd f x v n = f n := by simp [upd, h]

inductive Cmd where
  | done
  | read   (x : Name) (k : Cmd)
  | write  (x : Name) (k : Cmd)
  | free   (x : Name) (k : Cmd)                       -- a drop, or the end of a move
  | new    (x : Name) (k : Cmd)
  | await  (k : Cmd)                                  -- a suspension point
  | borrow (m : Nat) (r x : Name) (b k : Cmd)         -- with [mut] r = x { b }; k
  | alias  (m : Nat) (r x : Name) (k : Cmd)           -- an UNSCOPED reference (old `next`)
  | par    (a b k : Cmd)                              -- spawn a; b; join; k
  | star   (a k : Cmd)                                -- spawn a, any number of times; join; k
  | choice (a b : Cmd)
  | loop   (b k : Cmd)

/-- What the owner may still do while it is borrowed with mode `m`. -/
def frozen (m p : Nat) : Nat := if m = 2 then 0 else min p 1

/-- The static rules. `alias` has no rule: unscoped references are rejected. -/
inductive Ok : Ctx → Cmd → Prop where
  | done   {G} : Ok G .done
  | read   {G x k} : 1 ≤ G x → Ok G k → Ok G (.read x k)
  | write  {G x k} : 2 ≤ G x → Ok G k → Ok G (.write x k)
  | free   {G x k} : 3 ≤ G x → Ok (upd G x 0) k → Ok G (.free x k)
  | new    {G x k} : Ok (upd G x 3) k → Ok G (.new x k)
  | await  {G k} : Ok G k → Ok G (.await k)
  | borrow {G Gb Gk m r x b k} :
      (m = 1 ∨ m = 2) → m ≤ G x → r ≠ x →
      (∀ n, Gb n ≤ upd (upd G x (frozen m (G x))) r m n) →
      (∀ n, Gk n ≤ G n) → (∀ n, n ≠ r → 3 ≤ Gb n → Gk n = 0) →
      Ok Gb b → Ok Gk k → Ok G (.borrow m r x b k)
  | par    {G Ga Gb Gk a b k} :
      (∀ n, Ga n ≤ G n) → (∀ n, Gb n ≤ G n) → (∀ n, Gk n ≤ G n) →
      (∀ n, 2 ≤ Ga n → Gb n = 0) → (∀ n, 2 ≤ Gb n → Ga n = 0) →
      (∀ n, 3 ≤ Ga n → Gk n = 0) → (∀ n, 3 ≤ Gb n → Gk n = 0) →
      Ok Ga a → Ok Gb b → Ok Gk k → Ok G (.par a b k)
  | star   {G Ga a k} :
      (∀ n, Ga n ≤ G n) → (∀ n, Ga n ≤ 1) → Ok Ga a → Ok G k → Ok G (.star a k)
  | choice {G a b} : Ok G a → Ok G b → Ok G (.choice a b)
  | loop   {G Gb b k} :
      (∀ n, Gb n ≤ G n) → (∀ n, Gb n ≤ 2) → Ok Gb b → Ok G k → Ok G (.loop b k)

/-- Running code. `join p E k`: `p` runs while the frame `(E, k)` is paused beneath it. -/
inductive Proc where
  | run  (E : Env) (c : Cmd)
  | join (p : Proc) (E : Env) (k : Cmd)
  | par  (p q : Proc)

structure Heap where
  next  : Nat
  valid : Nat → Nat → Prop

def Heap.write (H : Heap) (r : Ref) : Heap :=
  ⟨H.next, fun l t => H.valid l t ∧ (l = r.1 → t ≤ r.2)⟩
def Heap.free (H : Heap) (r : Ref) : Heap := ⟨H.next, fun l t => H.valid l t ∧ l ≠ r.1⟩
/-- A new reference to location `l`; its stamp is younger than every existing one. -/
def Heap.mk' (H : Heap) (l : Nat) : Heap :=
  ⟨H.next + 1, fun l' t => H.valid l' t ∨ (l' = l ∧ t = H.next)⟩

inductive Step : Heap → Proc → Heap → Proc → Prop where
  | read   {H E x k} : Step H (.run E (.read x k)) H (.run E k)
  | write  {H E x k} : Step H (.run E (.write x k)) (H.write (E x)) (.run E k)
  | free   {H E x k} : Step H (.run E (.free x k)) (H.free (E x)) (.run E k)
  | new    {H E x k} : Step H (.run E (.new x k)) (H.mk' H.next)
                         (.run (upd E x (H.next, H.next)) k)
  | await  {H E k} : Step H (.run E (.await k)) H (.run E k)
  | borrow {H E m r x b k} : Step H (.run E (.borrow m r x b k)) (H.mk' (E x).1)
                         (.join (.run (upd E r ((E x).1, H.next)) b) E k)
  | alias  {H E m r x k} : Step H (.run E (.alias m r x k)) (H.mk' (E x).1)
                         (.run (upd E r ((E x).1, H.next)) k)
  | par    {H E a b k} : Step H (.run E (.par a b k)) H (.join (.par (.run E a) (.run E b)) E k)
  | star0  {H E a k} : Step H (.run E (.star a k)) H (.run E k)
  | starS  {H E a k} : Step H (.run E (.star a k)) H
                         (.join (.par (.run E a) (.run E (.star a .done))) E k)
  | left   {H E a b} : Step H (.run E (.choice a b)) H (.run E a)
  | right  {H E a b} : Step H (.run E (.choice a b)) H (.run E b)
  | loop0  {H E b k} : Step H (.run E (.loop b k)) H (.run E k)
  | loopS  {H E b k} : Step H (.run E (.loop b k)) H (.join (.run E b) E (.loop b k))
  | inJoin {H H' p p' E k} : Step H p H' p' → Step H (.join p E k) H' (.join p' E k)
  | joinD  {H E' E k} : Step H (.join (.run E' .done) E k) H (.run E k)
  | parL   {H H' p p' q} : Step H p H' p' → Step H (.par p q) H' (.par p' q)
  | parR   {H H' p q q'} : Step H q H' q' → Step H (.par p q) H' (.par p q')
  | parD   {H E E'} : Step H (.par (.run E .done) (.run E' .done)) H (.run E .done)

inductive Steps : Heap → Proc → Heap → Proc → Prop where
  | refl {H p} : Steps H p H p
  | tail {H p H' p' H'' p''} : Steps H p H' p' → Step H' p' H'' p'' → Steps H p H'' p''

/-- `Acts p r w`: some active frame's next action uses reference `r`; `w`: it writes or frees. -/
inductive Acts : Proc → Ref → Prop → Prop where
  | read   {E x k} : Acts (.run E (.read x k)) (E x) False
  | write  {E x k} : Acts (.run E (.write x k)) (E x) True
  | free   {E x k} : Acts (.run E (.free x k)) (E x) True
  | borrow {E m r x b k} : Acts (.run E (.borrow m r x b k)) (E x) False
  | alias  {E m r x k} : Acts (.run E (.alias m r x k)) (E x) False
  | join   {p E k r w} : Acts p r w → Acts (.join p E k) r w
  | parL   {p q r w} : Acts p r w → Acts (.par p q) r w
  | parR   {p q r w} : Acts q r w → Acts (.par p q) r w

/-- Use of a dangling reference (after free, or after the owner was mutated). -/
def Fault (H : Heap) (p : Proc) : Prop := ∃ r w, Acts p r w ∧ ¬ H.valid r.1 r.2

/-- Two parallel tasks about to touch one location, one of them writing. -/
inductive Race : Proc → Prop where
  | here {p q r s w v} : Acts p r w → Acts q s v → r.1 = s.1 → (w ∨ v) → Race (.par p q)
  | join {p E k} : Race p → Race (.join p E k)
  | parL {p q} : Race p → Race (.par p q)
  | parR {p q} : Race q → Race (.par p q)

/-! ### The invariant, stated on processes annotated with the contexts that typed them -/

inductive AProc where
  | run  (G : Ctx) (E : Env) (c : Cmd)
  | join (p : AProc) (G : Ctx) (E : Env) (k : Cmd)
  | par  (p q : AProc)

def AProc.erase : AProc → Proc
  | .run _ E c => .run E c
  | .join p _ E k => .join p.erase E k
  | .par p q => .par p.erase q.erase

/-- `Has a l t m`: some frame of `a`, active or paused, holds permission `m > 0` on `(l,t)`. -/
def AProc.Has : AProc → Nat → Nat → Nat → Prop
  | .run G E _, l, t, m => ∃ n, E n = (l, t) ∧ G n = m ∧ 0 < m
  | .join p G E _, l, t, m => p.Has l t m ∨ ∃ n, E n = (l, t) ∧ G n = m ∧ 0 < m
  | .par p q, l, t, m => p.Has l t m ∨ q.Has l t m

/-- Within one frame, a name with `mut` or `own` is the only usable name for its location. -/
def Coh (G : Ctx) (E : Env) : Prop :=
  ∀ n n', n ≠ n' → (E n).1 = (E n').1 → 2 ≤ G n → G n' = 0

def AProc.WF : AProc → Prop
  | .run G E c => Ok G c ∧ Coh G E
  | .join p G E k => p.WF ∧ Ok G k ∧ Coh G E ∧
      ∀ n l t t' m, E n = (l, t) → 0 < G n → p.Has l t' m → m ≤ 2 ∧ (m = 2 → t ≤ t')
  | .par p q => p.WF ∧ q.WF ∧
      ∀ l t t' m m', p.Has l t m → q.Has l t' m' → m ≤ 1 ∧ m' ≤ 1

def Good (H : Heap) (a : AProc) : Prop :=
  ∀ l t m, a.Has l t m → H.valid l t

def Bounded (H : Heap) : Prop := ∀ l t, H.valid l t → l < H.next ∧ t < H.next

/-- What one step may do to the permissions held and to the heap. -/
structure Frame (H H' : Heap) (a a' : AProc) : Prop where
  has : ∀ l t m, a'.Has l t m →
    (∃ m', a.Has l t m' ∧ m ≤ m') ∨
    (t = H.next ∧ (l = H.next ∨ ∃ t0 m', a.Has l t0 m' ∧ m ≤ m' ∧ m ≤ 2))
  heap : ∀ l t, H.valid l t → H'.valid l t ∨
    (∃ s m, a.Has l s m ∧ 3 ≤ m) ∨ (∃ s m, a.Has l s m ∧ 2 ≤ m ∧ s < t)

theorem frozen_le {m p : Nat} : frozen m p ≤ p := by unfold frozen; split <;> omega
theorem frozen_le1 {m p : Nat} : frozen m p ≤ 1 := by unfold frozen; split <;> omega

theorem Coh.mono {G G' : Ctx} {E} (h : Coh G E) (le : ∀ n, G' n ≤ G n) : Coh G' E := by
  intro n n' ne e g
  have := h n n' ne e (Nat.le_trans g (le n)); have := le n'; omega

theorem runHas {G : Ctx} {E : Env} {c n} (h : 0 < G n) :
    (AProc.run G E c).Has (E n).1 (E n).2 (G n) := ⟨n, rfl, rfl, h⟩

/-- Same heap, same env, smaller context: the frame condition holds. -/
theorem frame_sub {H : Heap} {G G' : Ctx} {E c c'} (le : ∀ n, G' n ≤ G n) :
    Frame H H (.run G E c) (.run G' E c') where
  has := by
    rintro l t m ⟨n, e, g, p⟩
    exact .inl ⟨G n, ⟨n, e, rfl, by have := le n; omega⟩, by have := le n; omega⟩
  heap := fun l t v => .inl v

/-- Splitting one frame into two parallel tasks plus a paused continuation. -/
theorem fork {H : Heap} {G Ga Gb Gk : Ctx} {E : Env} {c a b k : Cmd}
    (co : Coh G E) (g : Good H (.run G E c)) (bd : Bounded H)
    (ha : ∀ n, Ga n ≤ G n) (hb : ∀ n, Gb n ≤ G n) (hk : ∀ n, Gk n ≤ G n)
    (hab : ∀ n, 2 ≤ Ga n → Gb n = 0) (hba : ∀ n, 2 ≤ Gb n → Ga n = 0)
    (hak : ∀ n, 3 ≤ Ga n → Gk n = 0) (hbk : ∀ n, 3 ≤ Gb n → Gk n = 0)
    (oa : Ok Ga a) (ob : Ok Gb b) (ok : Ok Gk k) :
    ∃ a' : AProc, a'.erase = .join (.par (.run E a) (.run E b)) E k ∧ a'.WF ∧ Good H a' ∧
      Bounded H ∧ H.next ≤ H.next ∧ Frame H H (.run G E c) a' := by
  refine ⟨.join (.par (.run Ga E a) (.run Gb E b)) Gk E k, rfl,
    ⟨⟨⟨oa, co.mono ha⟩, ⟨ob, co.mono hb⟩, ?_⟩, ok, co.mono hk, ?_⟩, ?_, bd, Nat.le_refl _,
    ⟨?_, fun l t v => .inl v⟩⟩
  · rintro l t t' m m' ⟨n, e, gn, p⟩ ⟨n', e', gn', p'⟩
    have h1 := ha n; have h2 := hb n'
    by_cases hn : n = n'
    · subst hn; have := hab n; have := hba n; omega
    · have h3 := co n n' hn (by rw [e, e']); have h4 := co n' n (Ne.symm hn) (by rw [e, e']); omega
  · have key : ∀ (Gx : Ctx), (∀ n, Gx n ≤ G n) → (∀ n, 3 ≤ Gx n → Gk n = 0) →
        ∀ n l t t' m, E n = (l, t) → 0 < Gk n → (∃ n', E n' = (l, t') ∧ Gx n' = m ∧ 0 < m) →
        m ≤ 2 ∧ (m = 2 → t ≤ t') := by
      rintro Gx hx hxk n l t t' m en gn ⟨n', e', g', p'⟩
      have h1 := hx n'; have h2 := hk n
      by_cases hn : n' = n
      · subst hn; rw [en] at e'; cases e'
        have := hxk n'; exact ⟨by omega, fun _ => Nat.le_refl _⟩
      · have := co n' n hn (by rw [e', en]); omega
    rintro n l t t' m en gn (h | h)
    · exact key Ga ha hak n l t t' m en gn h
    · exact key Gb hb hbk n l t t' m en gn h
  · rintro l t m ((⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩) | ⟨n, e, gn, p⟩)
    · have := ha n; exact g l t _ ⟨n, e, rfl, by omega⟩
    · have := hb n; exact g l t _ ⟨n, e, rfl, by omega⟩
    · have := hk n; exact g l t _ ⟨n, e, rfl, by omega⟩
  · rintro l t m ((⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩) | ⟨n, e, gn, p⟩)
    · have := ha n; exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩
    · have := hb n; exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩
    · have := hk n; exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩

/-- A step in one task cannot disturb a sibling. -/
theorem parFrame {H H' : Heap} {p p' q : AProc} (fr : Frame H H' p p') (b : Bounded H)
    (g' : Good H' p') (gq : Good H q)
    (cr : ∀ l t t' m m', p.Has l t m → q.Has l t' m' → m ≤ 1 ∧ m' ≤ 1) :
    (∀ l t t' m m', p'.Has l t m → q.Has l t' m' → m ≤ 1 ∧ m' ≤ 1) ∧
    Good H' (.par p' q) ∧
    (∀ l t m, (AProc.par p' q).Has l t m →
      (∃ m', (AProc.par p q).Has l t m' ∧ m ≤ m') ∨
      (t = H.next ∧ (l = H.next ∨ ∃ t0 m', (AProc.par p q).Has l t0 m' ∧ m ≤ m' ∧ m ≤ 2))) ∧
    (∀ l t, H.valid l t → H'.valid l t ∨
      (∃ s m, (AProc.par p q).Has l s m ∧ 3 ≤ m) ∨
      (∃ s m, (AProc.par p q).Has l s m ∧ 2 ≤ m ∧ s < t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l t t' m m' h h'
    rcases fr.has _ _ _ h with ⟨m1, h1, le⟩ | ⟨rfl, rfl | ⟨t0, m1, h1, le, _⟩⟩
    · have := cr l t t' m1 m' h1 h'; omega
    · have := b _ _ (gq _ _ _ h'); omega
    · have := cr l t0 t' m1 m' h1 h'; omega
  · rintro l t m (h | h)
    · exact g' l t m h
    · rcases fr.heap l t (gq l t m h) with v | ⟨s, m1, h1, r⟩ | ⟨s, m1, h1, r⟩
      · exact v
      · have := cr l s t m1 m h1 h; omega
      · have := cr l s t m1 m h1 h; omega
  · rintro l t m (h | h)
    · rcases fr.has _ _ _ h with ⟨m', h, le⟩ | ⟨rfl, h | ⟨t0, m', h, r⟩⟩
      · exact .inl ⟨m', .inl h, le⟩
      · exact .inr ⟨rfl, .inl h⟩
      · exact .inr ⟨rfl, .inr ⟨t0, m', .inl h, r⟩⟩
    · exact .inl ⟨m, .inr h, Nat.le_refl _⟩
  · intro l t v
    rcases fr.heap l t v with h | ⟨s, m', h, r⟩ | ⟨s, m', h, r⟩
    · exact .inl h
    · exact .inr (.inl ⟨s, m', .inl h, r⟩)
    · exact .inr (.inr ⟨s, m', .inl h, r⟩)

/-- Whatever an active frame is about to touch, it holds permission for. -/
theorem acts_has {p r w} (act : Acts p r w) : ∀ a : AProc, a.erase = p → a.WF →
    ∃ m, a.Has r.1 r.2 m ∧ 1 ≤ m ∧ (w → 2 ≤ m) := by
  induction act with
  | join _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.join.injEq, reduceCtorEq] at e
    obtain ⟨m, h, r⟩ := ih _ e.1 wf.1; exact ⟨m, .inl h, r⟩
  | parL _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    obtain ⟨m, h, r⟩ := ih _ e.1 wf.1; exact ⟨m, .inl h, r⟩
  | parR _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    obtain ⟨m, h, r⟩ := ih _ e.2 wf.2.1; exact ⟨m, .inr h, r⟩
  | _ =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, _⟩ := wf
    cases ok
    all_goals exact ⟨_, runHas (c := .done) (by omega), by omega, by intro; first | omega | contradiction⟩

theorem race_free {p} (r : Race p) : ∀ a : AProc, a.erase = p → a.WF → False := by
  induction r with
  | here a1 a2 hl hw =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    obtain ⟨m, h, _, i⟩ := acts_has a1 _ e.1 wf.1
    obtain ⟨m', h', _, i'⟩ := acts_has a2 _ e.2 wf.2.1
    rw [hl] at h
    have := wf.2.2 _ _ _ _ _ h h'
    rcases hw with x | x
    · have := i x; omega
    · have := i' x; omega
  | join _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.join.injEq, reduceCtorEq] at e
    exact ih _ e.1 wf.1
  | parL _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    exact ih _ e.1 wf.1
  | parR _ ih =>
    intro a e wf
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    exact ih _ e.2 wf.2.1

theorem preservation {H H' : Heap} {p p' : Proc} (st : Step H p H' p') :
    ∀ a : AProc, a.erase = p → a.WF → Good H a → Bounded H →
    ∃ a' : AProc, a'.erase = p' ∧ a'.WF ∧ Good H' a' ∧ Bounded H' ∧ H.next ≤ H'.next ∧
      Frame H H' a a' := by
  induction st with
  | @read E x k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | read _ ok => exact ⟨.run G _ k, rfl, ⟨ok, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @await E k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | await ok => exact ⟨.run G _ k, rfl, ⟨ok, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @write E x k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | write hx ok =>
      refine ⟨.run G _ k, rfl, ⟨ok, co⟩, ?_, ?_, Nat.le_refl _, ⟨?_, ?_⟩⟩
      · rintro l t m ⟨n, e, gn, p⟩
        refine ⟨g l t m ⟨n, e, gn, p⟩, ?_⟩
        intro hl
        by_cases hn : x = n
        · subst hn; rw [e]; exact Nat.le_refl _
        · have := co x n hn (by rw [e]; exact hl.symm) hx; omega
      · intro l t v; exact b l t v.1
      · exact fun l t m h => .inl ⟨m, h, Nat.le_refl _⟩
      · intro l t v
        by_cases h : l = (E' x).1 → t ≤ (E' x).2
        · exact .inl ⟨v, h⟩
        · refine .inr (.inr ⟨(E' x).2, G x, ?_, hx, ?_⟩)
          · have : l = (E' x).1 := by
              apply Classical.byContradiction; intro hh; exact h (fun h' => absurd h' hh)
            subst this; exact runHas (by omega)
          · apply Classical.byContradiction; intro hh; exact h (fun _ => by omega)
  | @free E x k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | free hx ok =>
      have le : ∀ n, upd G x 0 n ≤ G n := by intro n; unfold upd; split <;> omega
      refine ⟨.run (upd G x 0) _ k, rfl, ⟨ok, co.mono le⟩, ?_, ?_, Nat.le_refl _, ⟨(frame_sub (H := H) (c := .done) (c' := k) le).has, ?_⟩⟩
      · rintro l t m ⟨n, e, gn, p⟩
        by_cases hn : n = x
        · subst hn; simp at gn; omega
        · rw [upd_ne _ _ hn] at gn
          refine ⟨g l t m ⟨n, e, gn, p⟩, ?_⟩
          intro hl
          have := co x n (Ne.symm hn) (by rw [e]; exact hl.symm) (by omega); omega
      · intro l t v; exact b l t v.1
      · intro l t v
        by_cases h : l = (E' x).1
        · subst h; exact .inr (.inl ⟨_, _, runHas (by omega), hx⟩)
        · exact .inl ⟨v, h⟩
  | @new E x k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | new ok =>
      refine ⟨.run (upd G x 3) (upd E' x (H.next, H.next)) k, rfl, ⟨ok, ?_⟩, ?_, ?_, Nat.le_succ _, ⟨?_, fun l t v => .inl (.inl v)⟩⟩
      · intro n n' ne el gn
        by_cases h : n = x
        · subst h
          have h' : n' ≠ n := Ne.symm ne
          rw [upd_same, upd_ne _ _ h'] at el; rw [upd_ne _ _ h']
          apply Classical.byContradiction; intro hz
          have := b _ _ (g _ _ _ (runHas (G := G) (E := E') (c := .new n k) (n := n') (by omega)))
          simp at el; omega
        · rw [upd_ne _ _ h] at el gn
          by_cases h' : n' = x
          · subst h'; rw [upd_same] at el
            have := b _ _ (g _ _ _ (runHas (G := G) (E := E') (c := .new n' k) (n := n) (by omega)))
            simp at el; omega
          · rw [upd_ne _ _ h'] at el ⊢; exact co n n' ne el gn
      · rintro l t m ⟨n, e, gn, p⟩
        by_cases h : n = x
        · subst h; rw [upd_same] at e; cases e; exact .inr ⟨rfl, rfl⟩
        · rw [upd_ne _ _ h] at e gn; exact .inl (g l t m ⟨n, e, gn, p⟩)
      · rintro l t (v | ⟨rfl, rfl⟩)
        · have := b l t v; simp only [Heap.mk']; omega
        · simp only [Heap.mk']; omega
      · rintro l t m ⟨n, e, gn, p⟩
        by_cases h : n = x
        · subst h; rw [upd_same] at e; cases e; exact .inr ⟨rfl, .inl rfl⟩
        · rw [upd_ne _ _ h] at e gn; exact .inl ⟨m, ⟨n, e, gn, p⟩, Nat.le_refl _⟩
  | @alias E m r x k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    cases w.1
  | @borrow E m r x bd k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | @borrow _ Gb Gk _ _ _ _ _ hm hmx rx hb hk hown okb okk =>
      have gx : 0 < G x := by omega
      have vx := b _ _ (g _ _ _ (runHas (G := G) (E := E') (c := .borrow m r x bd k) (n := x) gx))
      -- facts about body permissions
      have br : Gb r ≤ m := by have := hb r; rwa [upd_same] at this
      have bx : Gb x ≤ 1 := by
        have := hb x; rw [upd_ne _ _ (Ne.symm rx), upd_same] at this
        exact Nat.le_trans this frozen_le1
      have bx2 : m = 2 → Gb x = 0 := by
        intro h; have := hb x; rw [upd_ne _ _ (Ne.symm rx), upd_same] at this
        simp [frozen, h] at this; exact this
      have bo : ∀ n, n ≠ r → Gb n ≤ G n := by
        intro n h; have := hb n; rw [upd_ne _ _ h] at this
        by_cases h' : n = x
        · subst h'; rw [upd_same] at this; exact Nat.le_trans this frozen_le
        · rwa [upd_ne _ _ h'] at this
      refine ⟨.join (.run Gb (upd E' r ((E' x).1, H.next)) bd) Gk E' k, rfl,
        ⟨⟨okb, ?_⟩, okk, co.mono hk, ?_⟩, ?_, ?_, Nat.le_succ _, ⟨?_, fun l t v => .inl (.inl v)⟩⟩
      · -- coherence of the body
        intro n n' ne el gn
        by_cases h : n = r
        · subst h
          have h' : n' ≠ n := Ne.symm ne
          rw [upd_same, upd_ne _ _ h'] at el
          have m2 : m = 2 := by omega
          by_cases hx : n' = x
          · subst hx; exact bx2 m2
          · have := co x n' (Ne.symm hx) el (by omega); have := bo n' h'; omega
        · rw [upd_ne _ _ h] at el
          have gn' := bo n h
          by_cases h' : n' = r
          · subst h'; rw [upd_same] at el
            by_cases hx : n = x
            · subst hx; omega
            · have := co n x hx el (by omega); omega
          · rw [upd_ne _ _ h'] at el
            have := co n n' ne el (by omega); have := bo n' h'; omega
      · -- the paused frame versus the body
        rintro n l t t' m' en gn ⟨n', e', g', p'⟩
        have gkn := hk n
        by_cases h : n' = r
        · subst h; rw [upd_same] at e'; cases e'
          refine ⟨by omega, fun _ => ?_⟩
          have := b _ _ (g _ _ _ (runHas (G := G) (E := E') (c := .borrow m n' x bd k) (n := n) (by omega)))
          rw [en] at this; simp at this; omega
        · rw [upd_ne _ _ h] at e'
          have := bo n' h
          by_cases hn : n' = n
          · subst hn; rw [e'] at en; cases en
            have := hown n' h
            refine ⟨?_, fun _ => Nat.le_refl _⟩
            omega
          · by_cases hm2 : 2 ≤ Gb n'
            · have := co n' n hn (by rw [e', en]) (by omega); omega
            · omega
      · rintro l t m' (⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩)
        · by_cases h : n = r
          · subst h; rw [upd_same] at e; cases e; exact .inr ⟨rfl, rfl⟩
          · rw [upd_ne _ _ h] at e; have := bo n h
            exact .inl (g l t _ ⟨n, e, rfl, by omega⟩)
        · have := hk n; exact .inl (g l t _ ⟨n, e, rfl, by omega⟩)
      · rintro l t (v | ⟨rfl, rfl⟩)
        · have := b l t v; simp only [Heap.mk']; omega
        · simp only [Heap.mk']; omega
      · rintro l t m' (⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩)
        · by_cases h : n = r
          · subst h; rw [upd_same] at e; cases e
            exact .inr ⟨rfl, .inr ⟨(E' x).2, G x, runHas gx, by omega, by omega⟩⟩
          · rw [upd_ne _ _ h] at e; have := bo n h
            exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩
        · have := hk n; exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩
  | @par E a' b' k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | @par _ Ga Gb Gk _ _ _ ha hb hk hab hba hak hbk oa ob ok =>
      exact fork co g b ha hb hk hab hba hak hbk oa ob ok
  | @star0 E a' k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | star _ _ _ ok => exact ⟨.run G _ k, rfl, ⟨ok, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @starS E a' k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | @star _ Ga _ _ ha h1 oa ok =>
      exact fork co g b ha ha (fun _ => Nat.le_refl _)
        (fun n h => by have := h1 n; omega) (fun n h => by have := h1 n; omega)
        (fun n h => by have := h1 n; omega) (fun n h => by have := h1 n; omega)
        oa (.star (fun _ => Nat.le_refl _) h1 oa .done) ok
  | @left E a' b' =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | choice o1 o2 => exact ⟨.run G _ a', rfl, ⟨o1, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @right E a' b' =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | choice o1 o2 => exact ⟨.run G _ b', rfl, ⟨o2, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @loop0 E b' k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w; cases ok with
    | loop _ _ _ ok => exact ⟨.run G _ k, rfl, ⟨ok, co⟩, g, b, Nat.le_refl _, frame_sub fun _ => Nat.le_refl _⟩
  | @loopS E b' k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.run.injEq, reduceCtorEq] at e
    rename_i G E' c'; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ok, co⟩ := w
    have ok' := ok
    cases ok with
    | @loop _ Gb _ _ hb h2 ob ok =>
      refine ⟨.join (.run Gb E' b') G E' (.loop b' k), rfl,
        ⟨⟨ob, co.mono hb⟩, ok', co, ?_⟩, ?_, b, Nat.le_refl _, ⟨?_, fun l t v => .inl v⟩⟩
      · rintro n l t t' m en gn ⟨n', e', g', p'⟩
        have := h2 n'
        refine ⟨by omega, fun h => ?_⟩
        by_cases hn : n' = n
        · subst hn; rw [en] at e'; cases e'; exact Nat.le_refl _
        · have := hb n'; have := co n' n hn (by rw [e', en]) (by omega); omega
      · rintro l t m (⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩)
        · have := hb n; exact g l t _ ⟨n, e, rfl, by omega⟩
        · exact g l t _ ⟨n, e, gn, p⟩
      · rintro l t m (⟨n, e, gn, p⟩ | ⟨n, e, gn, p⟩)
        · have := hb n; exact .inl ⟨G n, ⟨n, e, rfl, by omega⟩, by omega⟩
        · exact .inl ⟨m, ⟨n, e, gn, p⟩, Nat.le_refl _⟩
  | @inJoin H' p p' E k st ih =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.join.injEq, reduceCtorEq] at e
    rename_i ap G E' k'; obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨wp, ok, co, cr⟩ := w
    obtain ⟨ap', rfl, wp', g', b', nx, fr⟩ := ih ap rfl wp (fun l t m h => g l t m (.inl h)) b
    have vk : ∀ n, 0 < G n → H.valid (E' n).1 (E' n).2 :=
      fun n h => g _ _ (G n) (.inr ⟨n, rfl, rfl, h⟩)
    refine ⟨.join ap' G E' k', rfl, ⟨wp', ok, co, ?_⟩, ?_, b', nx, ⟨?_, ?_⟩⟩
    · intro n l t t' m en gn hm
      have v := b _ _ (vk n gn); rw [en] at v; simp at v
      rcases fr.has _ _ _ hm with ⟨m', h, le⟩ | ⟨rfl, rfl | ⟨t0, m', h, le, l2⟩⟩
      · have := cr n l t t' m' en gn h; exact ⟨by omega, fun q => this.2 (by omega)⟩
      · omega
      · exact ⟨l2, fun _ => by omega⟩
    · rintro l t m (h | ⟨n, e, gn, p⟩)
      · exact g' l t m h
      · have v := vk n (by omega); rw [e] at v
        rcases fr.heap l t v with h | ⟨s, m', h, le⟩ | ⟨s, m', h, le, lt⟩
        · exact h
        · have := cr n l t s m' e (by omega) h; omega
        · have := cr n l t s m' e (by omega) h
          have := this.2 (by omega); omega
    · rintro l t m (h | h)
      · rcases fr.has _ _ _ h with ⟨m', h, le⟩ | ⟨rfl, h | ⟨t0, m', h, r⟩⟩
        · exact .inl ⟨m', .inl h, le⟩
        · exact .inr ⟨rfl, .inl h⟩
        · exact .inr ⟨rfl, .inr ⟨t0, m', .inl h, r⟩⟩
      · exact .inl ⟨m, .inr h, Nat.le_refl _⟩
    · intro l t v
      rcases fr.heap l t v with h | ⟨s, m', h, r⟩ | ⟨s, m', h, r⟩
      · exact .inl h
      · exact .inr (.inl ⟨s, m', .inl h, r⟩)
      · exact .inr (.inr ⟨s, m', .inl h, r⟩)
  | @joinD E1 E k =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.join.injEq, reduceCtorEq] at e
    rename_i ap G E' k'; obtain ⟨_, rfl, rfl⟩ := e
    obtain ⟨_, ok, co, _⟩ := w
    exact ⟨.run G E' k', rfl, ⟨ok, co⟩, fun l t m h => g l t m (.inr h), b, Nat.le_refl _,
      ⟨fun l t m h => .inl ⟨m, .inr h, Nat.le_refl _⟩, fun l t v => .inl v⟩⟩
  | @parL H' p p' q st ih =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    rename_i ap aq; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨wp, wq, cr⟩ := w
    obtain ⟨ap', rfl, wp', g', b', nx, fr⟩ := ih ap rfl wp (fun l t m h => g l t m (.inl h)) b
    obtain ⟨c1, c2, c3, c4⟩ := parFrame fr b g' (fun l t m h => g l t m (.inr h)) cr
    exact ⟨.par ap' aq, rfl, ⟨wp', wq, c1⟩, c2, b', nx, ⟨c3, c4⟩⟩
  | @parR H' p q q' st ih =>
    intro a e w g b
    cases a <;> simp only [AProc.erase, Proc.par.injEq, reduceCtorEq] at e
    rename_i ap aq; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨wp, wq, cr⟩ := w
    obtain ⟨aq', rfl, wq', g', b', nx, fr⟩ := ih aq rfl wq (fun l t m h => g l t m (.inr h)) b
    obtain ⟨c1, c2, c3, c4⟩ := parFrame fr b g' (fun l t m h => g l t m (.inl h))
      (fun l t t' m m' h h' => (cr l t' t m' m h' h).symm)
    exact ⟨.par ap aq', rfl, ⟨wp, wq', fun l t t' m m' h h' => (c1 l t' t m' m h' h).symm⟩,
      fun l t m h => c2 l t m h.symm, b', nx,
      ⟨fun l t m h => by
        rcases c3 l t m h.symm with ⟨m', h, r⟩ | ⟨e, h | ⟨t0, m', h, r⟩⟩
        · exact .inl ⟨m', h.symm, r⟩
        · exact .inr ⟨e, .inl h⟩
        · exact .inr ⟨e, .inr ⟨t0, m', h.symm, r⟩⟩,
       fun l t v => by
        rcases c4 l t v with h | ⟨s, m, h, r⟩ | ⟨s, m, h, r⟩
        · exact .inl h
        · exact .inr (.inl ⟨s, m, h.symm, r⟩)
        · exact .inr (.inr ⟨s, m, h.symm, r⟩)⟩⟩
  | @parD E1 E2 =>
    intro a e w g b
    refine ⟨.run (fun _ => 0) E1 .done, rfl, ⟨.done, fun _ _ _ _ h => by simp at h⟩, ?_, b, Nat.le_refl _,
      ⟨?_, fun l t v => .inl v⟩⟩
    · rintro l t m ⟨n, _, h, p⟩; simp at h; omega
    · rintro l t m ⟨n, _, h, p⟩; simp at h; omega

/-- A well-typed program never uses a dangling reference and never races, in any interleaving. -/
theorem safe_state {H : Heap} : ∀ {a : AProc}, a.WF → Good H a → ¬ Fault H a.erase ∧ ¬ Race a.erase := by
  intro a w g
  constructor
  · rintro ⟨r, w', act, bad⟩
    obtain ⟨m, h, _, _⟩ := acts_has act a rfl w
    exact bad (g _ _ m h)
  · intro r; exact race_free r a rfl w

theorem soundness {c : Cmd} (ok : Ok (fun _ => 0) c) {H H' : Heap} {E : Env} {p : Proc}
    (b : Bounded H) (st : Steps H (.run E c) H' p) : ¬ Fault H' p ∧ ¬ Race p := by
  have : ∃ a : AProc, a.erase = p ∧ a.WF ∧ Good H' a ∧ Bounded H' := by
    generalize hp : Proc.run E c = p0 at st
    induction st with
    | refl => subst hp; exact ⟨.run _ E c, rfl, ⟨ok, fun _ _ _ _ h => by simp at h⟩, by rintro l t m ⟨n, _, h, p⟩; simp at h; omega, b⟩
    | tail _ s ih =>
      obtain ⟨a, e, w, g, b'⟩ := ih
      obtain ⟨a', e', w', g', b'', _⟩ := preservation s a e w g b'
      exact ⟨a', e', w', g', b''⟩
  obtain ⟨a, rfl, w, g, _⟩ := this
  exact safe_state w g

/-- Nothing in the core can get stuck: every unfinished process can step. -/
theorem progress (H : Heap) : ∀ p : Proc, (∃ E, p = .run E .done) ∨ ∃ H' p', Step H p H' p'
  | .run E c => by
    cases c
    case done => exact .inl ⟨E, rfl⟩
    all_goals exact .inr ⟨_, _, by first | exact .star0 | exact .left | exact .loop0 | constructor⟩
  | .join p E k => by
    rcases progress H p with ⟨E', rfl⟩ | ⟨H', p', s⟩
    · exact .inr ⟨_, _, .joinD⟩
    · exact .inr ⟨_, _, .inJoin s⟩
  | .par p q => by
    rcases progress H p with ⟨E', rfl⟩ | ⟨H', p', s⟩
    · rcases progress H q with ⟨E'', rfl⟩ | ⟨H', p', s⟩
      · exact .inr ⟨_, _, .parD⟩
      · exact .inr ⟨_, _, .parR s⟩
    · exact .inr ⟨_, _, .parL s⟩

/-! ### Coroutines are checked apart from their callers

  `Co` is the body of an `access fn` or `iter fn`: ordinary code plus `yield`, which lends the
  place `p` to the caller's block. Lowering `with n = f(x) { B }` puts `B` at each yield.
  `access_ok` says: check the callee against its signature, check the block against the same
  signature, and the lowered whole is well typed, hence safe by `soundness`.
-/

inductive Co where
  | ret
  | read   (x : Name) (k : Co)
  | write  (x : Name) (k : Co)
  | free   (x : Name) (k : Co)
  | new    (x : Name) (k : Co)
  | await  (k : Co)
  | borrow (m : Nat) (r x : Name) (b k : Co)
  | yield  (p : Name) (k : Co)
  | par    (a b : Cmd) (k : Co)            -- a nursery inside the coroutine; its tasks may not yield
  | choice (a b : Co)
  | loop   (b k : Co)

/-- Lowering: `m` is the lent mode, `y` the caller's name for the item, `B` the caller's block. -/
def Co.fill (m : Nat) (y : Name) (B : Cmd) : Co → Cmd
  | .ret => .done
  | .read x k => .read x (k.fill m y B)
  | .write x k => .write x (k.fill m y B)
  | .free x k => .free x (k.fill m y B)
  | .new x k => .new x (k.fill m y B)
  | .await k => .await (k.fill m y B)
  | .borrow m' r x b k => .borrow m' r x (b.fill m y B) (k.fill m y B)
  | .yield p k => .borrow m y p B (k.fill m y B)
  | .par a b k => .par a b (k.fill m y B)
  | .choice a b => .choice (a.fill m y B) (b.fill m y B)
  | .loop b k => .loop (b.fill m y B) (k.fill m y B)

/-- Checking a coroutine alone. `S` is its own set of names; `m` is the mode its signature lends. -/
inductive CoOk (S : Name → Prop) (m : Nat) : Ctx → Co → Prop where
  | ret    {G} : CoOk S m G .ret
  | read   {G x k} : S x → 1 ≤ G x → CoOk S m G k → CoOk S m G (.read x k)
  | write  {G x k} : S x → 2 ≤ G x → CoOk S m G k → CoOk S m G (.write x k)
  | free   {G x k} : S x → 3 ≤ G x → CoOk S m (upd G x 0) k → CoOk S m G (.free x k)
  | new    {G x k} : S x → CoOk S m (upd G x 3) k → CoOk S m G (.new x k)
  | await  {G k} : CoOk S m G k → CoOk S m G (.await k)
  | borrow {G Gb Gk m' r x b k} : S r → S x →
      (m' = 1 ∨ m' = 2) → m' ≤ G x → r ≠ x →
      (∀ n, Gb n ≤ upd (upd G x (frozen m' (G x))) r m' n) →
      (∀ n, Gk n ≤ G n) → (∀ n, n ≠ r → 3 ≤ Gb n → Gk n = 0) →
      CoOk S m Gb b → CoOk S m Gk k → CoOk S m G (.borrow m' r x b k)
  | yield  {G p k} : S p → m ≤ G p → CoOk S m G k → CoOk S m G (.yield p k)
  | par    {G Ga Gb Gk a b k} :
      (∀ n, ¬ S n → Ga n = 0 ∧ Gb n = 0) →
      (∀ n, Ga n ≤ G n) → (∀ n, Gb n ≤ G n) → (∀ n, Gk n ≤ G n) →
      (∀ n, 2 ≤ Ga n → Gb n = 0) → (∀ n, 2 ≤ Gb n → Ga n = 0) →
      (∀ n, 3 ≤ Ga n → Gk n = 0) → (∀ n, 3 ≤ Gb n → Gk n = 0) →
      Ok Ga a → Ok Gb b → CoOk S m Gk k → CoOk S m G (.par a b k)
  | choice {G a b} : CoOk S m G a → CoOk S m G b → CoOk S m G (.choice a b)
  | loop   {G Gb b k} :
      (∀ n, Gb n ≤ G n) → (∀ n, Gb n ≤ 2) → CoOk S m Gb b → CoOk S m G k →
      CoOk S m G (.loop b k)

open Classical in
/-- The callee's permissions on its own names, the caller block's on all others. -/
noncomputable def merge (S : Name → Prop) (Gc Gr : Ctx) : Ctx := fun n => if S n then Gc n else Gr n

theorem merge_in {S : Name → Prop} {Gc Gr : Ctx} {n} (h : S n) : merge S Gc Gr n = Gc n := by
  simp [merge, h]
theorem merge_out {S : Name → Prop} {Gc Gr : Ctx} {n} (h : ¬ S n) : merge S Gc Gr n = Gr n := by
  simp [merge, h]
theorem merge_upd {S : Name → Prop} {Gc Gr : Ctx} {x v} (h : S x) :
    merge S (upd Gc x v) Gr = upd (merge S Gc Gr) x v := by
  funext n; by_cases e : n = x
  · subst e; rw [merge_in h]; simp
  · by_cases s : S n
    · rw [upd_ne _ _ e, merge_in s, merge_in s, upd_ne _ _ e]
    · rw [upd_ne _ _ e, merge_out s, merge_out s]

theorem fill_ok {S : Name → Prop} {m y B} {Gr : Ctx} (hm : m = 1 ∨ m = 2)
    (hS : ∀ n, S n → Gr n = 0) (h2 : ∀ n, Gr n ≤ 2) (hy : ¬ S y)
    (hB : Ok (upd Gr y m) B) {Gc : Ctx} {co : Co} (h : CoOk S m Gc co) :
    Ok (merge S Gc Gr) (co.fill m y B) := by
  have mono : ∀ {A C : Ctx}, (∀ n, A n ≤ C n) → ∀ n, merge S A Gr n ≤ merge S C Gr n := by
    intro A C le n; by_cases s : S n
    · rw [merge_in s, merge_in s]; exact le n
    · rw [merge_out s, merge_out s]; exact Nat.le_refl _
  induction h with
  | ret => exact .done
  | read s l _ ih => exact .read (by rw [merge_in s]; exact l) ih
  | write s l _ ih => exact .write (by rw [merge_in s]; exact l) ih
  | free s l _ ih => exact .free (by rw [merge_in s]; exact l) (merge_upd s ▸ ih)
  | new s _ ih => exact .new (merge_upd s ▸ ih)
  | await _ ih => exact .await ih
  | @borrow G Gb Gk m' r x b k sr sx hm' l ne hb hk ho _ _ ihb ihk =>
    refine .borrow hm' (by rw [merge_in sx]; exact l) ne ?_ (mono hk) ?_ ihb ihk
    · have := mono hb
      rw [merge_upd sr, merge_upd sx] at this
      rw [merge_in sx]; exact this
    · intro n nr h3; by_cases s : S n
      · rw [merge_in s] at h3 ⊢; exact ho n nr h3
      · rw [merge_out s] at h3; have := h2 n; omega
  | @yield G p k s l _ ih =>
    refine .borrow hm (by rw [merge_in s]; exact l) (fun e => hy (e ▸ s)) ?_ (fun _ => Nat.le_refl _) ?_ hB ih
    · intro n; by_cases e : n = y
      · subst e; simp
      · rw [upd_ne _ _ e, upd_ne _ _ e]; by_cases s' : S n
        · rw [hS n s']; exact Nat.zero_le _
        · rw [upd_ne _ _ (show n ≠ p from fun e => s' (e.symm ▸ s)), merge_out s']; exact Nat.le_refl _
    · intro n e h3; rw [upd_ne _ _ e] at h3; have := h2 n; omega
  | @par G Ga Gb Gk a b k out ha hb hk c1 c2 c3 c4 oa ob _ ih =>
    refine .par ?_ ?_ (mono hk) c1 c2 ?_ ?_ oa ob ih
    · intro n; by_cases s : S n
      · rw [merge_in s]; exact ha n
      · rw [(out n s).1]; exact Nat.zero_le _
    · intro n; by_cases s : S n
      · rw [merge_in s]; exact hb n
      · rw [(out n s).2]; exact Nat.zero_le _
    · intro n h3; by_cases s : S n
      · rw [merge_in s]; exact c3 n h3
      · have := (out n s).1; omega
    · intro n h3; by_cases s : S n
      · rw [merge_in s]; exact c4 n h3
      · have := (out n s).2; omega
  | choice _ _ iha ihb => exact .choice iha ihb
  | @loop G Gb b k hb h2' _ _ ihb ihk =>
    refine .loop (mono hb) ?_ ihb ihk
    intro n; by_cases s : S n
    · rw [merge_in s]; exact h2' n
    · rw [merge_out s]; exact h2 n

/-- `with y = f(x) { B }; k`, where `f` takes `p` with mode `m0` and lends mode `m`.
    The caller sees only `m0` and `m`; the callee sees only its parameter. -/
theorem access_ok {S : Name → Prop} {G Gr Gk : Ctx} {m0 m p x y B k} {co : Co}
    (hm0 : m0 = 1 ∨ m0 = 2) (hm : m = 1 ∨ m = 2) (sp : S p) (sx : ¬ S x) (sy : ¬ S y)
    (callee : CoOk S m (upd (fun _ => 0) p m0) co)               -- callee checked alone
    (hx : m0 ≤ G x) (hr : ∀ n, Gr n ≤ upd G x (frozen m0 (G x)) n)
    (hS : ∀ n, S n → Gr n = 0) (h2 : ∀ n, Gr n ≤ 2)
    (block : Ok (upd Gr y m) B)                                   -- block checked alone
    (hk : ∀ n, Gk n ≤ G n) (rest : Ok Gk k) :
    Ok G (.borrow m0 p x (co.fill m y B) k) := by
  refine .borrow hm0 hx (fun e => sx (e ▸ sp)) ?_ hk ?_ (fill_ok hm hS h2 sy block callee) rest
  · intro n; by_cases s : S n
    · rw [merge_in s]; by_cases e : n = p
      · subst e; simp
      · rw [upd_ne _ _ e]; exact Nat.zero_le _
    · have e : n ≠ p := fun e => s (e ▸ sp)
      rw [merge_out s, upd_ne _ _ e]; exact hr n
  · intro n e h3; by_cases s : S n
    · rw [merge_in s, upd_ne _ _ e] at h3; simp at h3
    · rw [merge_out s] at h3; have := h2 n; omega

/-! ### What the fifth-pass text allows, and why it is wrong

  Three programs that the old wording accepts. Each reaches a fault or a race, and each is
  rejected by `Ok`.
-/

def H0 : Heap := ⟨0, fun _ _ => False⟩
def E0 : Env := fun _ => (0, 0)
def Bad (c : Cmd) : Prop := ∃ H p, Steps H0 (.run E0 c) H p ∧ (Fault H p ∨ Race p)

/-- `nursery n { { var x; spawn(n, fn[mut x] {..x..}) } }`: `x` dies while its task lives. -/
def captured_local : Cmd := .new 0 (.par (.read 0 .done) (.free 0 .done) .done)
/-- `iter it = f(c); let a = next(mut it); push(mut c); use(a)`: an unscoped reference. -/
def stepped_iterator : Cmd := .new 0 (.alias 1 1 0 (.write 0 (.read 1 .done)))
/-- `for .. { spawn_par(n, fn[mut a] { a += 1 }) }`: one closure in the text, many tasks. -/
def spawn_in_loop : Cmd := .new 0 (.star (.write 0 .done) .done)

theorem captured_local_bad : Bad captured_local := by
  refine ⟨_, _, .tail (.tail (.tail .refl .new) .par) (.inJoin (.parR .free)), .inl ⟨_, _, .join (.parL .read), ?_⟩⟩
  simp [Heap.free]
theorem stepped_iterator_bad : Bad stepped_iterator := by
  refine ⟨_, _, .tail (.tail (.tail .refl .new) .alias) .write, .inl ⟨_, _, .read, ?_⟩⟩
  simp [Heap.write, Heap.mk', H0, upd]
theorem spawn_in_loop_bad : Bad spawn_in_loop :=
  ⟨_, _, .tail (.tail (.tail .refl .new) .starS) (.inJoin (.parR .starS)),
    .inr (.join (.here .write (.join (.parL .write)) rfl (.inl trivial)))⟩

theorem captured_local_rejected : ¬ Ok (fun _ => 0) captured_local := by
  intro h; cases h with | new h => cases h with
  | par _ _ _ _ h5 _ _ oa ob _ => cases oa with | read l _ => cases ob with | free l' _ =>
    have := h5 0 (by omega); omega
theorem stepped_iterator_rejected : ¬ Ok (fun _ => 0) stepped_iterator := by
  intro h; cases h with | new h => cases h
theorem spawn_in_loop_rejected : ¬ Ok (fun _ => 0) spawn_in_loop := by
  intro h; cases h with | new h => cases h with
  | star _ h1 oa _ => cases oa with | write l _ => have := h1 0; omega

/-- The rules are not vacuous: a paused frame, two reading tasks and a writer after the join. -/
example : Ok (fun _ => 0)
    (.new 0 (.par (.await (.read 0 .done)) (.read 0 .done)
      (.borrow 2 1 0 (.await (.write 1 .done)) (.write 0 (.free 0 .done))))) := by
  refine .new (.par (Ga := upd (fun _ => 0) 0 1) (Gb := upd (fun _ => 0) 0 1) (Gk := upd (fun _ => 0) 0 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.await (.read ?_ .done)) (.read ?_ .done)
    (.borrow (Gb := upd (fun _ => 0) 1 2) (Gk := upd (fun _ => 0) 0 3) (.inr rfl) ?_ ?_ ?_ ?_ ?_
      (.await (.write ?_ .done)) (.write ?_ (.free ?_ .done))))
  all_goals first | decide | (intro n; simp only [upd]; repeat' split) <;> omega

/-! ### Taking a `mut` reference claims its source

`borrow 2` above only makes a new reference: an older view of the same place dies when the new one is
written, but not when it is taken. `claimed` puts a write in front of every `mut` borrow, so taking
one kills older views at once and counts as a write in a race. The rules still accept the result. -/

def Cmd.claimed : Cmd → Cmd
  | .done => .done
  | .read x k => .read x k.claimed
  | .write x k => .write x k.claimed
  | .free x k => .free x k.claimed
  | .new x k => .new x k.claimed
  | .await k => .await k.claimed
  | .borrow m r x b k =>
      if m = 2 then .write x (.borrow m r x b.claimed k.claimed) else .borrow m r x b.claimed k.claimed
  | .alias m r x k => .alias m r x k.claimed
  | .par a b k => .par a.claimed b.claimed k.claimed
  | .star a k => .star a.claimed k.claimed
  | .choice a b => .choice a.claimed b.claimed
  | .loop b k => .loop b.claimed k.claimed

theorem claimed_ok {G c} (h : Ok G c) : Ok G c.claimed := by
  induction h with
  | done => exact .done
  | read a _ ih => exact .read a ih
  | write a _ ih => exact .write a ih
  | free a _ ih => exact .free a ih
  | new _ ih => exact .new ih
  | await _ ih => exact .await ih
  | borrow a b c d e f _ _ ihb ihk =>
    simp only [Cmd.claimed]
    split
    · rename_i q; exact .write (q ▸ b) (.borrow a b c d e f ihb ihk)
    · exact .borrow a b c d e f ihb ihk
  | par a b c d e f g _ _ _ iha ihb ihk => exact .par a b c d e f g iha ihb ihk
  | star a b _ _ iha ihk => exact .star a b iha ihk
  | choice _ _ iha ihb => exact .choice iha ihb
  | loop a b _ _ ihb ihk => exact .loop a b ihb ihk

theorem soundness_claimed {c : Cmd} (ok : Ok (fun _ => 0) c) {H H' : Heap} {E : Env} {p : Proc}
    (b : Bounded H) (st : Steps H (.run E c.claimed) H' p) : ¬ Fault H' p ∧ ¬ Race p :=
  soundness (claimed_ok ok) b st


#print axioms soundness
#print axioms soundness_claimed
#print axioms access_ok
#print axioms progress
#print axioms spawn_in_loop_bad

end Freeze
