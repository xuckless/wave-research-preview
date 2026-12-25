/-
  Linear.lean: linear values are consumed exactly once on every exit.

  Exits modelled: falling off the end, `return`, and an abnormal exit (a failure at `try`
  or a cancellation at `await`). `defer` runs on all of them, `errdefer` only on abnormal ones,
  and consuming an errdeferred value disarms it. Scopes, branches and loops nest.

  Static state of a name: 0 absent, 1 live, 2 deferred, 3 errdeferred.
-/
namespace Linear

abbrev Name := Nat
def upd {α} (f : Name → α) (x : Name) (v : α) : Name → α := fun n => if n = x then v else f n

inductive Ent where
  | d (x : Name)      -- defer consume x
  | e (x : Name)      -- errdefer consume x
deriving DecidableEq

def Ent.name : Ent → Name | .d x => x | .e x => x

inductive Cmd where
  | skip | ret | mayAbort
  | acquire (x : Name) | consume (x : Name) | defer (x : Name) | errdefer (x : Name)
  | seq (a b : Cmd) | choice (a b : Cmd) | loop (b : Cmd) | scope (b : Cmd)

abbrev Live := Name → Bool
abbrev Stack := List (List Ent)         -- one list of pending cleanups per open scope

/-- Run pending cleanups. `none`: a cleanup consumed something already gone. -/
def unwind (ab : Bool) : List Ent → Live → Option Live
  | [], l => some l
  | .d x :: s, l => if l x then unwind ab s (upd l x false) else none
  | .e x :: s, l => if ab then (if l x then unwind ab s (upd l x false) else none) else unwind ab s l

def disarm (x : Name) (s : Stack) : Stack := s.map (·.filter (· ≠ .e x))
def push (t : Ent) : Stack → Stack | [] => [[t]] | f :: s => (t :: f) :: s

inductive Out where
  | norm (l : Live) (s : Stack)
  | exit (l : Live)                     -- the function has left; all cleanups have run
  | fault                               -- double consumption, or a live value overwritten

inductive Ex : Live → Stack → Cmd → Out → Prop where
  | skip {l s} : Ex l s .skip (.norm l s)
  | acq  {l s x} : l x = false → Ex l s (.acquire x) (.norm (upd l x true) s)
  | acqF {l s x} : l x = true → Ex l s (.acquire x) .fault
  | con  {l s x} : l x = true → Ex l s (.consume x) (.norm (upd l x false) (disarm x s))
  | conF {l s x} : l x = false → Ex l s (.consume x) .fault
  | dfr  {l s x} : Ex l s (.defer x) (.norm l (push (.d x) s))
  | edf  {l s x} : Ex l s (.errdefer x) (.norm l (push (.e x) s))
  | go   {l s} : Ex l s .mayAbort (.norm l s)
  | ab   {l s l'} : unwind true s.flatten l = some l' → Ex l s .mayAbort (.exit l')
  | abF  {l s} : unwind true s.flatten l = none → Ex l s .mayAbort .fault
  | ret  {l s l'} : unwind false s.flatten l = some l' → Ex l s .ret (.exit l')
  | retF {l s} : unwind false s.flatten l = none → Ex l s .ret .fault
  | seqN {l s a b l' s' o} : Ex l s a (.norm l' s') → Ex l' s' b o → Ex l s (.seq a b) o
  | seqE {l s a b l'} : Ex l s a (.exit l') → Ex l s (.seq a b) (.exit l')
  | seqF {l s a b} : Ex l s a .fault → Ex l s (.seq a b) .fault
  | chL  {l s a b o} : Ex l s (.scope a) o → Ex l s (.choice a b) o
  | chR  {l s a b o} : Ex l s (.scope b) o → Ex l s (.choice a b) o
  | lp0  {l s b} : Ex l s (.loop b) (.norm l s)
  | lpS  {l s b o} : Ex l s (.seq (.scope b) (.loop b)) o → Ex l s (.loop b) o
  | scN  {l s b l1 f s1 l2} : Ex l ([] :: s) b (.norm l1 (f :: s1)) →
           unwind false f l1 = some l2 → Ex l s (.scope b) (.norm l2 s1)
  | scNF {l s b l1 f s1} : Ex l ([] :: s) b (.norm l1 (f :: s1)) →
           unwind false f l1 = none → Ex l s (.scope b) .fault
  | scE  {l s b l'} : Ex l ([] :: s) b (.exit l') → Ex l s (.scope b) (.exit l')
  | scF  {l s b} : Ex l ([] :: s) b .fault → Ex l s (.scope b) .fault

abbrev St := Name → Nat

/-- Closing a scope: its deferred names are consumed. -/
def close (f : List Ent) (m : St) : St := fun x => if .d x ∈ f then 0 else m x

/-- The checker. Every rule is a sentence of the spec. -/
inductive Ok : St → Stack → Cmd → St → Stack → Prop where
  | skip {m s} : Ok m s .skip m s
  | acq  {m s x} : m x = 0 → Ok m s (.acquire x) (upd m x 1) s                -- never over a live value
  | con  {m s x} : m x = 1 ∨ m x = 3 → Ok m s (.consume x) (upd m x 0) (disarm x s)
  | dfr  {m s x} : s ≠ [] → m x = 1 → Ok m s (.defer x) (upd m x 2) (push (.d x) s)
  | edf  {m s x} : s ≠ [] → m x = 1 → Ok m s (.errdefer x) (upd m x 3) (push (.e x) s)
  | may  {m s} : (∀ x, m x ≠ 1) → Ok m s .mayAbort m s                        -- try, await
  | ret  {m s m' s'} : (∀ x, m x ≠ 1 ∧ m x ≠ 3) → Ok m s .ret m' s'
  | seq  {m s a b m1 s1 m2 s2} : Ok m s a m1 s1 → Ok m1 s1 b m2 s2 → Ok m s (.seq a b) m2 s2
  | ch   {m s a b m' s'} : Ok m s (.scope a) m' s' → Ok m s (.scope b) m' s' →
           Ok m s (.choice a b) m' s'                                          -- paths agree at the join
  | lp   {m s b} : Ok m s (.scope b) m s → Ok m s (.loop b) m s
  | sc   {m s b m1 f s1} : Ok m ([] :: s) b m1 (f :: s1) →
           (∀ x, .e x ∉ f) → (∀ x, m x = 0 → close f m1 x = 0) →
           Ok m s (.scope b) (close f m1) s1

structure Inv (m : St) (s : Stack) (l : Live) : Prop where
  live : ∀ x, l x = true ↔ m x ≠ 0
  d    : ∀ x, .d x ∈ s.flatten ↔ m x = 2
  e    : ∀ x, .e x ∈ s.flatten ↔ m x = 3
  nd   : (s.flatten.map Ent.name).Nodup
  le   : ∀ x, m x ≤ 3

theorem unwind_ok (ab : Bool) : ∀ (F : List Ent) (l : Live), (F.map Ent.name).Nodup →
    (∀ x, .d x ∈ F → l x = true) → (ab = true → ∀ x, .e x ∈ F → l x = true) →
    ∃ l', unwind ab F l = some l' ∧
      ∀ x, l' x = true ↔ (l x = true ∧ .d x ∉ F ∧ (ab = true → .e x ∉ F))
  | [], l, _, _, _ => ⟨l, rfl, by simp⟩
  | t :: F, l, nd, hd, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
    obtain ⟨nt, nd⟩ := nd
    have step : ∀ x, t.name = x → l x = true →
        ∃ l', unwind ab F (upd l x false) = some l' ∧
          ∀ y, l' y = true ↔ (upd l x false y = true ∧ .d y ∉ F ∧ (ab = true → .e y ∉ F)) := by
      intro x hx hl
      refine unwind_ok ab F _ nd (fun y h => ?_) (fun a y h => ?_)
      · have : y ≠ x := fun e => nt _ h (by rw [hx, ← e]; rfl)
        simp [upd, this, hd y (.tail _ h)]
      · have : y ≠ x := fun e => nt _ h (by rw [hx, ← e]; rfl)
        simp [upd, this, he a y (.tail _ h)]
    cases t with
    | d x =>
      have hl := hd x (.head _)
      obtain ⟨l', h1, h2⟩ := step x rfl hl
      refine ⟨l', by simp [unwind, hl, h1], fun y => ?_⟩
      rw [h2]; by_cases h : y = x <;> simp [upd, h]
    | e x =>
      cases ab with
      | false =>
        obtain ⟨l', h1, h2⟩ := unwind_ok false F l nd (fun y h => hd y (.tail _ h)) (by simp)
        exact ⟨l', by simp [unwind, h1], fun y => by rw [h2]; simp⟩
      | true =>
        have hl := he rfl x (.head _)
        obtain ⟨l', h1, h2⟩ := step x rfl hl
        refine ⟨l', by simp [unwind, hl, h1], fun y => ?_⟩
        rw [h2]; by_cases h : y = x <;> simp [upd, h]

def Post (m' : St) (s' : Stack) : Out → Prop
  | .norm l s => s = s' ∧ Inv m' s' l
  | .exit l => ∀ x, l x = false          -- nothing leaked
  | .fault => False                      -- nothing consumed twice

theorem push_flat {t : Ent} {s : Stack} (h : s ≠ []) : (push t s).flatten = t :: s.flatten := by
  cases s with | nil => exact absurd rfl h | cons f s => simp [push]

theorem disarm_flat {x : Name} {s : Stack} : (disarm x s).flatten = s.flatten.filter (· ≠ .e x) := by
  induction s with
  | nil => rfl
  | cons f s ih => simp only [disarm, List.map_cons, List.flatten_cons, List.filter_append] at *; rw [ih]

theorem not_named {m s l x} (i : Inv m s l) (h : m x = 0 ∨ m x = 1) :
    x ∉ s.flatten.map Ent.name := by
  intro hx; obtain ⟨t, ht, e⟩ := List.mem_map.1 hx
  cases t with
  | d y => cases e; have := (i.d _).1 ht; simp [Ent.name] at h; omega
  | e y => cases e; have := (i.e _).1 ht; simp [Ent.name] at h; omega

/-- Leaving the function runs every pending cleanup once and leaves nothing live. -/
theorem exits (ab : Bool) {m s l} (i : Inv m s l) (h : ∀ x, m x ≠ 1 ∧ (ab = false → m x ≠ 3)) :
    ∃ l', unwind ab s.flatten l = some l' ∧ ∀ x, l' x = false := by
  obtain ⟨l', h1, h2⟩ := unwind_ok ab s.flatten l i.nd
    (fun x hx => (i.live x).2 (by have := (i.d x).1 hx; omega))
    (fun _ x hx => (i.live x).2 (by have := (i.e x).1 hx; omega))
  refine ⟨l', h1, fun x => ?_⟩
  cases hl : l' x with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨a, b, c⟩ := (h2 x).1 hl
    rw [i.live] at a; rw [i.d] at b; rw [i.e] at c
    cases ab with
    | true => have := c rfl; have := (h x).1; have := i.le x; omega
    | false => have := (h x).1; have := (h x).2 rfl; have := i.le x; omega

/-- Closing a scope normally. -/
theorem closing {m : St} {f : List Ent} {s l} (i : Inv m (f :: s) l) (he : ∀ x, .e x ∉ f) :
    ∃ l', unwind false f l = some l' ∧ Inv (close f m) s l' := by
  have nd := i.nd
  simp only [List.flatten_cons, List.map_append, List.nodup_append] at nd
  have memd : ∀ x, .d x ∈ f ∨ .d x ∈ s.flatten ↔ m x = 2 := by
    intro x; have := i.d x; simpa only [List.flatten_cons, List.mem_append] using this
  have meme : ∀ x, .e x ∈ f ∨ .e x ∈ s.flatten ↔ m x = 3 := by
    intro x; have := i.e x; simpa only [List.flatten_cons, List.mem_append] using this
  obtain ⟨l', h1, h2⟩ := unwind_ok false f l nd.1
    (fun x hx => (i.live x).2 (by have := (memd x).1 (.inl hx); omega)) (by simp)
  refine ⟨l', h1, ⟨fun x => ?_, fun x => ?_, fun x => ?_, nd.2.1, fun x => by have := i.le x; unfold close; split <;> omega⟩⟩
  · rw [h2, i.live]; by_cases h : .d x ∈ f <;> simp [close, h]
  · by_cases h : Ent.d x ∈ f
    · simp only [close, h, ite_true]
      constructor
      · intro h'; exact absurd rfl (nd.2.2 x (List.mem_map.2 ⟨_, h, rfl⟩) x (List.mem_map.2 ⟨_, h', rfl⟩))
      · intro h'; omega
    · simp only [close, h, ite_false]; rw [← memd x]; simp [h]
  · by_cases h : Ent.d x ∈ f
    · have h3 := (memd x).1 (.inl h)
      simp only [close, h, ite_true]
      constructor
      · intro h'; have := (meme x).1 (.inr h'); omega
      · intro h'; omega
    · simp only [close, h, ite_false]; rw [← meme x]; simp [he x]

theorem sound {l s c o} (ex : Ex l s c o) : ∀ {m m' s'}, Ok m s c m' s' → Inv m s l → Post m' s' o := by
  induction ex with
  | skip => intro _ _ _ ok i; cases ok; exact ⟨rfl, i⟩
  | go => intro _ _ _ ok i; cases ok; exact ⟨rfl, i⟩
  | @acq l s x hx =>
    intro m _ _ ok i; cases ok with | acq h =>
    refine ⟨rfl, ⟨fun y => ?_, fun y => ?_, fun y => ?_, i.nd, fun y => ?_⟩⟩ <;> by_cases e : y = x
    · simp [upd, e]
    · simp [upd, e, i.live]
    · subst e; simp only [upd, ite_true, i.d]; omega
    · simp [upd, e, i.d]
    · subst e; simp only [upd, ite_true, i.e]; omega
    · simp [upd, e, i.e]
    · simp [upd, e]
    · simp [upd, e, i.le]
  | @acqF l s x hx => intro m _ _ ok i; cases ok with | acq h => exact (i.live x).1 hx h
  | @con l s x hx =>
    intro m _ _ ok i; cases ok with | con h =>
    refine ⟨rfl, ⟨fun y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => by by_cases e : y = x <;> simp [upd, e, i.le]⟩⟩
    · by_cases e : y = x <;> simp [upd, e, i.live]
    · rw [disarm_flat]; simp only [List.mem_filter, i.d]
      by_cases e : y = x
      · subst e; simp only [upd, ite_true]; simp; omega
      · simp [upd, e]
    · rw [disarm_flat]; simp only [List.mem_filter, i.e]
      by_cases e : y = x <;> simp [upd, e]
    · rw [disarm_flat]; exact i.nd.sublist ((List.filter_sublist).map _)
  | @conF l s x hx =>
    intro m _ _ ok i; cases ok with | con h =>
    have := (i.live x).2 (by omega); simp [hx] at this
  | @dfr l s x =>
    intro m _ _ ok i; cases ok with | dfr hs h =>
    refine ⟨rfl, ⟨fun y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => by by_cases e : y = x <;> simp [upd, e, i.le]⟩⟩
    · by_cases e : y = x
      · subst e; simp [upd, i.live, h]
      · simp [upd, e, i.live]
    · rw [push_flat hs]; by_cases e : y = x <;> simp [upd, e, i.d]
    · rw [push_flat hs]; by_cases e : y = x
      · subst e; simp [upd, i.e, h]
      · simp [upd, e, i.e]
    · rw [push_flat hs]; exact List.nodup_cons.2 ⟨not_named i (.inr h), i.nd⟩
  | @edf l s x =>
    intro m _ _ ok i; cases ok with | edf hs h =>
    refine ⟨rfl, ⟨fun y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => by by_cases e : y = x <;> simp [upd, e, i.le]⟩⟩
    · by_cases e : y = x
      · subst e; simp [upd, i.live, h]
      · simp [upd, e, i.live]
    · rw [push_flat hs]; by_cases e : y = x
      · subst e; simp [upd, i.d, h]
      · simp [upd, e, i.d]
    · rw [push_flat hs]; by_cases e : y = x <;> simp [upd, e, i.e]
    · rw [push_flat hs]; exact List.nodup_cons.2 ⟨not_named i (.inr h), i.nd⟩
  | @ab l s l' hu =>
    intro m _ _ ok i; cases ok with | may h =>
    obtain ⟨l1, h1, h2⟩ := exits true i (fun x => ⟨h x, by simp⟩)
    rw [hu] at h1; cases h1; exact h2
  | @abF l s hu =>
    intro m _ _ ok i; cases ok with | may h =>
    obtain ⟨l1, h1, _⟩ := exits true i (fun x => ⟨h x, by simp⟩)
    rw [hu] at h1; cases h1
  | @ret l s l' hu =>
    intro m _ _ ok i; cases ok with | ret h =>
    obtain ⟨l1, h1, h2⟩ := exits false i (fun x => ⟨(h x).1, fun _ => (h x).2⟩)
    rw [hu] at h1; cases h1; exact h2
  | @retF l s hu =>
    intro m _ _ ok i; cases ok with | ret h =>
    obtain ⟨l1, h1, _⟩ := exits false i (fun x => ⟨(h x).1, fun _ => (h x).2⟩)
    rw [hu] at h1; cases h1
  | seqN _ _ ih1 ih2 =>
    intro _ _ _ ok i; cases ok with | seq o1 o2 =>
    obtain ⟨rfl, i'⟩ := ih1 o1 i; exact ih2 o2 i'
  | seqE _ ih => intro _ _ _ ok i; cases ok with | seq o1 _ => have p := ih o1 i; exact p
  | seqF _ ih => intro _ _ _ ok i; cases ok with | seq o1 _ => have p := ih o1 i; exact p
  | chL _ ih => intro _ _ _ ok i; cases ok with | ch o1 _ => exact ih o1 i
  | chR _ ih => intro _ _ _ ok i; cases ok with | ch _ o2 => exact ih o2 i
  | lp0 => intro _ _ _ ok i; cases ok; exact ⟨rfl, i⟩
  | lpS _ ih => intro _ _ _ ok i; cases ok with | lp o1 => exact ih (.seq o1 (.lp o1)) i
  | scE _ ih =>
    intro _ _ _ ok i; cases ok with | sc o1 _ _ =>
    have p := ih o1 ⟨i.live, by simpa using i.d, by simpa using i.e, by simpa using i.nd, i.le⟩
    exact p
  | scF _ ih =>
    intro _ _ _ ok i; cases ok with | sc o1 _ _ =>
    have p := ih o1 ⟨i.live, by simpa using i.d, by simpa using i.e, by simpa using i.nd, i.le⟩
    exact p
  | @scN l s b l1 f s1 l2 _ hu ih =>
    intro m _ _ ok i; cases ok with | sc o1 he _ =>
    obtain ⟨hs, i1⟩ := ih o1 ⟨i.live, by simpa using i.d, by simpa using i.e, by simpa using i.nd, i.le⟩
    cases hs
    obtain ⟨l3, h1, h2⟩ := closing i1 he
    rw [hu] at h1; cases h1; exact ⟨rfl, h2⟩
  | @scNF l s b l1 f s1 _ hu ih =>
    intro m _ _ ok i; cases ok with | sc o1 he _ =>
    obtain ⟨hs, i1⟩ := ih o1 ⟨i.live, by simpa using i.d, by simpa using i.e, by simpa using i.nd, i.le⟩
    cases hs
    obtain ⟨l3, h1, _⟩ := closing i1 he
    rw [hu] at h1; cases h1

/-- A whole function body: on every exit, every value it acquired was consumed exactly once. -/
theorem function_ok {c : Cmd} {m' : St} {o : Out} (ok : Ok (fun _ => 0) [] (.scope c) m' [])
    (ex : Ex (fun _ => false) [] (.scope c) o) :
    match o with | .fault => False | .exit l => ∀ x, l x = false | .norm l _ => ∀ x, l x = false := by
  have i : Inv (fun _ => 0) [] (fun _ => false) := ⟨by simp, by simp, by simp, by simp, by simp⟩
  have p := sound ex ok i
  cases o with
  | fault => exact p
  | exit l => exact p
  | norm l s =>
    cases ok with | sc _ _ h =>
    intro x; have := (p.2.live x); have := h x rfl; simp_all

/-- Where the value of an `if` leaves the function, each arm returns by itself. All that the checker asks is that each has
    used up what is live, however different the two states are: nothing meets behind them. What is not linear is dropped by
    the arm that did not move it, and is not modelled. `function_ok` covers the rest. -/
theorem arms_leave {m ma mb : St} {s sa sb : Stack} {a b : Cmd}
    (ha : Ok m ([] :: s) a ma sa) (hb : Ok m ([] :: s) b mb sb)
    (la : ∀ x, ma x ≠ 1 ∧ ma x ≠ 3) (lb : ∀ x, mb x ≠ 1 ∧ mb x ≠ 3) :
    Ok m s (.choice (.seq a .ret) (.seq b .ret)) (close [] (fun _ => 0)) s :=
  .ch (.sc (.seq ha (.ret la)) (by simp) (by simp [close])) (.sc (.seq hb (.ret lb)) (by simp) (by simp [close]))

/-- One arm uses up the value and the other defers that, and the two could not meet: 0 and 2 are different states. -/
example : ∃ m', Ok (fun _ => 0) [] (.scope (.seq (.acquire 0)
    (.choice (.seq (.consume 0) .ret) (.seq (.defer 0) .ret)))) m' [] :=
  ⟨_, .sc (.seq (.acq rfl) (arms_leave (.con (.inl (by simp [upd]))) (.dfr (by simp) (by simp [upd]))
    (by intro x; by_cases h : x = 0 <;> simp [upd, h]) (by intro x; by_cases h : x = 0 <;> simp [upd, h])))
    (by simp) (by intro x _; simp [close])⟩

/-- `save` from the spec: create, errdefer discard, write (may exit), persist consumes. -/
example : ∃ m', Ok (fun _ => 0) [] (.scope (.seq .mayAbort (.seq (.acquire 0) (.seq (.errdefer 0)
    (.seq .mayAbort (.consume 0)))))) m' [] :=
  ⟨_, .sc (.seq (.may (by simp)) (.seq (.acq rfl) (.seq (.edf (by simp) (by simp [upd]))
    (.seq (.may (by intro x; by_cases h : x = 0 <;> simp [upd, h])) (.con (.inr (by simp [upd]))))))) (by simp)
    (by intro x _; by_cases h : x = 0 <;> simp [close, upd, h])⟩

#print axioms sound
#print axioms function_ok
#print axioms arms_leave
end Linear
