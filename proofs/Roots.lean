/-
  Roots.lean: soundness of ROOTS, `from` across calls, closures and `match`.

  Second-class values are lists of references, each read or mut. A closure is the list of its
  captures; running it is modelled by the strongest thing its captures allow (`write`).
  A reference is (object, path, stamp). Writing through one kills every YOUNGER overlapping
  reference, and dropping an object kills all of them. Taking a
  `mut` reference counts as a write through its source. Touching a dead reference is a fault.

  Programs are in "operands first" form: `f(g(x), y)` is `let a = g(x); f(a, y)`, which is the
  spec's rule that an operand holds its roots from the moment it is evaluated. Mutable places
  are named at the call itself, which is the spec's rule that places are resolved after values.
  Variables are numbered by depth, so `let` at depth `n` binds variable `n`.
-/
namespace Roots

structure Ref where
  obj : Nat
  path : List Bool
  stamp : Nat

abbrev Val := List (Ref × Bool)            -- true = mut
abbrev Env := Nat → Val
abbrev Ctx := Nat → Nat                    -- 0 nothing, 1 read, 2 mut
abbrev Args := List (Nat × Bool)           -- a variable and the mode it is passed or held in

inductive Expr where
  | refs   (xs : Args)                     -- a view, a closure over `xs`, or () when empty
  | read   (x : Nat)
  | write  (x : Nat)                       -- mutate, clear, or run a `mut fn`
  | seq    (a b : Expr)
  | letE   (a b : Expr)
  | own    (b : Expr)                      -- a new owned variable, dropped at the end of `b`
  | parts  (x : Nat) (m : Bool) (b : Expr) -- match [mut] x { (l, r) => b }
  | choice (a b : Expr)                    -- if, match arms, catch
  | call   (f : Nat) (xs : Args)

structure Sig where
  modes : List Bool
  frm   : Args                             -- parameter number, mode of the returned reference

/-! ## Running -/

structure Heap where
  dead : Ref → Prop
  next : Nat
  coin : Nat → Bool                        -- decides branches
  tick : Nat

def ovl (a b : Ref) : Prop := a.obj = b.obj ∧ (a.path <+: b.path ∨ b.path <+: a.path)
def valid (h : Heap) (r : Ref) : Prop := ¬ h.dead r ∧ r.obj < h.next ∧ r.stamp < h.next
def kills (v : Val) (s : Ref) : Prop := ∃ r, (r, true) ∈ v ∧ ovl r s ∧ r.stamp < s.stamp

def retag (t : Nat) (m : Bool) (suf : List Bool) (v : Val) : Val :=
  v.map fun e => (⟨e.1.obj, e.1.path ++ suf, t⟩, e.2 && m)
def upd {α} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun n => if n = x then v else f n
def argVal (E : Env) (t : Nat) (a : Nat × Bool) : Val := retag t a.2 [] (E a.1)
def params (E : Env) (t : Nat) (xs : Args) : Env :=
  fun i => match xs[i]? with | some a => argVal E t a | none => []
def good (h : Heap) (E : Env) (xs : Args) : Prop := ∀ a ∈ xs, ∀ e ∈ E a.1, valid h e.1

/-- What taking the arguments `xs` does to older references: each `mut` one claims its source. -/
def claim (h : Heap) (E : Env) (xs : Args) : Heap :=
  { h with dead := fun s => h.dead s ∨ ((∃ a ∈ xs, a.2 = true ∧ kills (E a.1) s) ∧ s.stamp < h.next) }

inductive Res where
  | timeout | fault | ok (h : Heap) (v : Val)

open Classical in
noncomputable def eval (body : Nat → Expr) : Nat → Nat → Heap → Env → Expr → Res
  | 0, _, _, _, _ => .timeout
  | k+1, n, h, E, e => match e with
    | .refs xs => if good h E xs then
        .ok { claim h E xs with next := h.next + 1 } (xs.flatMap (argVal E h.next)) else .fault
    | .read x => if good h E [(x, false)] then .ok h [] else .fault
    | .write x => if good h E [(x, true)] then
        .ok (claim h E [(x, true)]) [] else .fault
    | .seq a b => match eval body k n h E a with
        | .ok h1 _ => eval body k n h1 E b
        | r => r
    | .letE a b => match eval body k n h E a with
        | .ok h1 v => eval body k (n+1) h1 (upd E n v) b
        | r => r
    | .own b =>
        match eval body k (n+1) { h with next := h.next + 1 }
            (upd E n [(⟨h.next, [], h.next⟩, true)]) b with
        | .ok h1 v => .ok { h1 with dead := fun s => h1.dead s ∨ s.obj = h.next } v
        | r => r
    | .parts x m b => if good h E [(x, m)] then
        eval body k (n+2) { claim h E [(x, m)] with next := h.next + 1 }
          (upd (upd E n (retag h.next m [false] (E x))) (n+1) (retag h.next m [true] (E x))) b
        else .fault
    | .choice a b =>
        eval body k n { h with tick := h.tick + 1 } E (if h.coin h.tick then a else b)
    | .call f xs => if good h E xs then
        eval body k xs.length { claim h E xs with next := h.next + 1 } (params E h.next xs) (body f)
        else .fault

/-! ## The rules -/

def lvl (m : Bool) : Nat := if m then 2 else 1

/-- What is left of each variable while the roots `R` are held. -/
def freeze (G : Ctx) (R : Args) : Ctx := fun x =>
  if (x, true) ∈ R then 0 else if (x, false) ∈ R then min (G x) 1 else G x

/-- When a value leaves the block that binds `n`, `n` is replaced by its own roots. -/
def leave (n : Nat) (Rn R : Args) : Args :=
  R.flatMap fun a => if a.1 = n then Rn.map (fun b => (b.1, a.2 && b.2)) else [a]

/-- A variable passed by `mut` appears once. -/
def Sep (xs : Args) : Prop :=
  ∀ (i j : Nat) (a b : Nat × Bool), xs[i]? = some a → xs[j]? = some b → a.1 = b.1 → a.2 = true → i = j

/-- The roots of a call: the arguments named in `from`. The callee's body is not consulted. -/
def callRoots (frm xs : Args) : Args :=
  frm.flatMap fun a => match xs[a.1]? with | some b => [(b.1, a.2 && b.2)] | none => []

inductive Ok (S : Nat → Sig) : Nat → Ctx → Expr → Args → Prop where
  | refs {n G xs} : (∀ a ∈ xs, lvl a.2 ≤ G a.1) → Sep xs → Ok S n G (.refs xs) xs
  | read {n G x} : 1 ≤ G x → Ok S n G (.read x) []
  | write {n G x} : 2 ≤ G x → Ok S n G (.write x) []
  | seq {n G a b Ra Rb} : Ok S n G a Ra → Ok S n G b Rb → Ok S n G (.seq a b) Rb
  | letE {n G a b Ra Rb} : Ok S n G a Ra → Ok S (n+1) (upd (freeze G Ra) n 2) b Rb →
      Ok S n G (.letE a b) (leave n Ra Rb)
  | own {n G b Rb} : Ok S (n+1) (upd G n 2) b Rb → (∀ a ∈ Rb, a.1 ≠ n) → Ok S n G (.own b) Rb
  | parts {n G x m b Rb} : lvl m ≤ G x →
      Ok S (n+2) (upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m)) b Rb →
      Ok S n G (.parts x m b) (leave n [(x, m)] (leave (n+1) [(x, m)] Rb))
  | choice {n G a b Ra Rb} : Ok S n G a Ra → Ok S n G b Rb → Ok S n G (.choice a b) (Ra ++ Rb)
  | call {n G f xs} : (∀ a ∈ xs, lvl a.2 ≤ G a.1) → Sep xs → xs.map (·.2) = (S f).modes →
      Ok S n G (.call f xs) (callRoots (S f).frm xs)

def start (ms : List Bool) : Ctx := fun i => match ms[i]? with | some m => lvl m | none => 0

/-- A function is checked once, against its own clause. -/
def FnOk (S : Nat → Sig) (body : Nat → Expr) (f : Nat) : Prop :=
  ∃ R, Ok S (S f).modes.length (start (S f).modes) (body f) R ∧
    ∀ a ∈ R, ∃ b ∈ (S f).frm, b.1 = a.1 ∧ (a.2 = true → b.2 = true)

/-! ## Invariant -/

def Wf (v : Val) : Prop := ∀ a ∈ v, ∀ b ∈ v, a.2 = true → ovl a.1 b.1 → a = b

structure Inv (G : Ctx) (E : Env) (h : Heap) : Prop where
  live : ∀ x, 1 ≤ G x → ∀ e ∈ E x, valid h e.1
  sep  : ∀ x y, x ≠ y → 2 ≤ G x → 1 ≤ G y → ∀ a ∈ E x, ∀ b ∈ E y, a.2 = true → ¬ ovl a.1 b.1
  wf   : ∀ x, 1 ≤ G x → Wf (E x)

/-- `r` was made from `r0`: same object, a part of it, and no older. -/
def ext (r0 r : Ref) : Prop := r0.obj = r.obj ∧ r0.path <+: r.path ∧ r0.stamp ≤ r.stamp

def Cover (G : Ctx) (E : Env) (R : Args) (v : Val) : Prop :=
  ∀ e ∈ v, ∃ a ∈ R, lvl a.2 ≤ G a.1 ∧ ∃ e0 ∈ E a.1, ext e0.1 e.1 ∧
    (e.2 = true → a.2 = true ∧ e0.2 = true)

/-- Only references younger than something `G` may write are ever killed. -/
def Frame (G : Ctx) (E : Env) (h h' : Heap) : Prop :=
  ∀ s, valid h s → valid h' s ∨ ∃ x, 2 ≤ G x ∧ kills (E x) s

structure Post (G : Ctx) (E : Env) (R : Args) (h h' : Heap) (v : Val) : Prop where
  mono  : h.next ≤ h'.next
  frame : Frame G E h h'
  live  : ∀ e ∈ v, valid h' e.1
  cover : Cover G E R v
  wf    : Wf v

theorem ovl_symm {a b} (h : ovl a b) : ovl b a := ⟨h.1.symm, h.2.symm⟩

theorem ovl_ext {r0 r s} (e : ext r0 r) (h : ovl r s) : ovl r0 s := by
  refine ⟨e.1.trans h.1, ?_⟩
  rcases h.2 with p | p
  · exact .inl (e.2.1.trans p)
  · rcases Nat.le_total r0.path.length s.path.length with l | l
    · exact .inl (List.prefix_of_prefix_length_le e.2.1 p l)
    · exact .inr (List.prefix_of_prefix_length_le p e.2.1 l)

theorem lvl_pos (m) : 1 ≤ lvl m := by cases m <;> simp [lvl]
theorem lvl_and (a b) : lvl (a && b) ≤ lvl b := by cases a <;> cases b <;> simp [lvl]

theorem Inv.keep {G E h h'} (I : Inv G E h) (F : Frame G E h h') : Inv G E h' := by
  refine ⟨fun x hx e he => ?_, I.sep, I.wf⟩
  rcases F _ (I.live x hx e he) with v | ⟨y, hy, r, hr, ho, hs⟩
  · exact v
  · exfalso
    by_cases c : y = x
    · subst c
      have := I.wf y hx _ hr _ he rfl ho
      rw [← this] at hs; exact Nat.lt_irrefl _ hs
    · exact I.sep y x c hy hx _ hr _ he rfl ho

theorem freeze_le (G R x) : freeze G R x ≤ G x := by
  unfold freeze; split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem freeze_two {G R x} (h : 2 ≤ freeze G R x) (m) : (x, m) ∉ R := by
  intro hm; unfold freeze at h
  split at h
  · omega
  · rename_i a; split at h
    · omega
    · rename_i b; cases m
      · exact b hm
      · exact a hm

theorem freeze_one {G R x} (h : 1 ≤ freeze G R x) : (x, true) ∉ R := by
  intro hm; unfold freeze at h; rw [ite_eq_left hm] at h; omega

theorem mem_retag {t m suf v e} : e ∈ retag t m suf v ↔
    ∃ e0 ∈ v, (⟨e0.1.obj, e0.1.path ++ suf, t⟩, e0.2 && m) = e := by simp [retag]

theorem upd_same {α} (f : Nat → α) (x v) : upd f x v x = v := by simp [upd]
theorem upd_ne {α} (f : Nat → α) {x y} (v) (h : y ≠ x) : upd f x v y = f y := by simp [upd, h]

/-- Binding covered values while their roots are held keeps the invariant. `new` says which. -/
theorem Inv.binds {G E R h} {G' : Ctx} {E' : Env} (new : Nat → Prop) (I : Inv G E h)
    (old : ∀ x, ¬ new x → 1 ≤ G' x → G' x ≤ freeze G R x ∧ E' x = E x)
    (C : ∀ x, new x → Cover G E R (E' x)) (L : ∀ x, new x → ∀ e ∈ E' x, valid h e.1)
    (W : ∀ x, new x → Wf (E' x))
    (D : ∀ x y, new x → new y → x ≠ y → 2 ≤ G' x → 1 ≤ G' y →
      ∀ a ∈ E' x, ∀ b ∈ E' y, a.2 = true → ¬ ovl a.1 b.1) : Inv G' E' h := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx e he
    by_cases c : new x
    · exact L x c e he
    · obtain ⟨o1, o2⟩ := old x c hx
      rw [o2] at he
      exact I.live x (Nat.le_trans hx (Nat.le_trans o1 (freeze_le _ _ _))) e he
  · intro x y hxy hx hy a ha b hb hm ho
    by_cases cx : new x
    · by_cases cy : new y
      · exact D x y cx cy hxy hx hy a ha b hb hm ho
      · obtain ⟨o1, o2⟩ := old y cy hy
        rw [o2] at hb
        have hy' := Nat.le_trans hy o1
        obtain ⟨z, hz, hl, e0, he0, hext, hmm⟩ := C x cx a ha
        obtain ⟨hz2, he2⟩ := hmm hm
        have hzy : z.1 ≠ y := by
          intro q; apply freeze_one hy'; rw [← q, ← hz2]; exact hz
        have : 2 ≤ G z.1 := by rw [hz2] at hl; exact hl
        exact I.sep _ _ hzy this (Nat.le_trans hy' (freeze_le _ _ _)) _ he0 _ hb he2
          (ovl_ext hext ho)
    · obtain ⟨o1, o2⟩ := old x cx (by omega)
      rw [o2] at ha
      have hx' := Nat.le_trans hx o1
      by_cases cy : new y
      · obtain ⟨z, hz, hl, e0, he0, hext, _⟩ := C y cy b hb
        have hxz : x ≠ z.1 := fun q => freeze_two hx' z.2 (by rw [q]; exact hz)
        exact I.sep _ _ hxz (Nat.le_trans hx' (freeze_le _ _ _)) (Nat.le_trans (lvl_pos _) hl)
          _ ha _ he0 hm (ovl_symm (ovl_ext hext (ovl_symm ho)))
      · obtain ⟨p1, p2⟩ := old y cy hy
        rw [p2] at hb
        exact I.sep _ _ hxy (Nat.le_trans hx' (freeze_le _ _ _))
          (Nat.le_trans hy (Nat.le_trans p1 (freeze_le _ _ _))) _ ha _ hb hm ho
  · intro x hx
    by_cases c : new x
    · exact W x c
    · obtain ⟨o1, o2⟩ := old x c hx
      rw [o2]; exact I.wf x (Nat.le_trans hx (Nat.le_trans o1 (freeze_le _ _ _)))

theorem kills_cover {G E R v s} (C : Cover G E R v) (k : kills v s) :
    ∃ x, 2 ≤ G x ∧ kills (E x) s := by
  obtain ⟨r, hr, ho, hs⟩ := k
  obtain ⟨z, _, hl, e0, he0, hext, hmm⟩ := C _ hr
  obtain ⟨h1, h2⟩ := hmm rfl
  refine ⟨z.1, by rw [h1] at hl; exact hl, e0.1, ?_, ovl_ext hext ho, Nat.lt_of_le_of_lt hext.2.2 hs⟩
  rw [← h2]; exact he0

theorem ext_trans {a b c} (x : ext a b) (y : ext b c) : ext a c :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, Nat.le_trans x.2.2 y.2.2⟩

/-- Leaving the block that binds `n`. -/
theorem Cover.leave {G G' E R Rn v vn n} (Cn : Cover G E Rn vn)
    (hG : ∀ x, x ≠ n → G' x ≤ G x) (C : Cover G' (upd E n vn) R v) :
    Cover G E (leave n Rn R) v := by
  intro e he
  obtain ⟨a, ha, hl, e0, he0, hx, hm⟩ := C e he
  by_cases c : a.1 = n
  · rw [c, upd_same] at he0
    obtain ⟨b, hb, hl', e1, he1, hx', hm'⟩ := Cn e0 he0
    refine ⟨(b.1, a.2 && b.2), ?_, Nat.le_trans (lvl_and _ _) hl', e1, he1, ext_trans hx' hx, ?_⟩
    · simp only [Roots.leave, List.mem_flatMap]
      exact ⟨a, ha, by rw [ite_eq_left c, List.mem_map]; exact ⟨b, hb, rfl⟩⟩
    · intro q; obtain ⟨q1, q2⟩ := hm q; obtain ⟨q3, q4⟩ := hm' q2
      exact ⟨by simp [q1, q3], q4⟩
  · rw [upd_ne _ _ c] at he0
    refine ⟨a, ?_, Nat.le_trans hl (hG _ c), e0, he0, hx, hm⟩
    simp only [Roots.leave, List.mem_flatMap]
    exact ⟨a, ha, by simp [c]⟩

/-! ## Fresh references -/

def tk (h : Heap) : Heap := { h with next := h.next + 1 }

theorem valid_tk {h s} (v : valid h s) : valid (tk h) s :=
  ⟨v.1, Nat.lt_succ_of_lt v.2.1, Nat.lt_succ_of_lt v.2.2⟩

theorem Inv.tk {G E h} (I : Inv G E h) : Inv G E (tk h) :=
  ⟨fun x hx e he => valid_tk (I.live x hx e he), I.sep, I.wf⟩

theorem retag_cover {G E h x m R} {suf : List Bool} (I : Inv G E h) (hl : lvl m ≤ G x)
    (hR : (x, m) ∈ R) : Cover G E R (retag h.next m suf (E x)) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := mem_retag.1 he
  refine ⟨(x, m), hR, hl, e0, he0, ⟨rfl, List.prefix_append _ _, ?_⟩, ?_⟩
  · exact Nat.le_of_lt (I.live x (Nat.le_trans (lvl_pos _) hl) e0 he0).2.2
  · intro q; simp at q; exact ⟨q.2, q.1⟩

/-- The dead are either old references or everything in a dropped object. -/
def HW (h : Heap) : Prop := ∀ s, h.dead s → s.obj < h.next ∧
  (s.stamp < h.next ∨ ∀ s', s'.obj = s.obj → h.dead s')

theorem HW.tk {h} (w : HW h) : HW (tk h) := fun s d =>
  ⟨Nat.lt_succ_of_lt (w s d).1, (w s d).2.imp (fun l => Nat.lt_succ_of_lt l) id⟩

theorem retag_live {h m suf v} (w : HW h) (L : ∀ e ∈ v, valid h e.1) :
    ∀ e ∈ retag h.next m suf v, valid (tk h) e.1 := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := mem_retag.1 he
  have l := L e0 he0
  refine ⟨fun d => ?_, Nat.lt_succ_of_lt l.2.1, Nat.lt_succ_self _⟩
  rcases (w _ d).2 with q | q
  · exact Nat.lt_irrefl _ q
  · exact l.1 (q _ rfl)

theorem ovl_suf {a b : Ref} {p q t u} (h : ovl ⟨a.obj, a.path ++ p, t⟩ ⟨b.obj, b.path ++ q, u⟩) :
    ovl a b := by
  have h1 : ovl a ⟨b.obj, b.path ++ q, u⟩ :=
    ovl_ext (r := ⟨a.obj, a.path ++ p, max t a.stamp⟩)
      ⟨rfl, List.prefix_append _ _, Nat.le_max_right _ _⟩ h
  exact ovl_symm (ovl_ext (r := ⟨b.obj, b.path ++ q, max u b.stamp⟩)
    ⟨rfl, List.prefix_append _ _, Nat.le_max_right _ _⟩ (ovl_symm h1))

theorem snoc_inj {l : List Bool} {p q} (h : l ++ [p] <+: l ++ [q]) : p = q := by
  have := h.eq_of_length (by simp)
  simpa using this

theorem retag_wf {t m suf v} (W : Wf v) : Wf (retag t m suf v) := by
  intro a ha b hb hm ho
  obtain ⟨a0, ha0, rfl⟩ := mem_retag.1 ha
  obtain ⟨b0, hb0, rfl⟩ := mem_retag.1 hb
  simp at hm
  rw [W a0 ha0 b0 hb0 hm.1 (ovl_suf ho)]

theorem good_of {G E h} {xs : Args} (I : Inv G E h) (hp : ∀ a ∈ xs, lvl a.2 ≤ G a.1) :
    good h E xs := fun a ha e he => I.live a.1 (Nat.le_trans (lvl_pos _) (hp a ha)) e he

/-- Arguments made at one call never overlap, unless both are reads or they are the same one. -/
theorem args_sep {G E h t} {xs : Args} (I : Inv G E h) (hp : ∀ a ∈ xs, lvl a.2 ≤ G a.1)
    (S : Sep xs) {i j : Nat} {a b} (ha : xs[i]? = some a) (hb : xs[j]? = some b) {e e'}
    (he : e ∈ argVal E t a) (he' : e' ∈ argVal E t b) (hm : e.2 = true) (ho : ovl e.1 e'.1) :
    i = j ∧ e = e' := by
  obtain ⟨e0, he0, rfl⟩ := mem_retag.1 he
  obtain ⟨e1, he1, rfl⟩ := mem_retag.1 he'
  simp at hm
  have ma := List.mem_of_getElem? ha
  have mb := List.mem_of_getElem? hb
  have pa := hp a ma
  have pb := hp b mb
  have o := ovl_suf ho
  by_cases c : a.1 = b.1
  · have ij := S i j a b ha hb c hm.2
    subst ij
    rw [ha] at hb; cases hb
    have := I.wf a.1 (Nat.le_trans (lvl_pos _) pa) e0 he0 e1 he1 hm.1 o
    subst this; exact ⟨rfl, rfl⟩
  · exfalso
    rw [hm.2] at pa
    exact I.sep a.1 b.1 c pa (Nat.le_trans (lvl_pos _) pb) e0 he0 e1 he1 hm.1 o

theorem Frame.refl (G E h) : Frame G E h h := fun _ v => .inl v
theorem Frame.tk (G E h) : Frame G E h (tk h) := fun _ v => .inl (valid_tk v)

/-- Chain two steps, where the second runs under a context whose writes the first covers. -/
theorem Frame.chain {G E G' E' h h1 h2} (F : Frame G E h h1) (F' : Frame G' E' h1 h2)
    (K : ∀ x s, 2 ≤ G' x → kills (E' x) s → ∃ y, 2 ≤ G y ∧ kills (E y) s) : Frame G E h h2 := by
  intro s v
  rcases F s v with v | k
  · rcases F' s v with v | ⟨x, hx, k⟩
    · exact .inl v
    · exact .inr (K x s hx k)
  · exact .inr k

def Good (G : Ctx) (E : Env) (R : Args) (h : Heap) : Res → Prop
  | .timeout => True
  | .fault => False
  | .ok h' v => Post G E R h h' v ∧ HW h'

theorem Good.pre {G E R h h' r} (F : Frame G E h h') (e : h'.next = h.next)
    (g : Good G E R h' r) : Good G E R h r := by
  cases r with
  | timeout => trivial
  | fault => exact g
  | ok h2 v =>
    obtain ⟨p, w⟩ := g
    exact ⟨⟨e ▸ p.mono, F.chain p.frame (fun x s hx k => ⟨x, hx, k⟩), p.live, p.cover, p.wf⟩, w⟩

theorem claim_frame {G E h} {xs : Args} (hp : ∀ a ∈ xs, lvl a.2 ≤ G a.1) :
    Frame G E h (claim h E xs) := by
  intro s v
  by_cases c : ∃ a ∈ xs, a.2 = true ∧ kills (E a.1) s
  · obtain ⟨a, ha, hm, k⟩ := c
    have := hp a ha; rw [hm] at this
    exact .inr ⟨a.1, this, k⟩
  · exact .inl ⟨fun d => d.elim v.1 (fun q => c q.1), v.2⟩

theorem claim_hw {G E h} {xs : Args} (I : Inv G E h) (hp : ∀ a ∈ xs, lvl a.2 ≤ G a.1) (w : HW h) :
    HW (claim h E xs) := by
  intro s d
  rcases d with d | ⟨⟨a, ha, _, r, hr, ho, _⟩, l⟩
  · exact ⟨(w s d).1, (w s d).2.imp id (fun q s' hs => .inl (q s' hs))⟩
  · exact ⟨by rw [← ho.1]; exact (I.live a.1 (Nat.le_trans (lvl_pos _) (hp a ha)) _ hr).2.1, .inl l⟩

theorem Cover.nil {G E R} : Cover G E R [] := fun _ h => nomatch h

/-- A program the rules accept never touches a dead reference, however its branches go and
    however deep its calls nest, when each function is checked only against its own clause. -/
theorem sound (S : Nat → Sig) (body : Nat → Expr) (H : ∀ f, FnOk S body f) :
    ∀ k n G E e R h, Ok S n G e R → Inv G E h → HW h → (∀ x, n ≤ x → G x = 0) →
      Good G E R h (eval body k n h E e) := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
  intro n G E e R h O I w B
  cases O with
  | refs hp hs =>
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    show Good G E _ _ (.ok (tk (claim h E _)) _)
    refine ⟨⟨Nat.le_succ _, Frame.tk _ _ _, ?_, ?_, ?_⟩, w.tk⟩
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_live w (fun e he => I.live a.1 (Nat.le_trans (lvl_pos _) (hp a ha)) e he) e he
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_cover I (hp a ha) ha e he
    · intro a ha b hb hm ho
      obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨y, hy, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      exact (args_sep I hp hs hi hj ha hb hm ho).2
  | @read _ _ x hx =>
    have g : good h E [(x, false)] := good_of I (by intro a ha; simp at ha; subst ha; exact hx)
    simp only [eval, ite_eq_left g]
    exact ⟨⟨Nat.le_refl _, Frame.refl _ _ _, by simp, .nil, by simp [Wf]⟩, w⟩
  | @write _ _ x hx =>
    have hp : ∀ a ∈ [(x, true)], lvl a.2 ≤ G a.1 := by intro a ha; simp at ha; subst ha; exact hx
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    exact ⟨⟨Nat.le_refl _, claim_frame hp, by simp, .nil, by simp [Wf]⟩, claim_hw I hp w⟩
  | seq oa ob =>
    simp only [eval]
    have r := ih _ _ _ _ _ _ oa I w B
    revert r
    cases eval body k n h E _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v1 =>
      intro ⟨p, w1⟩
      have r := ih _ _ _ _ _ _ ob (I.keep p.frame) w1 B
      simp only
      revert r
      cases eval body k n h1 E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        exact ⟨⟨Nat.le_trans p.mono q.mono, p.frame.chain q.frame (fun x s hx k => ⟨x, hx, k⟩),
          q.live, q.cover, q.wf⟩, w2⟩
  | @letE _ _ _ _ Ra Rb oa ob =>
    simp only [eval]
    have r := ih _ _ _ _ _ _ oa I w B
    revert r
    cases eval body k n h E _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v1 =>
      intro ⟨p, w1⟩
      have I1 := I.keep p.frame
      have I2 : Inv (upd (freeze G Ra) n 2) (upd E n v1) h1 := by
        refine Inv.binds (R := Ra) (fun x => x = n) I1 ?_ ?_ ?_ ?_ ?_
        · intro x c _; rw [upd_ne _ _ c, upd_ne _ _ c]; exact ⟨Nat.le_refl _, rfl⟩
        · intro x c; subst c; rw [upd_same]; exact p.cover
        · intro x c; subst c; rw [upd_same]; exact p.live
        · intro x c; subst c; rw [upd_same]; exact p.wf
        · intro x y a b c; exact absurd (a.trans b.symm) c
      have B2 : ∀ x, n+1 ≤ x → upd (freeze G Ra) n 2 x = 0 := by
        intro x hx; rw [upd_ne _ _ (by omega)]
        have := freeze_le G Ra x; rw [B x (by omega)] at this; omega
      have r := ih _ _ _ _ _ _ ob I2 w1 B2
      simp only
      revert r
      cases eval body k (n+1) h1 (upd E n v1) _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨Nat.le_trans p.mono q.mono, p.frame.chain q.frame ?_, q.live, ?_, q.wf⟩, w2⟩
        · intro x s hx k
          by_cases c : x = n
          · subst c; rw [upd_same] at k; exact kills_cover p.cover k
          · rw [upd_ne _ _ c] at hx k; exact ⟨x, Nat.le_trans hx (freeze_le _ _ _), k⟩
        · exact Cover.leave p.cover (fun x c => by rw [upd_ne _ _ c]; exact freeze_le _ _ _) q.cover
  | own ob hn =>
    simp only [eval]
    have fresh : ∀ x, x ≠ n → 1 ≤ G x → ∀ e ∈ E x, e.1.obj ≠ h.next := fun x _ hx e he =>
      Nat.ne_of_lt (I.live x hx e he).2.1
    have I2 : Inv (upd G n 2) (upd E n [(⟨h.next, [], h.next⟩, true)]) (tk h) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx e he
        by_cases c : x = n
        · subst c; rw [upd_same] at he; simp at he; subst he
          refine ⟨fun d => ?_, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          exact Nat.lt_irrefl _ (w _ d).1
        · rw [upd_ne _ _ c] at hx he; exact valid_tk (I.live x hx e he)
      · intro x y hxy hx hy a ha b hb hm ho
        by_cases cx : x = n
        · subst cx; have cy : y ≠ x := fun q => hxy q.symm
          rw [upd_same] at ha; rw [upd_ne _ _ cy] at hy hb; simp at ha; subst ha
          exact fresh y cy hy b hb ho.1.symm
        · rw [upd_ne _ _ cx] at hx ha
          by_cases cy : y = n
          · subst cy; rw [upd_same] at hb; simp at hb; subst hb
            exact fresh x cx (by omega) a ha ho.1
          · rw [upd_ne _ _ cy] at hy hb; exact I.sep x y hxy hx hy a ha b hb hm ho
      · intro x hx
        by_cases c : x = n
        · subst c; rw [upd_same]; intro a ha b hb _ _; simp at ha hb; rw [ha, hb]
        · rw [upd_ne _ _ c] at hx ⊢; exact I.wf x hx
    have B2 : ∀ x, n+1 ≤ x → upd G n 2 x = 0 := by
      intro x hx; rw [upd_ne _ _ (by omega)]; exact B x (by omega)
    have r := ih _ _ _ _ _ _ ob I2 w.tk B2
    revert r
    show Good _ _ _ _ (eval body k (n+1) (tk h) _ _) → _
    change _ → Good _ _ _ _ (match eval body k (n+1) (tk h) _ _ with
      | .ok h1 v => _ | r => r)
    cases eval body k (n+1) (tk h) (upd E n [(⟨h.next, [], h.next⟩, true)]) _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v =>
      intro ⟨q, w1⟩
      have C : Cover G E R v := by
        intro e he
        obtain ⟨a, ha, hl, e0, he0, hx, hm⟩ := q.cover e he
        have c := hn a ha
        rw [upd_ne _ _ c] at hl he0
        exact ⟨a, ha, hl, e0, he0, hx, hm⟩
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, ?_, ?_, C, q.wf⟩, ?_⟩
      · intro s vs
        rcases q.frame s (valid_tk vs) with v1 | ⟨x, hx, r, hr, ho, hs⟩
        · exact .inl ⟨fun d => d.elim v1.1 (Nat.ne_of_lt vs.2.1), v1.2⟩
        · by_cases c : x = n
          · subst c; rw [upd_same] at hr; simp at hr; subst hr
            exact absurd ho.1.symm (Nat.ne_of_lt vs.2.1)
          · rw [upd_ne _ _ c] at hx hr; exact .inr ⟨x, hx, r, hr, ho, hs⟩
      · intro e he
        obtain ⟨a, ha, hl, e0, he0, hx, _⟩ := C e he
        have ne := fresh a.1 (hn a ha) (Nat.le_trans (lvl_pos _) hl) e0 he0
        exact ⟨fun d => d.elim (q.live e he).1 (fun d => ne (hx.1.trans d)), (q.live e he).2⟩
      · intro s d
        rcases d with d | d
        · exact ⟨(w1 s d).1, (w1 s d).2.imp id (fun q s' hs => .inl (q s' hs))⟩
        · exact ⟨by rw [d]; exact q.mono, .inr (fun s' hs => .inr (hs.trans d))⟩
  | @parts _ _ x m _ Rb hl ob =>
    have hp : ∀ a ∈ [(x, m)], lvl a.2 ≤ G a.1 := by intro a ha; simp at ha; subst ha; exact hl
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    have nx : h.next = (claim h E [(x, m)]).next := rfl
    rw [nx]
    generalize claim h E [(x, m)] = h at *
    have hx1 := Nat.le_trans (lvl_pos _) hl
    have cv (suf) := retag_cover (suf := suf) (R := [(x, m)]) I hl (by simp)
    have lv (suf) := retag_live (m := m) (suf := suf) w (I.live x hx1)
    have dis : ∀ p q : Bool, p ≠ q → ∀ a ∈ retag h.next m [p] (E x),
        ∀ b ∈ retag h.next m [q] (E x), a.2 = true → ¬ ovl a.1 b.1 := by
      intro p q hpq a ha b hb hm ho
      obtain ⟨a0, ha0, rfl⟩ := mem_retag.1 ha
      obtain ⟨b0, hb0, rfl⟩ := mem_retag.1 hb
      simp at hm
      have := I.wf x hx1 a0 ha0 b0 hb0 hm.1 (ovl_suf ho)
      subst this
      rcases ho.2 with c | c
      · exact hpq (snoc_inj c)
      · exact hpq (snoc_inj c).symm
    have I2 : Inv (upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m))
        (upd (upd E n (retag h.next m [false] (E x))) (n+1) (retag h.next m [true] (E x))) (tk h) := by
      have nn : n ≠ n+1 := by omega
      refine Inv.binds (R := [(x, m)]) (fun y => y = n ∨ y = n+1) I.tk ?_ ?_ ?_ ?_ ?_
      · intro y c _
        have c1 : y ≠ n := fun q => c (.inl q)
        have c2 : y ≠ n+1 := fun q => c (.inr q)
        rw [upd_ne _ _ c2, upd_ne _ _ c1, upd_ne _ _ c2, upd_ne _ _ c1]; exact ⟨Nat.le_refl _, rfl⟩
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact cv _
        · rw [upd_same]; exact cv _
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact lv _
        · rw [upd_same]; exact lv _
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact retag_wf (I.wf x hx1)
        · rw [upd_same]; exact retag_wf (I.wf x hx1)
      · rintro y z (c | c) (d | d) hyz _ _ <;> subst c
        · exact absurd d.symm hyz
        · subst d; rw [upd_ne _ _ nn, upd_same, upd_same]; exact dis _ _ (by decide)
        · subst d; rw [upd_same, upd_ne _ _ nn, upd_same]; exact dis _ _ (by decide)
        · exact absurd d.symm hyz
    have B2 : ∀ y, n+2 ≤ y → upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m) y = 0 := by
      intro y hy; rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]
      have := freeze_le G [(x, m)] y; rw [B y (by omega)] at this; omega
    have r := ih _ _ _ _ _ _ ob I2 w.tk B2
    revert r
    change _ → Good _ _ _ _ (eval body k (n+2) (tk h) _ _)
    cases eval body k (n+2) (tk h) _ _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h2 v2 =>
      intro ⟨q, w2⟩
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, (Frame.tk _ _ _).chain q.frame ?_, q.live, ?_, q.wf⟩, w2⟩
      · intro y s hy k
        by_cases c2 : y = n+1
        · subst c2; rw [upd_same] at k; exact kills_cover (cv _) k
        · rw [upd_ne _ _ c2] at hy k
          by_cases c1 : y = n
          · subst c1; rw [upd_same] at k; exact kills_cover (cv _) k
          · rw [upd_ne _ _ c1] at hy k; exact ⟨y, Nat.le_trans hy (freeze_le _ _ _), k⟩
      · have xn : x < n := by
          rcases Nat.lt_or_ge x n with l | l
          · exact l
          · have := B x l; omega
        have C1 : Cover (upd G n 2) (upd E n (retag h.next m [false] (E x))) [(x, m)]
            (retag h.next m [true] (E x)) := by
          intro e he
          obtain ⟨a, ha, hla, e0, he0, t⟩ := cv [true] e he
          have ax : a.1 ≠ n := by simp at ha; subst ha; exact Nat.ne_of_lt xn
          exact ⟨a, ha, by rw [upd_ne _ _ ax]; exact hla, e0, by rw [upd_ne _ _ ax]; exact he0, t⟩
        have C2 := Cover.leave C1 (fun y c => by
          rw [upd_ne _ _ c]
          by_cases d : y = n
          · subst d; rw [upd_same, upd_same]; cases m <;> simp [lvl]
          · rw [upd_ne _ _ d, upd_ne _ _ d]; exact freeze_le _ _ _) q.cover
        exact Cover.leave (cv [false]) (fun y c => by rw [upd_ne _ _ c]; exact Nat.le_refl _) C2
  | choice oa ob =>
    simp only [eval]
    have I' : Inv G E { h with tick := h.tick + 1 } := ⟨I.live, I.sep, I.wf⟩
    split
    · have r := ih _ _ _ _ _ _ oa I' w B
      revert r
      cases eval body k n { h with tick := h.tick + 1 } E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨q.mono, q.frame, q.live, fun e he => ?_, q.wf⟩, w2⟩
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_left _ ha, r⟩
    · have r := ih _ _ _ _ _ _ ob I' w B
      revert r
      cases eval body k n { h with tick := h.tick + 1 } E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨q.mono, q.frame, q.live, fun e he => ?_, q.wf⟩, w2⟩
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_right _ ha, r⟩
  | @call _ _ f xs hp hs hm =>
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    have nx : h.next = (claim h E xs).next := rfl
    rw [nx]
    generalize claim h E xs = h at *
    have len : (S f).modes.length = xs.length := by rw [← hm]; simp
    have st : ∀ i, 1 ≤ start (S f).modes i →
        ∃ b, xs[i]? = some b ∧ start (S f).modes i = lvl b.2 ∧ params E h.next xs i = argVal E h.next b := by
      intro i hi
      unfold start at hi ⊢; unfold params
      rw [← hm, List.getElem?_map] at hi ⊢
      cases q : xs[i]? with
      | none => rw [q] at hi; simp at hi
      | some b => exact ⟨b, rfl, rfl, rfl⟩
    have cv : ∀ i, 1 ≤ start (S f).modes i → Cover G E xs (params E h.next xs i) := by
      intro i hi
      obtain ⟨b, hb, _, pb⟩ := st i hi
      rw [pb]; exact retag_cover I (hp b (List.mem_of_getElem? hb)) (List.mem_of_getElem? hb)
    have I2 : Inv (start (S f).modes) (params E h.next xs) (tk h) := by
      refine Inv.binds (R := xs) (fun i => 1 ≤ start (S f).modes i) I.tk
        (fun i c d => absurd d c) cv ?_ ?_ ?_
      · intro i hi
        obtain ⟨b, hb, _, pb⟩ := st i hi
        rw [pb]
        exact retag_live w (I.live b.1 (Nat.le_trans (lvl_pos _) (hp b (List.mem_of_getElem? hb))))
      · intro i hi
        obtain ⟨b, hb, _, pb⟩ := st i hi
        rw [pb]
        exact retag_wf (I.wf b.1 (Nat.le_trans (lvl_pos _) (hp b (List.mem_of_getElem? hb))))
      · intro i j hi hj hij _ _ a ha b hb hma ho
        obtain ⟨c, hc, _, pc⟩ := st i hi
        obtain ⟨d, hd, _, pd⟩ := st j hj
        rw [pc] at ha; rw [pd] at hb
        exact hij (args_sep I hp hs hc hd ha hb hma ho).1
    obtain ⟨Rf, of, sub⟩ := H f
    rw [len] at of
    have B2 : ∀ i, xs.length ≤ i → start (S f).modes i = 0 := by
      intro i hi; unfold start; rw [List.getElem?_eq_none (by omega)]
    have r := ih _ _ _ _ _ _ of I2 w.tk B2
    revert r
    change _ → Good _ _ _ _ (eval body k xs.length (tk h) _ _)
    cases eval body k xs.length (tk h) (params E h.next xs) (body f) with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h2 v2 =>
      intro ⟨q, w2⟩
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, (Frame.tk _ _ _).chain q.frame ?_, q.live, ?_, q.wf⟩, w2⟩
      · intro i s hi k; exact kills_cover (cv i (by omega)) k
      · intro e he
        obtain ⟨a, ha, hl, e0, he0, hx, hmm⟩ := q.cover e he
        obtain ⟨b, hb, _, pb⟩ := st a.1 (Nat.le_trans (lvl_pos _) hl)
        rw [pb] at he0
        obtain ⟨e1, he1, rfl⟩ := mem_retag.1 he0
        obtain ⟨c, hc, c1, c2⟩ := sub a ha
        have pp := hp b (List.mem_of_getElem? hb)
        have older := (I.live b.1 (Nat.le_trans (lvl_pos _) pp) e1 he1).2.2
        refine ⟨(b.1, c.2 && b.2), ?_, Nat.le_trans (lvl_and _ _) pp, e1, he1, ?_, ?_⟩
        · simp only [callRoots, List.mem_flatMap]
          exact ⟨c, hc, by rw [c1, hb]; simp⟩
        · have p0 : e1.1.path <+: e.1.path := (List.prefix_append _ _).trans hx.2.1
          exact ⟨hx.1, p0, Nat.le_trans (Nat.le_of_lt older) hx.2.2⟩
        · intro z; obtain ⟨z1, z2⟩ := hmm z; simp at z2
          exact ⟨by simp [c2 z1, z2.2], z2.1⟩

/-! ## Whole programs -/

def h0 (coin : Nat → Bool) : Heap := ⟨fun _ => False, 0, coin, 0⟩

theorem program_safe (S body) (H : ∀ f, FnOk S body f) {e R} (O : Ok S 0 (fun _ => 0) e R)
    (k coin) : eval body k 0 (h0 coin) (fun _ => []) e ≠ .fault := by
  have r := sound S body H k 0 (fun _ => 0) (fun _ => []) e R (h0 coin) O
    ⟨fun x h => absurd h (by omega), fun x _ _ h => absurd h (by omega),
      fun x h => absurd h (by omega)⟩ (fun _ d => d.elim) (fun _ _ => rfl)
  intro q; rw [q] at r; exact r

/-! ## A read-only result of a `mut` parameter

`fn word(r: mut reader) -> str from r`: the argument is passed by `mut`, and `from` gives back a read. The call is over, so its
roots are held in the mode of the result: the caller may read `r` beside it, and may not write it. -/

def wordSig : Sig := ⟨[true], [(0, false)]⟩
/-- Changes its parameter, then returns a view of it. -/
def wordBody : Expr := .seq (.write 0) (.refs [(0, false)])

theorem word_ok (S body) (f : Nat) (hs : S f = wordSig) (hb : body f = wordBody) : FnOk S body f := by
  refine ⟨[(0, false)], ?_, ?_⟩
  · rw [hs, hb]
    refine .seq (.write (by simp [start, wordSig, lvl])) (.refs ?_ ?_)
    · intro a ha; simp at ha; subst ha; simp [start, wordSig, lvl]
    · intro i j a b hi hj _ hm
      have := List.mem_of_getElem? hi; simp at this; subst this; simp at hm
  · intro a ha; rw [hs]; exact ⟨a, by simpa [wordSig] using ha, rfl, id⟩

theorem word_roots : callRoots wordSig.frm [(0, true)] = [(0, false)] := rfl

/-- `let a = word(mut r)`, then `r` and `a` are both read: accepted, so `program_safe` covers it. -/
theorem read_beside_result (S : Nat → Sig) (f : Nat) (hs : S f = wordSig) :
    Ok S 0 (fun _ => 0) (.own (.letE (.call f [(0, true)]) (.seq (.read 0) (.read 1)))) [] := by
  have c : Ok S 1 (upd (fun _ => 0) 0 2) (.call f [(0, true)]) [(0, false)] := by
    have := Ok.call (S := S) (n := 1) (G := upd (fun _ => 0) 0 2) (f := f) (xs := [(0, true)])
      (by intro a ha; simp at ha; subst ha; simp [upd, lvl])
      (by intro i j a b hi hj _ _
          have hi := (List.getElem?_eq_some_iff.1 hi).1; have hj := (List.getElem?_eq_some_iff.1 hj).1
          simp at hi hj; omega)
      (by rw [hs]; rfl)
    rw [hs, word_roots] at this; exact this
  have r : Ok S 2 (upd (freeze (upd (fun _ => 0) 0 2) [(0, false)]) 1 2) (.seq (.read 0) (.read 1)) [] :=
    .seq (.read (by simp [upd, freeze])) (.read (by simp [upd]))
  exact .own (.letE c r) (by simp)

/-- Writing `r` there is not accepted. -/
theorem no_write_beside_result (S : Nat → Sig) (R) :
    ¬ Ok S 2 (upd (freeze (upd (fun _ => 0) 0 2) [(0, false)]) 1 2) (.write 0) R := by
  intro h; cases h with | write h => simp [upd, freeze] at h

/-! ## Deciding the rules

`check` computes what `Ok` states, for `tools/roots.py`, which asks it about random programs. -/

/-- Whether `G` allows each of `xs` in its mode. -/
def may (G : Ctx) (xs : Args) : Bool := xs.all fun a => decide (lvl a.2 ≤ G a.1)

def sepB (xs : Args) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j =>
    match xs[i]?, xs[j]? with
    | some a, some b => !(a.1 == b.1 && a.2) || i == j
    | _, _ => true

theorem may_iff {G xs} : may G xs = true ↔ ∀ a ∈ xs, lvl a.2 ≤ G a.1 := by simp [may]

theorem sepB_iff {xs} : sepB xs = true ↔ Sep xs := by
  simp only [sepB, List.all_eq_true, List.mem_range]
  constructor
  · intro h i j a b hi hj he hm
    have x := h i (List.getElem?_eq_some_iff.1 hi).1 j (List.getElem?_eq_some_iff.1 hj).1
    rw [hi, hj] at x
    simpa [he, hm] using x
  · intro h i _ j _
    split
    · rename_i a b hi hj
      cases c : (a.1 == b.1 && a.2)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at c
        simp [h i j a b hi hj c.1 c.2]
    · rfl

def check (S : Nat → Sig) : Nat → Ctx → Expr → Option Args
  | _, G, .refs xs => if may G xs && sepB xs then some xs else none
  | _, G, .read x => if 1 ≤ G x then some [] else none
  | _, G, .write x => if 2 ≤ G x then some [] else none
  | n, G, .seq a b => (check S n G a).bind fun _ => check S n G b
  | n, G, .letE a b => (check S n G a).bind fun Ra => (check S (n+1) (upd (freeze G Ra) n 2) b).map (leave n Ra)
  | n, G, .own b => (check S (n+1) (upd G n 2) b).bind fun Rb => if Rb.all (·.1 != n) then some Rb else none
  | n, G, .parts x m b =>
    if lvl m ≤ G x then
      (check S (n+2) (upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m)) b).map
        fun Rb => leave n [(x, m)] (leave (n+1) [(x, m)] Rb)
    else none
  | n, G, .choice a b => (check S n G a).bind fun Ra => (check S n G b).map (Ra ++ ·)
  | _, G, .call f xs =>
    if may G xs && sepB xs && xs.map (·.2) == (S f).modes then some (callRoots (S f).frm xs) else none

theorem check_of_ok {S n G e R} (h : Ok S n G e R) : check S n G e = some R := by
  induction h with
  | refs p s => simp [check, may_iff.2 p, sepB_iff.2 s]
  | read h => simp [check, h]
  | write h => simp [check, h]
  | seq _ _ a b => simp [check, a, b]
  | letE _ _ a b => simp [check, a, b]
  | own _ h b =>
    have c : (_ : Args).all (·.1 != _) = true := List.all_eq_true.2 fun a m => bne_iff_ne.2 (h a m)
    simp only [check, b, Option.bind_some, c, ite_true]
  | parts h _ b => simp [check, h, b]
  | choice _ _ a b => simp [check, a, b]
  | call p s m => simp [check, may_iff.2 p, sepB_iff.2 s, m]

theorem ok_of_check {S} : ∀ {e n G R}, check S n G e = some R → Ok S n G e R := by
  intro e
  induction e with
  | refs xs =>
    intro n G R h
    simp only [check] at h; split at h
    · rename_i c; simp only [Bool.and_eq_true] at c; cases h; exact .refs (may_iff.1 c.1) (sepB_iff.1 c.2)
    · cases h
  | read x =>
    intro n G R h
    simp only [check] at h; split at h
    · cases h; exact .read ‹_›
    · cases h
  | write x =>
    intro n G R h
    simp only [check] at h; split at h
    · cases h; exact .write ‹_›
    · cases h
  | seq a b iha ihb =>
    intro n G R h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨_, x, y⟩ := h; exact .seq (iha x) (ihb y)
  | letE a b iha ihb =>
    intro n G R h
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, x, _, y, rfl⟩ := h; exact .letE (iha x) (ihb y)
  | own b ih =>
    intro n G R h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨Rb, x, y⟩ := h
    split at y
    · rename_i c; cases y
      exact .own (ih x) fun a m => bne_iff_ne.1 (List.all_eq_true.1 c a m)
    · cases y
  | parts x m b ih =>
    intro n G R h
    simp only [check] at h; split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, y, rfl⟩ := h; exact .parts ‹_› (ih y)
    · cases h
  | choice a b iha ihb =>
    intro n G R h
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, x, _, y, rfl⟩ := h; exact .choice (iha x) (ihb y)
  | call f xs =>
    intro n G R h
    simp only [check] at h; split at h
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; cases h
      exact .call (may_iff.1 c.1.1) (sepB_iff.1 c.1.2) c.2
    · cases h

/-- The procedure agrees with the rules. -/
theorem check_iff {S n G e R} : check S n G e = some R ↔ Ok S n G e R := ⟨ok_of_check, check_of_ok⟩

def fnOkB (S : Nat → Sig) (body : Nat → Expr) (f : Nat) : Bool :=
  match check S (S f).modes.length (start (S f).modes) (body f) with
  | some R => R.all fun a => (S f).frm.any fun b => b.1 == a.1 && (!a.2 || b.2)
  | none => false

theorem fnOkB_iff {S body f} : fnOkB S body f = true ↔ FnOk S body f := by
  have sub : ∀ R : Args, (R.all fun a => (S f).frm.any fun b => b.1 == a.1 && (!a.2 || b.2)) = true ↔
      ∀ a ∈ R, ∃ b ∈ (S f).frm, b.1 = a.1 ∧ (a.2 = true → b.2 = true) := by
    intro R
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine forall_congr' fun a => forall_congr' fun _ => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases a.2 <;> cases b.2 <;> simp
  unfold fnOkB FnOk
  constructor
  · intro h
    split at h
    · rename_i R e; exact ⟨R, ok_of_check e, (sub R).1 h⟩
    · cases h
  · intro ⟨R, o, s⟩
    rw [check_of_ok o]; exact (sub R).2 s

/-- A whole program as a list of functions, each with its signature and body, and what runs first. -/
def sigs (fns : List (Sig × Expr)) (f : Nat) : Sig := (fns[f]?.map (·.1)).getD ⟨[], []⟩
def bodies (fns : List (Sig × Expr)) (f : Nat) : Expr := (fns[f]?.map (·.2)).getD (.refs [])
def accepts (fns : List (Sig × Expr)) (e : Expr) : Bool :=
  (List.range fns.length).all (fnOkB (sigs fns) (bodies fns)) && (check (sigs fns) 0 (fun _ => 0) e).isSome

theorem accepts_safe {fns e} (h : accepts fns e = true) (k coin) :
    eval (bodies fns) k 0 (h0 coin) (fun _ => []) e ≠ .fault := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  obtain ⟨hf, R, m⟩ := h
  refine program_safe (sigs fns) (bodies fns) (fun f => ?_) (ok_of_check m) k coin
  by_cases c : f < fns.length
  · exact fnOkB_iff.1 (hf f c)
  · have s : sigs fns f = ⟨[], []⟩ := by simp [sigs, List.getElem?_eq_none (Nat.le_of_not_lt c)]
    have b : bodies fns f = .refs [] := by simp [bodies, List.getElem?_eq_none (Nat.le_of_not_lt c)]
    refine ⟨[], ?_, by simp⟩
    rw [s, b]
    exact .refs (by simp) (by intro i j a b hi; simp at hi)

end Roots

#print axioms Roots.program_safe
#print axioms Roots.word_ok
#print axioms Roots.read_beside_result
#print axioms Roots.no_write_beside_result
#print axioms Roots.check_iff
#print axioms Roots.accepts_safe
