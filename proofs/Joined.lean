/-
  Joined.lean: ROOTS and TASKS in one model.

  Roots.lean proves that references stay valid across calls, closures and `match`, but runs one
  thing at a time. Freeze.lean proves that holds survive interleaved tasks, but has no functions
  that return references. Here a function may open a nursery, its tasks may call functions and open
  nurseries of their own, and any of those functions may return references.

  A run of an expression is the list of heap steps it takes, each a pair (before, after). Between
  two of its steps other tasks may change the heap. `par` interleaves the steps of two tasks in any
  order. A run may stop anywhere, so programs that never finish are covered too. `iso` runs a part
  that may trap at any moment. All that it made is gone then, and whoever called it goes on.
  The rest of the model is that of Roots.lean. New objects carry the name of the task that made them.
-/
namespace Joined

abbrev Obj := Nat × List Bool              -- a serial number and the task that made it

structure Ref where
  obj : Obj
  path : List Bool
  stamp : Nat

abbrev Val := List (Ref × Bool)            -- true = mut
abbrev Env := Nat → Val
abbrev Ctx := Nat → Nat                    -- 0 nothing, 1 read, 2 mut
abbrev Args := List (Nat × Bool)           -- a variable and the mode it is passed or held in

inductive Expr where
  | refs   (xs : Args)
  | read   (x : Nat)
  | write  (x : Nat)
  | seq    (a b : Expr)
  | letE   (a b : Expr)
  | own    (b : Expr)
  | parts  (x : Nat) (m : Bool) (b : Expr)
  | choice (a b : Expr)
  | call   (f : Nat) (xs : Args)
  | rep    (a : Expr)                      -- a loop: `a`, any number of times
  | par    (a b : Expr)                    -- a nursery: both run, interleaved; ends when both have
  | many   (a : Expr)                      -- a loop that spawns `a` any number of times
  | iso    (a : Expr)                      -- an isolate: `a` ends, or traps at any moment, and all it made is dropped

structure Sig where
  modes : List Bool
  frm   : Args

structure Heap where
  dead : Ref → Prop
  next : Nat

/-- Same object, and one place contains the other. -/
def ovl (a b : Ref) : Prop := a.obj = b.obj ∧ (a.path <+: b.path ∨ b.path <+: a.path)
def valid (h : Heap) (r : Ref) : Prop := ¬ h.dead r ∧ r.obj.1 < h.next ∧ r.stamp < h.next
def kills (v : Val) (s : Ref) : Prop := ∃ r, (r, true) ∈ v ∧ ovl r s ∧ r.stamp < s.stamp
def retag (t : Nat) (m : Bool) (suf : List Bool) (v : Val) : Val :=
  v.map fun e => (⟨e.1.obj, e.1.path ++ suf, t⟩, e.2 && m)
def upd {α} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun n => if n = x then v else f n
def argVal (E : Env) (t : Nat) (a : Nat × Bool) : Val := retag t a.2 [] (E a.1)
def params (E : Env) (t : Nat) (xs : Args) : Env :=
  fun i => match xs[i]? with | some a => argVal E t a | none => []
def good (h : Heap) (E : Env) (xs : Args) : Prop := ∀ a ∈ xs, ∀ e ∈ E a.1, valid h e.1
def claim (h : Heap) (E : Env) (xs : Args) : Heap :=
  { h with dead := fun s => h.dead s ∨ ((∃ a ∈ xs, a.2 = true ∧ kills (E a.1) s) ∧ s.stamp < h.next) }
def tk (h : Heap) : Heap := { h with next := h.next + 1 }
def drop (h : Heap) (o : Obj) : Heap := { h with dead := fun s => h.dead s ∨ s.obj = o }

/-- Everything that task `t` made since the serial number `m`, and that its own tasks did. -/
def sweep (h : Heap) (t : List Bool) (m : Nat) : Heap :=
  { h with dead := fun s => h.dead s ∨ (t <+: s.obj.2 ∧ m ≤ s.obj.1 ∧ s.obj.1 < h.next) }

/-! ## Running -/

inductive Out where
  | stop | fault | val (v : Val)

abbrev Trace := List (Heap × Heap)

inductive Mix : Trace → Trace → Trace → Prop where
  | nil : Mix [] [] []
  | left {s a b t} : Mix a b t → Mix (s :: a) b (s :: t)
  | right {s a b t} : Mix a b t → Mix a (s :: b) (s :: t)

/-- A nursery faults if either side does, and finishes only when both have. -/
inductive Both : Out → Out → Out → Prop where
  | faultL {o} : Both .fault o .fault
  | faultR {o} : Both o .fault .fault
  | val {v w} : Both (.val v) (.val w) (.val [])
  | stop {o p} : Both o p .stop

/-- `Run body t n E e tr o`: task `t` runs `e`, taking the steps `tr` and ending with `o`. -/
inductive Run (body : Nat → Expr) : List Bool → Nat → Env → Expr → Trace → Out → Prop where
  | stop {t n E e} : Run body t n E e [] .stop
  | refs {t n E xs h} : good h E xs →
      Run body t n E (.refs xs) [(h, tk (claim h E xs))] (.val (xs.flatMap (argVal E h.next)))
  | refsF {t n E xs h} : ¬ good h E xs → Run body t n E (.refs xs) [(h, h)] .fault
  | read {t n E x h} : good h E [(x, false)] → Run body t n E (.read x) [(h, h)] (.val [])
  | readF {t n E x h} : ¬ good h E [(x, false)] → Run body t n E (.read x) [(h, h)] .fault
  | write {t n E x h} : good h E [(x, true)] →
      Run body t n E (.write x) [(h, claim h E [(x, true)])] (.val [])
  | writeF {t n E x h} : ¬ good h E [(x, true)] → Run body t n E (.write x) [(h, h)] .fault
  | seq {t n E a b r s v o} : Run body t n E a r (.val v) → Run body t n E b s o →
      Run body t n E (.seq a b) (r ++ s) o
  | seqX {t n E a b r o} : Run body t n E a r o → (∀ v, o ≠ .val v) → Run body t n E (.seq a b) r o
  | letE {t n E a b r s v o} : Run body t n E a r (.val v) → Run body t (n+1) (upd E n v) b s o →
      Run body t n E (.letE a b) (r ++ s) o
  | letX {t n E a b r o} : Run body t n E a r o → (∀ v, o ≠ .val v) → Run body t n E (.letE a b) r o
  | own {t n E b h r v h'} :
      Run body t (n+1) (upd E n [(⟨(h.next, t), [], h.next⟩, true)]) b r (.val v) →
      Run body t n E (.own b) ((h, tk h) :: (r ++ [(h', drop h' (h.next, t))])) (.val v)
  | ownX {t n E b h r o} :
      Run body t (n+1) (upd E n [(⟨(h.next, t), [], h.next⟩, true)]) b r o →
      Run body t n E (.own b) ((h, tk h) :: r) (match o with | .val _ => .stop | o => o)
  | parts {t n E x m b h r o} : good h E [(x, m)] →
      Run body t (n+2) (upd (upd E n (retag h.next m [false] (E x))) (n+1)
        (retag h.next m [true] (E x))) b r o →
      Run body t n E (.parts x m b) ((h, tk (claim h E [(x, m)])) :: r) o
  | partsF {t n E x m b h} : ¬ good h E [(x, m)] → Run body t n E (.parts x m b) [(h, h)] .fault
  | left {t n E a b r o} : Run body t n E a r o → Run body t n E (.choice a b) r o
  | right {t n E a b r o} : Run body t n E b r o → Run body t n E (.choice a b) r o
  | call {t n E f xs h r o} : good h E xs →
      Run body t xs.length (params E h.next xs) (body f) r o →
      Run body t n E (.call f xs) ((h, tk (claim h E xs)) :: r) o
  | callF {t n E f xs h} : ¬ good h E xs → Run body t n E (.call f xs) [(h, h)] .fault
  | rep0 {t n E a} : Run body t n E (.rep a) [] (.val [])
  | repS {t n E a r o} : Run body t n E (.seq a (.rep a)) r o → Run body t n E (.rep a) r o
  | par {t n E a b r s q o p w} : Run body (t ++ [false]) n E a r o → Run body (t ++ [true]) n E b s p →
      Mix r s q → Both o p w → Run body t n E (.par a b) q w
  | many0 {t n E a} : Run body t n E (.many a) [] (.val [])
  | manyS {t n E a r o} : Run body t n E (.par a (.many a)) r o → Run body t n E (.many a) r o

  /- `o` is `stop` where `a` trapped, with whatever its tasks had done by then. The caller goes on. -/
  | iso {t n E a h r o h'} : Run body t n E a r o → o ≠ .fault →
      Run body t n E (.iso a) ((h, h) :: (r ++ [(h', sweep h' t h.next)])) (.val [])
  | isoX {t n E a h r o} : Run body t n E a r o →
      Run body t n E (.iso a) ((h, h) :: r) (match o with | .val _ => .stop | o => o)

/-! ## The rules: those of Roots.lean, with a rule each for loops and nurseries -/

def lvl (m : Bool) : Nat := if m then 2 else 1

open Classical in
/-- What is left of each variable while the roots `R` are held. -/
noncomputable def freeze (G : Ctx) (R : Args) : Ctx := fun x =>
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
  | rep {n G a Ra} : Ok S n G a Ra → Ok S n G (.rep a) []
  /- What one task may mutate, no other task may touch. No reference leaves a nursery. -/
  | par {n G Ga Gb a b Ra Rb} : (∀ x, Ga x ≤ G x) → (∀ x, Gb x ≤ G x) →
      (∀ x, 2 ≤ Ga x → Gb x = 0) → (∀ x, 2 ≤ Gb x → Ga x = 0) →
      Ok S n Ga a Ra → Ok S n Gb b Rb → Ok S n G (.par a b) []
  | many {n G Ga a Ra} : (∀ x, Ga x ≤ G x) → (∀ x, Ga x ≤ 1) → Ok S n Ga a Ra → Ok S n G (.many a) []

  /- It only reads what it is lent, and gives back no reference. -/
  | iso {n G a Ra} : Ok S n (fun x => min (G x) 1) a Ra → Ok S n G (.iso a) []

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
    · simp only [Joined.leave, List.mem_flatMap]
      exact ⟨a, ha, by rw [ite_eq_left c, List.mem_map]; exact ⟨b, hb, rfl⟩⟩
    · intro q; obtain ⟨q1, q2⟩ := hm q; obtain ⟨q3, q4⟩ := hm' q2
      exact ⟨by simp [q1, q3], q4⟩
  · rw [upd_ne _ _ c] at he0
    refine ⟨a, ?_, Nat.le_trans hl (hG _ c), e0, he0, hx, hm⟩
    simp only [Joined.leave, List.mem_flatMap]
    exact ⟨a, ha, by simp [c]⟩

/-! ## Fresh references -/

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
def HW (h : Heap) : Prop := ∀ s, h.dead s → s.obj.1 < h.next ∧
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


/-! ## What a step may kill, and what a task relies on -/

/-- A step that kills only references in `W`. -/
structure Only (W : Ref → Prop) (h h' : Heap) : Prop where
  mono : h.next ≤ h'.next
  hw   : HW h → HW h'
  keep : ∀ s, valid h s → valid h' s ∨ W s

/-- What task `t` may kill: what it may write, and objects it made after `N`. -/
def May (t : List Bool) (N : Nat) (G : Ctx) (E : Env) (s : Ref) : Prop :=
  (∃ x, 2 ≤ G x ∧ kills (E x) s) ∨ (t <+: s.obj.2 ∧ N ≤ s.obj.1)

/-- What task `t` counts on: everything it can see, parts of that, and objects it made. -/
def Held (t : List Bool) (N : Nat) (G : Ctx) (E : Env) (s : Ref) : Prop :=
  (∃ x, 1 ≤ G x ∧ ∃ e ∈ E x, ext e.1 s) ∨ (t <+: s.obj.2 ∧ N ≤ s.obj.1)

structure St (N : Nat) (G : Ctx) (E : Env) (h : Heap) : Prop where
  inv : Inv G E h
  hw  : HW h
  nx  : N ≤ h.next
  old : ∀ x, 1 ≤ G x → ∀ e ∈ E x, e.1.obj.1 < N

/-- The steps `tr` are safe from `h` on: IF the gaps before a step kill only `K`, THEN that step
    kills only `W`. At the end `Q` holds, and there is no fault. -/
def Sat (K W : Ref → Prop) (Q : Heap → Val → Prop) : Heap → Trace → Out → Prop
  | h, [], o => match o with
    | .stop => True
    | .fault => False
    | .val v => ∀ h', Only K h h' → Q h' v
  | h, (a, b) :: tr, o => Only K h a → Only W a b ∧ Sat K W Q b tr o

theorem Only.refl {K h} : Only K h h := ⟨Nat.le_refl _, id, fun _ v => .inl v⟩
theorem Only.trans {K a b c} (x : Only K a b) (y : Only K b c) : Only K a c :=
  ⟨Nat.le_trans x.mono y.mono, y.hw ∘ x.hw, fun s v => (x.keep s v).elim (y.keep s) .inr⟩
theorem Only.weak {K K' : Ref → Prop} {a b} (x : Only K a b) (f : ∀ s, K s → K' s) : Only K' a b :=
  ⟨x.mono, x.hw, fun s v => (x.keep s v).imp id (f s)⟩

theorem Sat.gap {K W Q h h' tr o} (s : Sat K W Q h tr o) (g : Only K h h') : Sat K W Q h' tr o := by
  cases tr with
  | nil => cases o with
    | stop => trivial
    | fault => exact s
    | val v => exact fun h2 g2 => s h2 (g.trans g2)
  | cons p tr => exact fun g2 => s (g.trans g2)

theorem Sat.weak {K W W' : Ref → Prop} {Q Q' : Heap → Val → Prop} {tr h o} (s : Sat K W Q h tr o)
    (f : ∀ s, W s → W' s) (q : ∀ h v, Q h v → Q' h v) : Sat K W' Q' h tr o := by
  induction tr generalizing h with
  | nil => cases o with
    | stop => trivial
    | fault => exact s
    | val v => exact fun h2 g2 => q _ _ (s h2 g2)
  | cons p tr ih => exact fun g => ⟨(s g).1.weak f, ih (s g).2⟩

theorem Sat.append {K W Q Q' v h r s o} (a : Sat K W Q h r (.val v))
    (b : ∀ h', Q h' v → Sat K W Q' h' s o) : Sat K W Q' h (r ++ s) o := by
  induction r generalizing h with
  | nil => exact b _ (a _ .refl)
  | cons p r ih => exact fun g => ⟨(a g).1, ih (a g).2⟩

theorem Sat.cut {K W Q Q' h r o} (a : Sat K W Q h r o) (n : ∀ v, o ≠ .val v) : Sat K W Q' h r o := by
  induction r generalizing h with
  | nil => cases o with
    | stop => trivial
    | fault => exact a
    | val v => exact absurd rfl (n v)
  | cons p r ih => exact fun g => ⟨(a g).1, ih (a g).2⟩

/-- Two tasks that each tolerate what the other may do are safe in every interleaving. -/
theorem Sat.mix {K Wa Wb Q1 Q2 Q r s q h o p w} (m : Mix r s q) (z : Both o p w) (hQ : ∀ h, Q h [])
    (a : Sat (fun x => K x ∨ Wb x) Wa Q1 h r o) (b : Sat (fun x => K x ∨ Wa x) Wb Q2 h s p) :
    Sat K (fun x => Wa x ∨ Wb x) Q h q w := by
  induction m generalizing h with
  | nil => cases z with
    | faultL => exact a
    | faultR => exact b
    | val => exact fun _ _ => hQ _
    | stop => trivial
  | left _ ih =>
    intro g
    have a' := a (g.weak fun _ => .inl)
    exact ⟨a'.1.weak fun _ => .inl,
      ih a'.2 (b.gap ((g.weak fun _ => .inl).trans (a'.1.weak fun _ => .inr)))⟩
  | right _ ih =>
    intro g
    have b' := b (g.weak fun _ => .inl)
    exact ⟨b'.1.weak fun _ => .inr,
      ih (a.gap ((g.weak fun _ => .inl).trans (b'.1.weak fun _ => .inr))) b'.2⟩

theorem ext_refl (r : Ref) : ext r r := ⟨rfl, List.prefix_refl _, Nat.le_refl _⟩

theorem St.gap {K t N G E h h'} (s : St N G E h) (safe : ∀ r, Held t N G E r → ¬ K r)
    (g : Only K h h') : St N G E h' :=
  ⟨⟨fun x hx e he => (g.keep _ (s.inv.live x hx e he)).elim id
      fun k => absurd k (safe _ (.inl ⟨x, hx, e, he, ext_refl _⟩)), s.inv.sep, s.inv.wf⟩,
    g.hw s.hw, Nat.le_trans s.nx g.mono, s.old⟩

theorem St.step {t N G E h h'} (s : St N G E h) (g : Only (May t N G E) h h') : St N G E h' := by
  refine ⟨⟨fun x hx e he => ?_, s.inv.sep, s.inv.wf⟩, g.hw s.hw, Nat.le_trans s.nx g.mono, s.old⟩
  rcases g.keep _ (s.inv.live x hx e he) with v | ⟨y, hy, r, hr, ho, hs⟩ | ⟨_, l⟩
  · exact v
  · exfalso
    by_cases c : y = x
    · subst c
      have := s.inv.wf y hx _ hr _ he rfl ho
      rw [← this] at hs; exact Nat.lt_irrefl _ hs
    · exact s.inv.sep y x c hy hx _ hr _ he rfl ho
  · exact absurd (s.old x hx e he) (Nat.not_lt.2 l)

/-- A task's own view stays sound to the end of its run. -/
theorem Sat.st {K t N G E Q h tr o} (a : Sat K (May t N G E) Q h tr o) (s : St N G E h)
    (safe : ∀ r, Held t N G E r → ¬ K r) :
    Sat K (May t N G E) (fun h v => Q h v ∧ St N G E h) h tr o := by
  induction tr generalizing h with
  | nil => cases o with
    | stop => trivial
    | fault => exact a
    | val v => exact fun h2 g => ⟨a h2 g, s.gap safe g⟩
  | cons p tr ih => exact fun g => ⟨(a g).1, ih (a g).2 ((s.gap safe g).step (a g).1)⟩

/-- What is known about a result. -/
structure Post (G : Ctx) (E : Env) (R : Args) (h : Heap) (v : Val) : Prop where
  live  : ∀ e ∈ v, valid h e.1
  cover : Cover G E R v
  wf    : Wf v

theorem Post.nil {G E R h} : Post G E R h [] := ⟨(by intro _ h; cases h), (by intro _ h; cases h), (by intro _ h; cases h)⟩

theorem Post.gap {K t N G E R h h' v} (p : Post G E R h v) (safe : ∀ r, Held t N G E r → ¬ K r)
    (g : Only K h h') : Post G E R h' v := by
  refine ⟨fun e he => (g.keep _ (p.live e he)).elim id fun k => absurd k (safe _ ?_), p.cover, p.wf⟩
  obtain ⟨a, _, hl, e0, he0, hx, _⟩ := p.cover e he
  exact .inl ⟨a.1, Nat.le_trans (lvl_pos _) hl, e0, he0, hx⟩

theorem claim_only {t N G E h} {xs : Args} (s : St N G E h) (hp : ∀ a ∈ xs, lvl a.2 ≤ G a.1) :
    Only (May t N G E) h (claim h E xs) := by
  refine ⟨Nat.le_refl _, fun w s' d => ?_, fun s' v => ?_⟩
  · rcases d with d | ⟨⟨a, ha, _, r, hr, ho, _⟩, l⟩
    · exact ⟨(w s' d).1, (w s' d).2.imp id (fun q s'' hs => .inl (q s'' hs))⟩
    · exact ⟨by rw [← ho.1]; exact (s.inv.live a.1 (Nat.le_trans (lvl_pos _) (hp a ha)) _ hr).2.1, .inl l⟩
  · by_cases c : ∃ a ∈ xs, a.2 = true ∧ kills (E a.1) s'
    · obtain ⟨a, ha, hm, k⟩ := c
      have := hp a ha; rw [hm] at this
      exact .inr (.inl ⟨a.1, this, k⟩)
    · exact .inl ⟨fun d => d.elim v.1 (fun q => c q.1), v.2⟩

theorem tk_only {K h} : Only K h (tk h) := ⟨Nat.le_succ _, HW.tk, fun _ v => .inl (valid_tk v)⟩

/-- One step, then a body whose variables are covered by ours. -/
theorem Held.cover {t N G E R G' E' s} (new : Nat → Prop)
    (old : ∀ x, ¬ new x → 1 ≤ G' x → 1 ≤ G x ∧ E' x = E x)
    (C : ∀ x, new x → 1 ≤ G' x → Cover G E R (E' x)) (k : Held t N G' E' s) : Held t N G E s := by
  rcases k with ⟨x, hx, e, he, xt⟩ | k
  · by_cases c : new x
    · obtain ⟨a, _, hl, e0, he0, hx', _⟩ := C x c hx e he
      exact .inl ⟨a.1, Nat.le_trans (lvl_pos _) hl, e0, he0, ext_trans hx' xt⟩
    · obtain ⟨o1, o2⟩ := old x c hx
      exact .inl ⟨x, o1, e, o2 ▸ he, xt⟩
  · exact .inr k

theorem May.cover {t N G E R G' E' s} (new : Nat → Prop)
    (old : ∀ x, ¬ new x → 2 ≤ G' x → 2 ≤ G x ∧ E' x = E x)
    (C : ∀ x, new x → 1 ≤ G' x → Cover G E R (E' x)) (k : May t N G' E' s) : May t N G E s := by
  rcases k with ⟨x, hx, k⟩ | k
  · by_cases c : new x
    · exact .inl (kills_cover (C x c (by omega)) k)
    · obtain ⟨o1, o2⟩ := old x c hx
      exact .inl ⟨x, o1, o2 ▸ k⟩
  · exact .inr k

theorem cover_old {N G E R h v} (s : St N G E h) (C : Cover G E R v) : ∀ e ∈ v, e.1.obj.1 < N := by
  intro e he
  obtain ⟨a, _, hl, e0, he0, hx, _⟩ := C e he
  rw [← hx.1]; exact s.old a.1 (Nat.le_trans (lvl_pos _) hl) e0 he0

theorem noprefix {t s : List Bool} (a : t ++ [false] <+: s) (b : t ++ [true] <+: s) : False := by
  have := List.prefix_of_prefix_length_le a b (by simp)
  exact absurd (snoc_inj this) (by decide)


theorem Sat.halt {K W Q Q' h r v} (a : Sat K W Q h r (.val v)) : Sat K W Q' h r .stop := by
  induction r generalizing h with
  | nil => trivial
  | cons p r ih => exact fun g => ⟨(a g).1, ih (a g).2⟩

/-- What an isolate may kill: only what it made. -/
def Made (t : List Bool) (N : Nat) (s : Ref) : Prop := t <+: s.obj.2 ∧ N ≤ s.obj.1

/-- Whether it ended or trapped, its steps and the sweep after them kill nothing that was there before. -/
theorem Sat.sweep {K Q G E R t n h h' r o} (a : Sat K (Made t n) Q h r o) (_ : o ≠ .fault) :
    Sat K (Made t n) (Post G E R) h (r ++ [(h', Joined.sweep h' t n)]) (.val []) := by
  induction r generalizing h with
  | nil =>
    refine fun _ => ⟨⟨Nat.le_refl _, fun w s d => ?_, fun s v => ?_⟩, fun _ _ => Post.nil⟩
    · rcases d with d | d
      · exact ⟨(w s d).1, (w s d).2.imp id (fun q s' hs => .inl (q s' hs))⟩
      · exact ⟨d.2.2, .inr (fun s' hs => .inr (by rw [hs]; exact d))⟩
    · by_cases c : t <+: s.obj.2 ∧ n ≤ s.obj.1
      · exact .inr c
      · exact .inl ⟨fun d => d.elim v.1 (fun d => c ⟨d.1, d.2.1⟩), v.2⟩
  | cons p r ih => exact fun g => ⟨(a g).1, ih (a g).2⟩

/-- Entering the block of a new owned variable. -/
theorem own_enter {t N n G E h} (s : St N G E h) (B : ∀ x, n ≤ x → G x = 0) :
    St (h.next + 1) (upd G n 2) (upd E n [(⟨(h.next, t), [], h.next⟩, true)]) (tk h) ∧
    (∀ x, n+1 ≤ x → upd G n 2 x = 0) ∧
    (∀ s', Held t (h.next + 1) (upd G n 2) (upd E n [(⟨(h.next, t), [], h.next⟩, true)]) s' → Held t N G E s') ∧
    (∀ s', May t (h.next + 1) (upd G n 2) (upd E n [(⟨(h.next, t), [], h.next⟩, true)]) s' → May t N G E s') := by
  have I := s.inv
  have w := s.hw
  have fresh : ∀ x, x ≠ n → 1 ≤ G x → ∀ e ∈ E x, e.1.obj ≠ (h.next, t) := fun x _ hx e he q => by
    have := (I.live x hx e he).2.1; rw [q] at this; exact Nat.lt_irrefl _ this
  refine ⟨⟨?_, w.tk, Nat.le_refl _, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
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
  · intro x hx e he
    by_cases c : x = n
    · subst c; rw [upd_same] at he; simp at he; subst he; exact Nat.lt_succ_self _
    · rw [upd_ne _ _ c] at hx he; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (s.old x hx e he) s.nx)
  · intro x hx; rw [upd_ne _ _ (by omega)]; exact B x (by omega)
  · rintro s' (⟨x, hx, e, he, xt⟩ | ⟨p, l⟩)
    · by_cases c : x = n
      · subst c; rw [upd_same] at he; simp at he; subst he
        exact .inr (by rw [← xt.1]; exact ⟨List.prefix_refl _, s.nx⟩)
      · rw [upd_ne _ _ c] at hx he; exact .inl ⟨x, hx, e, he, xt⟩
    · exact .inr ⟨p, by have := s.nx; omega⟩
  · rintro s' (⟨x, hx, r, hr, ho, hs⟩ | ⟨p, l⟩)
    · by_cases c : x = n
      · subst c; rw [upd_same] at hr; simp at hr; subst hr
        exact .inr (by rw [← ho.1]; exact ⟨List.prefix_refl _, s.nx⟩)
      · rw [upd_ne _ _ c] at hx hr; exact .inl ⟨x, hx, r, hr, ho, hs⟩
    · exact .inr ⟨p, by have := s.nx; omega⟩

/-! ## Soundness -/

theorem one {G : Ctx} {x m} (hx : lvl m ≤ G x) : ∀ a ∈ [(x, m)], lvl a.2 ≤ G a.1 := by
  intro a ha; simp at ha; subst ha; exact hx

/-- What runs in an isolate kills only what it made, however far it comes. -/
theorem iso_enter {t N n G E h R r o} {K : Ref → Prop} (s : St N G E h) (B : ∀ x, n ≤ x → G x = 0)
    (safe : ∀ s, Held t N G E s → ¬ K s)
    (ih : St h.next (fun x => min (G x) 1) E h → (∀ x, n ≤ x → min (G x) 1 = 0) →
      (∀ s, Held t h.next (fun x => min (G x) 1) E s → ¬ K s) →
      Sat K (May t h.next (fun x => min (G x) 1) E) (Post (fun x => min (G x) 1) E R) h r o) :
    Sat K (Made t h.next) (Post (fun x => min (G x) 1) E R) h r o ∧ N ≤ h.next := by
  have le : ∀ x k, k ≤ min (G x) 1 → k ≤ G x := fun x k h => Nat.le_trans h (Nat.min_le_left _ _)
  refine ⟨(ih ⟨⟨fun x hx => s.inv.live x (le x _ hx), fun x y c hx hy => s.inv.sep x y c (le x _ hx) (le y _ hy),
      fun x hx => s.inv.wf x (le x _ hx)⟩, s.hw, Nat.le_refl _, fun x hx e he => (s.inv.live x (le x _ hx) e he).2.1⟩
      (fun x hx => by rw [B x hx]; rfl) ?_).weak ?_ fun _ _ q => q, s.nx⟩
  · rintro s' (⟨x, hx, k⟩ | ⟨p, l⟩)
    · exact safe s' (.inl ⟨x, le x _ hx, k⟩)
    · exact safe s' (.inr ⟨p, Nat.le_trans s.nx l⟩)
  · rintro s' (⟨x, hx, _⟩ | k)
    · exact absurd (Nat.le_trans hx (Nat.min_le_right (G x) 1)) (by decide)
    · exact k

theorem sound (S : Nat → Sig) (body : Nat → Expr) (H : ∀ f, FnOk S body f) {t n E e tr o}
    (r : Run body t n E e tr o) : ∀ {G R N h} {K : Ref → Prop}, Ok S n G e R → St N G E h →
      (∀ x, n ≤ x → G x = 0) → (∀ s, Held t N G E s → ¬ K s) →
      Sat K (May t N G E) (Post G E R) h tr o := by
  induction r with
  | stop => intros; trivial
  | @refs t n E xs h0 g =>
    intro G R N h K O s B safe
    cases O with
    | refs hp hs =>
    intro g0
    replace s := s.gap safe g0
    have cl := claim_only (t := t) s hp
    have s1 := s.step cl
    refine ⟨cl.trans tk_only, fun h2 g2 => Post.gap ⟨?_, ?_, ?_⟩ safe g2⟩
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_live s1.hw (fun e he => s1.inv.live a.1 (Nat.le_trans (lvl_pos _) (hp a ha)) e he) e he
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_cover s1.inv (hp a ha) ha e he
    · intro a ha b hb hm ho
      obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨y, hy, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      exact (args_sep s1.inv hp hs hi hj ha hb hm ho).2
  | refsF g =>
    intro G R N h K O s B safe
    cases O with
    | refs hp hs => exact fun g0 => absurd (good_of (s.gap safe g0).inv hp) g
  | read g =>
    intro G R N h K O s B safe
    exact fun g0 => ⟨.refl, fun _ _ => Post.nil⟩
  | readF g =>
    intro G R N h K O s B safe
    cases O with
    | read hx => exact fun g0 => absurd (good_of (s.gap safe g0).inv (one (m := false) hx)) g
  | write g =>
    intro G R N h K O s B safe
    cases O with
    | write hx => exact fun g0 => ⟨claim_only (s.gap safe g0) (one (m := true) hx), fun _ _ => Post.nil⟩
  | writeF g =>
    intro G R N h K O s B safe
    cases O with
    | write hx => exact fun g0 => absurd (good_of (s.gap safe g0).inv (one (m := true) hx)) g
  | seq _ _ ia ib =>
    intro G R N h K O s B safe
    cases O with
    | seq oa ob => exact ((ia oa s B safe).st s safe).append fun _ q => ib ob q.2 B safe
  | seqX _ nv ia =>
    intro G R N h K O s B safe
    cases O with
    | seq oa ob => exact (ia oa s B safe).cut nv
  | letX _ nv ia =>
    intro G R N h K O s B safe
    cases O with
    | letE oa ob => exact (ia oa s B safe).cut nv
  | @letE t n E a b r1 r2 v o _ _ ia ib =>
    intro G R N h K O s B safe
    cases O with
    | @letE _ _ _ _ Ra Rb oa ob =>
    refine ((ia oa s B safe).st s safe).append fun h1 q => ?_
    obtain ⟨p, s1⟩ := q
    have I2 : Inv (upd (freeze G Ra) n 2) (upd E n v) h1 := by
      refine Inv.binds (R := Ra) (fun x => x = n) s1.inv ?_ ?_ ?_ ?_ ?_
      · intro x c _; rw [upd_ne _ _ c, upd_ne _ _ c]; exact ⟨Nat.le_refl _, rfl⟩
      · intro x c; subst c; rw [upd_same]; exact p.cover
      · intro x c; subst c; rw [upd_same]; exact p.live
      · intro x c; subst c; rw [upd_same]; exact p.wf
      · intro x y a b c; exact absurd (a.trans b.symm) c
    have old : ∀ m x, ¬ x = n → m ≤ upd (freeze G Ra) n 2 x → m ≤ G x ∧ upd E n v x = E x := by
      intro m x c hx; rw [upd_ne _ _ c] at hx ⊢; exact ⟨Nat.le_trans hx (freeze_le _ _ _), rfl⟩
    have cv : ∀ x, x = n → 1 ≤ upd (freeze G Ra) n 2 x → Cover G E Ra (upd E n v x) := by
      intro x c _; subst c; rw [upd_same]; exact p.cover
    have s2 : St N (upd (freeze G Ra) n 2) (upd E n v) h1 := by
      refine ⟨I2, s1.hw, s1.nx, fun x hx e he => ?_⟩
      by_cases c : x = n
      · subst c; rw [upd_same] at he; exact cover_old s1 p.cover e he
      · obtain ⟨o1, o2⟩ := old 1 x c hx; exact s1.old x o1 e (o2 ▸ he)
    have B2 : ∀ x, n+1 ≤ x → upd (freeze G Ra) n 2 x = 0 := by
      intro x hx; rw [upd_ne _ _ (by omega)]
      have := freeze_le G Ra x; rw [B x (by omega)] at this; omega
    refine (ib ob s2 B2 fun s' k => safe s' (k.cover _ (old 1) cv)).weak
      (fun s' k => k.cover _ (old 2) cv) fun h2 w q => ⟨q.live, ?_, q.wf⟩
    exact Cover.leave p.cover (fun x c => by rw [upd_ne _ _ c]; exact freeze_le _ _ _) q.cover
  | @own t n E b h0 r1 v h1 _ ib =>
    intro G R N h K O s B safe
    cases O with
    | own ob hn =>
    intro g0
    replace s := s.gap safe g0
    obtain ⟨s2, B2, hh, mm⟩ := own_enter (t := t) s B
    refine ⟨tk_only, ?_⟩
    have safe2 := fun s' k => safe s' (hh s' k)
    have r2 := ((ib ob s2 B2 safe2).st s2 safe2).weak mm (Q' := fun h v => Post (upd G n 2) _ R h v ∧ St _ (upd G n 2) _ h) (fun _ _ q => q)
    refine r2.append fun h2 q => ?_
    intro g1
    have p := Post.gap q.1 safe2 g1
    have s3 := q.2.gap safe2 g1
    have C : Cover G E R v := by
      intro e he
      obtain ⟨a, ha, hl, e0, he0, hx, hm⟩ := p.cover e he
      have c := hn a ha
      rw [upd_ne _ _ c] at hl he0
      exact ⟨a, ha, hl, e0, he0, hx, hm⟩
    have lt : h0.next < h1.next := s3.nx
    refine ⟨⟨Nat.le_refl _, ?_, ?_⟩, fun h3 g3 => Post.gap ⟨?_, C, p.wf⟩ safe g3⟩
    · intro w s' d
      rcases d with d | d
      · exact ⟨(w s' d).1, (w s' d).2.imp id (fun q s'' hs => .inl (q s'' hs))⟩
      · exact ⟨by rw [d]; exact lt, .inr (fun s'' hs => .inr (hs.trans d))⟩
    · intro s' v'
      by_cases c : s'.obj = (h0.next, t)
      · exact .inr (.inr ⟨by rw [c]; exact List.prefix_refl _, by rw [c]; exact s.nx⟩)
      · exact .inl ⟨fun d => d.elim v'.1 c, v'.2⟩
    · intro e he
      have ne := cover_old s C e he
      exact ⟨fun d => d.elim (p.live e he).1 (fun d => by
        rw [d] at ne; exact absurd s.nx (Nat.not_le.2 ne)), (p.live e he).2⟩
  | @ownX t n E b h0 r1 o _ ib =>
    intro G R N h K O s B safe
    cases O with
    | own ob hn =>
    intro g0
    replace s := s.gap safe g0
    obtain ⟨s2, B2, hh, mm⟩ := own_enter (t := t) s B
    refine ⟨tk_only, ?_⟩
    have r2 := (ib ob s2 B2 fun s' k => safe s' (hh s' k)).weak mm (fun _ _ q => q)
    cases o with
    | stop => exact r2.cut (by simp)
    | fault => exact r2.cut (by simp)
    | val v => exact r2.halt
  | @parts t n E x m b h0 r1 o g _ ib =>
    intro G R N h K O s B safe
    cases O with
    | @parts _ _ _ _ _ Rb hl ob =>
    intro g0
    replace s := s.gap safe g0
    have cl := claim_only (t := t) s (one hl)
    have s1 := s.step cl
    refine ⟨cl.trans tk_only, ?_⟩
    have nx : h0.next = (claim h0 E [(x, m)]).next := rfl
    rw [nx] at ib
    generalize claim h0 E [(x, m)] = h' at *
    have hx1 := Nat.le_trans (lvl_pos _) hl
    have cv (suf) := retag_cover (suf := suf) (R := [(x, m)]) s1.inv hl (by simp)
    have lv (suf) := retag_live (m := m) (suf := suf) s1.hw (s1.inv.live x hx1)
    have I := s1.inv
    have dis : ∀ p q : Bool, p ≠ q → ∀ a ∈ retag h'.next m [p] (E x),
        ∀ b ∈ retag h'.next m [q] (E x), a.2 = true → ¬ ovl a.1 b.1 := by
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
        (upd (upd E n (retag h'.next m [false] (E x))) (n+1) (retag h'.next m [true] (E x))) (tk h') := by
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
    have old : ∀ l y, ¬ (y = n ∨ y = n+1) → l ≤ upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m) y →
        l ≤ G y ∧ upd (upd E n (retag h'.next m [false] (E x))) (n+1) (retag h'.next m [true] (E x)) y = E y := by
      intro l y c hy
      have c1 : y ≠ n := fun q => c (.inl q)
      have c2 : y ≠ n+1 := fun q => c (.inr q)
      rw [upd_ne _ _ c2, upd_ne _ _ c1] at hy ⊢; exact ⟨Nat.le_trans hy (freeze_le _ _ _), rfl⟩
    have cvn : ∀ y, (y = n ∨ y = n+1) → 1 ≤ upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m) y →
        Cover G E [(x, m)] (upd (upd E n (retag h'.next m [false] (E x))) (n+1) (retag h'.next m [true] (E x)) y) := by
      rintro y (c | c) _ <;> subst c
      · rw [upd_ne _ _ (by omega), upd_same]; exact cv _
      · rw [upd_same]; exact cv _
    have s2 : St N (upd (upd (freeze G [(x, m)]) n (lvl m)) (n+1) (lvl m))
        (upd (upd E n (retag h'.next m [false] (E x))) (n+1) (retag h'.next m [true] (E x))) (tk h') := by
      refine ⟨I2, s1.hw.tk, Nat.le_succ_of_le s1.nx, fun y hy e he => ?_⟩
      by_cases c : y = n ∨ y = n+1
      · exact cover_old s1 (cvn y c hy) e he
      · obtain ⟨o1, o2⟩ := old 1 y c hy; exact s1.old y o1 e (o2 ▸ he)
    refine (ib ob s2 B2 fun s' k => safe s' (k.cover _ (old 1) cvn)).weak
      (fun s' k => k.cover _ (old 2) cvn) fun h2 w q => ⟨q.live, ?_, q.wf⟩
    have xn : x < n := by
      rcases Nat.lt_or_ge x n with l | l
      · exact l
      · have := B x l; omega
    have C1 : Cover (upd G n 2) (upd E n (retag h'.next m [false] (E x))) [(x, m)]
        (retag h'.next m [true] (E x)) := by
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
  | partsF g =>
    intro G R N h K O s B safe
    cases O with
    | parts hl ob => exact fun g0 => absurd (good_of (s.gap safe g0).inv (one hl)) g
  | left _ ih =>
    intro G R N h K O s B safe
    cases O with
    | choice oa ob => exact (ih oa s B safe).weak (fun _ k => k) fun _ _ q => ⟨q.live, fun e he => by
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_left _ ha, r⟩, q.wf⟩
  | right _ ih =>
    intro G R N h K O s B safe
    cases O with
    | choice oa ob => exact (ih ob s B safe).weak (fun _ k => k) fun _ _ q => ⟨q.live, fun e he => by
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_right _ ha, r⟩, q.wf⟩
  | @call t n E f xs h0 r1 o g _ ib =>
    intro G R N h K O s B safe
    cases O with
    | call hp hs hm =>
    intro g0
    replace s := s.gap safe g0
    have cl := claim_only (t := t) s hp
    have s1 := s.step cl
    refine ⟨cl.trans tk_only, ?_⟩
    have nx : h0.next = (claim h0 E xs).next := rfl
    rw [nx] at ib
    generalize claim h0 E xs = h' at *
    have I := s1.inv
    have w := s1.hw
    have len : (S f).modes.length = xs.length := by rw [← hm]; simp
    have st : ∀ i, 1 ≤ start (S f).modes i →
        ∃ b, xs[i]? = some b ∧ start (S f).modes i = lvl b.2 ∧ params E h'.next xs i = argVal E h'.next b := by
      intro i hi
      unfold start at hi ⊢; unfold params
      rw [← hm, List.getElem?_map] at hi ⊢
      cases q : xs[i]? with
      | none => rw [q] at hi; simp at hi
      | some b => exact ⟨b, rfl, rfl, rfl⟩
    have cv : ∀ i, 1 ≤ start (S f).modes i → Cover G E xs (params E h'.next xs i) := by
      intro i hi
      obtain ⟨b, hb, _, pb⟩ := st i hi
      rw [pb]; exact retag_cover I (hp b (List.mem_of_getElem? hb)) (List.mem_of_getElem? hb)
    have I2 : Inv (start (S f).modes) (params E h'.next xs) (tk h') := by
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
    have old : ∀ l i, 1 ≤ l → ¬ (1 ≤ start (S f).modes i) → l ≤ start (S f).modes i →
        l ≤ G i ∧ params E h'.next xs i = E i := by intro l i a b c; omega
    have s2 : St N (start (S f).modes) (params E h'.next xs) (tk h') :=
      ⟨I2, s1.hw.tk, Nat.le_succ_of_le s1.nx, fun i hi e he => cover_old s1 (cv i hi) e he⟩
    refine (ib of s2 B2 fun s' k => safe s' (k.cover _ (fun i => old 1 i (by omega)) (fun i c _ => cv i c))).weak
      (fun s' k => k.cover _ (fun i => old 2 i (by omega)) (fun i c _ => cv i c)) fun h2 w q => ⟨q.live, ?_, q.wf⟩
    intro e he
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
  | callF g =>
    intro G R N h K O s B safe
    cases O with
    | call hp hs hm => exact fun g0 => absurd (good_of (s.gap safe g0).inv hp) g
  | rep0 =>
    intro G R N h K O s B safe
    cases O with
    | rep oa => exact fun _ _ => Post.nil
  | repS _ ih =>
    intro G R N h K O s B safe
    cases O with
    | rep oa => exact ih (.seq oa (.rep oa)) s B safe
  | @par t n E a b r1 r2 q o p w _ _ mx z ia ib =>
    intro G R N h K O s B safe
    cases O with
    | par ha hb ab ba oa ob =>
    have down : ∀ {G' : Ctx}, (∀ x, G' x ≤ G x) → St N G' E h := fun hg =>
      ⟨⟨fun x hx => s.inv.live x (Nat.le_trans hx (hg x)),
        fun x y c hx hy => s.inv.sep x y c (Nat.le_trans hx (hg x)) (Nat.le_trans hy (hg y)),
        fun x hx => s.inv.wf x (Nat.le_trans hx (hg x))⟩, s.hw, s.nx,
        fun x hx => s.old x (Nat.le_trans hx (hg x))⟩
    have zero : ∀ {G' : Ctx}, (∀ x, G' x ≤ G x) → ∀ x, n ≤ x → G' x = 0 := by
      intro G' hg x hx; have := hg x; rw [B x hx] at this; omega
    have up : ∀ {G' : Ctx} {c}, (∀ x, G' x ≤ G x) → ∀ s', Held (t ++ [c]) N G' E s' → Held t N G E s' := by
      rintro G' c hg s' (⟨x, hx, k⟩ | ⟨p, l⟩)
      · exact .inl ⟨x, Nat.le_trans hx (hg x), k⟩
      · exact .inr ⟨(List.prefix_append _ _).trans p, l⟩
    -- what one side holds, the other side may not kill
    have cross : ∀ {G1 G2 : Ctx} {c d : Bool}, c ≠ d → (∀ x, G1 x ≤ G x) → (∀ x, G2 x ≤ G x) →
        (∀ x, 2 ≤ G2 x → G1 x = 0) → ∀ s', Held (t ++ [c]) N G1 E s' → ¬ May (t ++ [d]) N G2 E s' := by
      rintro G1 G2 c d cd h1 h2 dis s' (⟨x, hx, e, he, xt⟩ | ⟨p, l⟩) (⟨y, hy, r, hr, ov, _⟩ | ⟨p', l'⟩)
      · have xy : y ≠ x := by intro q; subst q; have := dis y hy; omega
        exact s.inv.sep y x xy (Nat.le_trans hy (h2 y)) (Nat.le_trans hx (h1 x)) _ hr _ he rfl
          (ovl_symm (ovl_ext xt (ovl_symm ov)))
      · have := s.old x (Nat.le_trans hx (h1 x)) e he
        rw [xt.1] at this; omega
      · have := s.old y (by have := h2 y; omega) _ hr
        rw [ov.1] at this; exact absurd this (Nat.not_lt.2 l)
      · exact cd (snoc_inj (List.prefix_of_prefix_length_le p p' (by simp)))
    have sa := ia (K := fun x => K x ∨ May (t ++ [true]) N _ E x) oa (down ha) (zero ha)
      (fun s' k q => q.elim (safe s' (up ha s' k)) (cross (by decide) ha hb ba s' k))
    have sb := ib (K := fun x => K x ∨ May (t ++ [false]) N _ E x) ob (down hb) (zero hb)
      (fun s' k q => q.elim (safe s' (up hb s' k)) (cross (by decide) hb ha ab s' k))
    refine (Sat.mix (Q := Post G E []) mx z (fun _ => Post.nil) sa sb).weak ?_ fun _ _ q => q
    have wide : ∀ {G' : Ctx} {c}, (∀ x, G' x ≤ G x) → ∀ s', May (t ++ [c]) N G' E s' → May t N G E s' := by
      rintro G' c hg s' (⟨x, hx, k⟩ | ⟨p, l⟩)
      · exact .inl ⟨x, Nat.le_trans hx (hg x), k⟩
      · exact .inr ⟨(List.prefix_append _ _).trans p, l⟩
    exact fun s' k => k.elim (wide ha s') (wide hb s')
  | many0 =>
    intro G R N h K O s B safe
    cases O with
    | many _ _ oa => exact fun _ _ => Post.nil
  | manyS _ ih =>
    intro G R N h K O s B safe
    cases O with
    | many hg h1 oa =>
      exact ih (.par hg hg (fun x h => by have := h1 x; omega) (fun x h => by have := h1 x; omega)
        oa (.many (fun _ => Nat.le_refl _) h1 oa)) s B safe
  | iso _ f ih =>
    intro G R N h K O s B safe
    cases O with
    | iso oa =>
    intro g0
    obtain ⟨a, nx⟩ := iso_enter (s.gap safe g0) B safe (ih oa)
    exact ⟨.refl, (a.sweep f).weak (fun _ k => .inr ⟨k.1, Nat.le_trans nx k.2⟩) fun _ _ q => q⟩
  | @isoX t n E a h0 r1 o _ ih =>
    intro G R N h K O s B safe
    cases O with
    | iso oa =>
    intro g0
    obtain ⟨a, nx⟩ := iso_enter (s.gap safe g0) B safe (ih oa)
    refine ⟨.refl, ?_⟩
    have a' := a.weak (W' := May t N G E) (fun _ k => .inr ⟨k.1, Nat.le_trans nx k.2⟩) (fun _ _ q => q)
    cases o with
    | stop => exact a'.cut (by simp)
    | fault => exact a'.cut (by simp)
    | val v => exact a'.halt

/-! ## Whole programs -/

/-- Heap steps that follow one another with nothing in between. -/
def Linked : Heap → Trace → Prop
  | _, [] => True
  | h, (a, b) :: tr => a = h ∧ Linked b tr

def h0 : Heap := ⟨fun _ => False, 0⟩

theorem Sat.safe {W Q h tr o} (s : Sat (fun _ => False) W Q h tr o) (l : Linked h tr) : o ≠ .fault := by
  induction tr generalizing h with
  | nil => intro q; subst q; exact s
  | cons p tr ih => obtain ⟨rfl, l⟩ := l; exact ih (s .refl).2 l

/-- A program the rules accept never touches a dead reference: in any interleaving of its tasks,
    at any moment, whatever its branches, loops and nested calls do, with each function checked
    only against its own signature. -/
theorem program_safe (S body) (H : ∀ f, FnOk S body f) {e R} (O : Ok S 0 (fun _ => 0) e R)
    {tr o} (r : Run body [] 0 (fun _ => []) e tr o) (l : Linked h0 tr) : o ≠ .fault :=
  (sound S body H r (N := 0) (K := fun _ => False) (h := h0) O
    ⟨⟨fun x h => absurd h (by omega), fun x _ _ h => absurd h (by omega),
      fun x h => absurd h (by omega)⟩, fun _ d => d.elim, Nat.le_refl _,
      fun x h => absurd h (by omega)⟩ (fun _ _ => rfl) (fun _ _ q => q)).safe l

/-! ## The model is not empty

  One program the rules accept, and one they reject that really does go wrong. -/

/-- `fn f(p: t) -> t from p { nursery { read p; read p }; p }`: tasks inside a function that
    returns a reference. -/
def fBody : Expr := .seq (.par (.read 0) (.many (.read 0))) (.refs [(0, false)])

theorem f_accepted : FnOk (fun _ => ⟨[false], [(0, false)]⟩) (fun _ => fBody) 0 := by
  refine ⟨[(0, false)], .seq (.par (Ga := start [false]) (Gb := start [false]) (fun _ => Nat.le_refl _)
    (fun _ => Nat.le_refl _) ?_ ?_ (.read ?_) (.many (Ga := start [false]) (fun _ => Nat.le_refl _) ?_ (.read ?_)))
    (.refs ?_ ?_), ?_⟩
  · intro x h; rcases x with _ | x <;> simp [start, lvl] at h
  · intro x h; rcases x with _ | x <;> simp [start, lvl] at h
  · simp [start, lvl]
  · intro x; rcases x with _ | x <;> simp [start, lvl]
  · simp [start, lvl]
  · intro a ha; simp at ha; subst ha; simp [start, lvl]
  · intro i j a b hi hj _ hm
    have := List.mem_of_getElem? hi; simp at this; subst this; simp at hm
  · intro a ha; exact ⟨a, ha, rfl, id⟩

/-- `var x; nursery { write x; { let r = x; read r } }` -/
def race : Expr := .own (.par (.write 0) (.letE (.refs [(0, false)]) (.read 1)))

/-- The rules reject it, because both tasks touch what one of them mutates... -/
theorem race_rejected {S R} : ¬ Ok S 0 (fun _ => 0) race R := by
  intro o
  cases o with
  | own o _ => cases o with
    | par _ _ ab _ oa ob =>
      cases oa with
      | write h => cases ob with
        | letE oc _ => cases oc with
          | refs hp _ =>
            have := hp (0, false) (by simp); rw [ab 0 h] at this; simp [lvl] at this

/-- ... and some interleaving of it does touch a dead reference. -/
theorem race_faults {body} : ∃ tr, Run body [] 0 (fun _ => []) race tr .fault ∧ Linked h0 tr := by
  let E : Env := upd (fun _ => []) 0 [(⟨(0, []), [], 0⟩, true)]
  let h1 := tk h0
  let h2 := tk (claim h1 E [(0, false)])
  let h3 := claim h2 E [(0, true)]
  have g : ∀ m, good h1 E [(0, m)] := by
    intro m a ha e he; simp at ha; subst ha; simp [E, upd] at he; subst he
    exact ⟨fun d => d, by simp [h1, tk, h0], by simp [h1, tk, h0]⟩
  have g2 : good h2 E [(0, true)] := by
    intro a ha e he; simp at ha; subst ha; simp [E, upd] at he; subst he
    refine ⟨?_, by simp [h2, claim, h1, tk, h0], by simp [h2, claim, h1, tk, h0]⟩
    rintro (d | ⟨⟨a, ha, hm, _⟩, _⟩)
    · exact d
    · simp at ha; subst ha; simp at hm
  have b3 : ¬ good h3 (upd E 1 ([(0, false)].flatMap (argVal E h1.next))) [(1, false)] := by
    intro q
    have := (q (1, false) (by simp) (⟨(0, []), [], 1⟩, false) (by simp [upd, argVal, retag, E, h1, tk, h0])).1
    apply this
    refine .inr ⟨⟨(0, true), by simp, rfl, ⟨(0, []), [], 0⟩, by simp [E, upd], ⟨rfl, .inl (List.prefix_refl _)⟩, by simp⟩, ?_⟩
    simp [h2, claim, h1, tk, h0]
  refine ⟨[(h0, h1), (h1, h2), (h2, h3), (h3, h3)], ?_, rfl, rfl, rfl, rfl, trivial⟩
  exact Run.ownX (o := .fault) (.par (Run.write g2) (.letE (Run.refs (g false)) (.readF b3))
    (.right (.left (.right .nil))) .faultR)

/-- An isolate that makes something, starts tasks, and may trap in the middle. The caller goes on with its own variable. -/
def survivor : Expr := .own (.seq (.iso (.own (.par (.write 1) (.read 0)))) (.write 0))

theorem survivor_accepted {S} : Ok S 0 (fun _ => 0) survivor [] := by
  refine .own (.seq (.iso (.own (.par (Ga := upd (fun _ => 0) 1 2) (Gb := upd (fun _ => 0) 0 1)
    ?_ ?_ ?_ ?_ (.write ?_) (.read ?_)) ?_)) (.write ?_)) ?_
  · intro x; rcases x with _ | _ | x <;> simp [upd]
  · intro x; rcases x with _ | _ | x <;> simp [upd]
  · intro x; rcases x with _ | _ | x <;> simp [upd]
  · intro x; rcases x with _ | _ | x <;> simp [upd]
  all_goals simp [upd]

/-- One that writes to what it was lent is refused. -/
theorem writer_rejected {S R} : ¬ Ok S 0 (fun _ => 0) (.own (.iso (.write 0))) R := by
  intro o; cases o with
  | own o _ => cases o with
    | iso o => cases o with
      | write h => exact absurd (Nat.le_trans h (Nat.min_le_right _ 1)) (by decide)

/-! ## An isolate that begins twice

  `await isolate.run(…)` gives up what takes too long and begins it again on another thread. What it is lent are views taken
  once, before the first start. A view that is still good was not written through by anybody since, so by `program_safe` the
  second start finds what the first one found, whatever other tasks did between any two of their steps. -/

def twice (a : Expr) : Expr := .choice (.iso a) (.seq (.iso a) (.iso a))

theorem twice_accepted {S n G a R} (o : Ok S n G (.iso a) R) : Ok S n G (twice a) [] := by
  cases o with
  | iso o => exact .choice (Ra := []) (Rb := []) (.iso o) (.seq (.iso o) (.iso o))

/-- With the views `xs` of the caller's variables, in the same place, whatever stands around it. -/
theorem lent_twice {S n G xs a R} (o : Ok S n G (.letE (.refs xs) (.iso a)) R) :
    ∃ R', Ok S n G (.letE (.refs xs) (twice a)) R' := by
  cases o with
  | letE r o => exact ⟨_, .letE r (twice_accepted o)⟩

/-- Another task that writes to what is lent meanwhile is refused. -/
def meddler : Expr := .own (.par (.letE (.refs [(0, false)]) (twice (.read 1))) (.write 0))
theorem meddler_rejected {S R} : ¬ Ok S 0 (fun _ => 0) meddler R := by
  intro o; cases o with
  | own o _ => cases o with
    | par _ _ _ ba oa ob => cases ob with
      | write h => cases oa with
        | letE r _ => cases r with
          | refs hp _ => have := hp (0, false) (by simp); rw [ba 0 h] at this; simp [lvl] at this

/-! ## An isolate that asks its caller

  `isolate.outside(f)` lets the work inside call `f`, which runs as part of the caller while the work stands still. Question and
  answer are copied, so no reference crosses. That is no new rule. The work and `f` are two sides of a nursery of which one
  runs at a time: `f` with the caller's rights, any number of times, and the work as before. The rules allow every
  interleaving of the two, and so this one. What `f` makes carries another name than what the work makes. -/

def outside (a b : Expr) : Expr := .par (.iso a) (.rep b)

/-- `Woven body t n E b r q p`: the steps `r` of the work, with whole runs of `b` in between, are `q`. `p` is how the last of
    those ended, if the caller trapped or was stopped in it. The work gets no further then. -/
inductive Woven (body : Nat → Expr) (t : List Bool) (n : Nat) (E : Env) (b : Expr) : Trace → Trace → Out → Prop where
  | done : Woven body t n E b [] [] (.val [])
  | step {i r q p} : Woven body t n E b r q p → Woven body t n E b (i :: r) (i :: q) p
  | ask {s v r q p} : Run body t n E b s (.val v) → Woven body t n E b r q p → Woven body t n E b r (s ++ q) p
  | cut {s p} : Run body t n E b s p → (∀ v, p ≠ .val v) → Woven body t n E b [] s p

theorem Mix.rights (s : Trace) {r u q} (m : Mix r u q) : Mix r (s ++ u) (s ++ q) := by
  induction s with
  | nil => exact m
  | cons _ _ ih => exact .right ih

theorem Woven.mix {body t n E b r q p} (w : Woven body t n E b r q p) :
    ∃ s, Run body t n E (.rep b) s p ∧ Mix r s q := by
  induction w with
  | done => exact ⟨[], .rep0, .nil⟩
  | step _ ih => obtain ⟨s, k, m⟩ := ih; exact ⟨s, k, .left m⟩
  | @ask s v _ _ _ k _ ih => obtain ⟨u, k', m⟩ := ih; exact ⟨s ++ u, .repS (.seq k k'), m.rights s⟩
  | @cut s p k f => exact ⟨s, .repS (.seqX k f), by simpa using Mix.rights s .nil⟩

/-- Work that asks, step by step, is a run of `outside`. So `program_safe` holds for it. -/
theorem asked_runs {body t n E a b r o q p w} (i : Run body (t ++ [false]) n E (.iso a) r o)
    (k : Woven body (t ++ [true]) n E b r q p) (z : Both o p w) : Run body t n E (outside a b) q w := by
  obtain ⟨s, k', m⟩ := k.mix
  exact .par i k' m z

/-- The rule. The work only reads, and nothing that `b` may change. `b` may do what the caller may. -/
theorem outside_ok {S n G Ga Gb a b Ra Rb} (ha : ∀ x, Ga x ≤ min (G x) 1) (hb : ∀ x, Gb x ≤ G x)
    (apart : ∀ x, 2 ≤ Gb x → Ga x = 0) (oa : Ok S n Ga a Ra) (ob : Ok S n Gb b Rb) :
    Ok S n G (outside a b) [] := by
  have same : (fun x => min (Ga x) 1) = Ga :=
    funext fun x => Nat.min_eq_left (Nat.le_trans (ha x) (Nat.min_le_right _ _))
  refine .par (fun x => Nat.le_trans (ha x) (Nat.min_le_left _ _)) hb (fun x h => ?_) apart (.iso (Ra := Ra) (same.symm ▸ oa)) (.rep ob)
  have := Nat.le_trans h (Nat.le_trans (ha x) (Nat.min_le_right _ _)); omega

/-- What the caller made while it was asked outlives the work, however that ends. -/
theorem spared {h : Heap} {t s m} (v : valid h s) (made : t ++ [true] <+: s.obj.2) :
    valid (sweep h (t ++ [false]) m) s :=
  ⟨fun d => d.elim v.1 fun k => noprefix k.1 made, v.2⟩

/-- The pool is `0`. The work makes something of its own, and may trap. The function that it asks changes the pool, and has an
    isolate of its own for the part that may trap. Afterwards the pool is as good as before. -/
def asks : Expr := .own (.seq (outside (.own (.write 1)) (.seq (.write 0) (.iso (.own (.write 1))))) (.write 0))

theorem asks_accepted {S} : Ok S 0 (fun _ => 0) asks [] := by
  refine .own (.seq (outside_ok (Ga := fun _ => 0) (Gb := upd (fun _ => 0) 0 2) ?_ ?_ ?_
    (.own (.write ?_) ?_) (.seq (.write ?_) (.iso (.own (.write ?_) ?_)))) (.write ?_)) ?_ <;> simp [upd]

/-- Work that may look at what its caller changes meanwhile is refused. -/
def peeks : Expr := .own (outside (.read 0) (.write 0))
theorem peeks_rejected {S R} : ¬ Ok S 0 (fun _ => 0) peeks R := by
  intro o; cases o with
  | own o _ => cases o with
    | par _ _ _ ba oa ob => cases ob with
      | rep ob => cases ob with
        | write h => cases oa with
          | iso oa => cases oa with
            | read k => simp [ba 0 h] at k

/-- So are two that run at the same time and whose functions both change one thing. -/
def both_change : Expr := .own (.par (outside (.own (.write 1)) (.write 0)) (outside (.own (.write 1)) (.write 0)))
theorem both_change_rejected {S R} : ¬ Ok S 0 (fun _ => 0) both_change R := by
  intro o; cases o with
  | own o _ => cases o with
    | par _ _ ab _ oa ob => cases oa with
      | par _ la _ _ _ o1 => cases ob with
        | par _ lb _ _ _ o2 => cases o1 with
          | rep o1 => cases o2 with
            | rep o2 => cases o1 with
              | write h1 => cases o2 with
                | write h2 =>
                  have := ab 0 (Nat.le_trans h1 (la 0)); have := Nat.le_trans h2 (lb 0); omega

end Joined

#print axioms Joined.f_accepted
#print axioms Joined.race_faults
#print axioms Joined.program_safe
#print axioms Joined.survivor_accepted
#print axioms Joined.writer_rejected
#print axioms Joined.lent_twice
#print axioms Joined.meddler_rejected
#print axioms Joined.asked_runs
#print axioms Joined.asks_accepted
#print axioms Joined.spared
#print axioms Joined.peeks_rejected
#print axioms Joined.both_change_rejected
