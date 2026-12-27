/-
  Roots.lean: soundness of ROOTS, `from` across calls, closures, `match` and values built out of others.

  A value is a tree whose leaves are lists of references, each read or mut. A closure is the list of its captures; running
  it is modelled by the strongest thing its captures allow (`write`). A struct, a variant, a list or a `result` is a node, and
  its type says whether it is a view: it is one if any part is. `ok(s)` is `inl`, `err(e)` is `inr`, and `catch` is a `choice`
  of the two around a call. A reference is (object, path, stamp). Writing through one kills every YOUNGER overlapping
  reference, and dropping an object kills all of them. Taking a `mut` reference counts as a write through its source.
  Touching a dead reference is a fault.

  Programs are in "operands first" form: `f(g(x), y)` is `let a = g(x); f(a, y)`, and `[g(x), y]` is `let a = g(x); pair a y`,
  which is the spec's rule that an operand holds its roots from the moment it is evaluated. A place is a variable with a path
  of fields. Variables are numbered by depth, so `let` at depth `n` binds variable `n`.
-/
namespace Roots

structure Ref where
  obj : Nat
  path : List Bool
  stamp : Nat

abbrev Val := List (Ref × Bool)            -- true = mut

inductive V where
  | store (r : Ref)                        -- storage that a variable owns
  | leaf  (v : Val)                        -- a view or a closure; with no reference, any copied data
  | node  (a b : V)

def flat : V → Val
  | .store r => [(r, true)]
  | .leaf v => v
  | .node a b => flat a ++ flat b

structure Place where
  var : Nat
  path : List Bool
  excl : Bool                              -- `mut`: the mode it is lent or held in

abbrev Args := List Place

inductive Ty where
  | plain                                  -- holds no reference: a number, a `string`, a `struct` of those
  | view                                   -- `str`, `slice[t]`, a closure
  | node (a b : Ty)
  deriving DecidableEq

abbrev Env := Nat → V
abbrev Tys := Nat → Ty
abbrev Ctx := Nat → List Bool → Nat        -- for each place: 0 nothing, 1 read, 2 mut

inductive Expr where
  | refs   (xs : Args)                     -- a view, a closure over `xs`, or () when empty
  | lit                                    -- data that refers to nothing
  | read   (x : Nat) (p : List Bool)
  | write  (x : Nat) (p : List Bool)       -- mutate, clear, or run a `mut fn`
  | var    (x : Nat)                       -- the value of a variable
  | pair   (x y : Nat)                     -- a `struct` or a list of two
  | inl    (x : Nat) (b : Ty)              -- a variant: `ok(x)` where a `b` would be the other
  | inr    (a : Ty) (y : Nat)
  | fst    (x : Nat)                       -- a part or an element of it
  | snd    (x : Nat)
  | seq    (a b : Expr)
  | letE   (a b : Expr)
  | own    (b : Expr)                      -- a new owned variable, dropped at the end of `b`
  | parts  (x : Nat) (p : List Bool) (m : Bool) (b : Expr)  -- match [mut] x.p { (l, r) => b } where `l`, `r` refer into it
  | copies (x : Nat) (p : List Bool) (b : Expr)             -- the same where no name refers: what they are is copied first
  | choice (a b : Expr)                    -- if, match arms, catch
  | call   (f : Nat) (xs : Args)

structure Sig where
  modes : List Bool                        -- every parameter refers to what the caller lends
  frm   : Args                             -- parameter number, path of fields in it, mode of the returned reference
  ret   : Ty

/-! ## Running -/

structure Heap where
  dead : Ref → Bool
  next : Nat
  coin : Nat → Bool                        -- decides branches
  tick : Nat

def ex (r : Ref) (p : List Bool) : Ref := ⟨r.obj, r.path ++ p, r.stamp⟩
def cmp (p q : List Bool) : Bool := p.isPrefixOf q || q.isPrefixOf p
def ovl (a b : Ref) : Prop := a.obj = b.obj ∧ (a.path <+: b.path ∨ b.path <+: a.path)
def valid (h : Heap) (r : Ref) : Prop := h.dead r = false ∧ r.obj < h.next ∧ r.stamp < h.next
def under (p : List Bool) (v : Val) : Val := v.map fun e => (ex e.1 p, e.2)
def kills (v : Val) (s : Ref) : Prop := ∃ r, (r, true) ∈ v ∧ ovl r s ∧ r.stamp < s.stamp
def killsB (v : Val) (s : Ref) : Bool := v.any fun e => e.2 && (e.1.obj == s.obj && cmp e.1.path s.path) && decide (e.1.stamp < s.stamp)

def retag (t : Nat) (m : Bool) (suf : List Bool) (v : Val) : Val :=
  v.map fun e => (⟨e.1.obj, e.1.path ++ suf, t⟩, e.2 && m)
/-- A copy of a value refers to what it did. A copy of what is stored refers to nothing. -/
def copy (t : Nat) : V → V
  | .store _ => .leaf []
  | .leaf v => .leaf (retag t false [] v)
  | .node a b => .node (copy t a) (copy t b)
def blank : Ty → V
  | .node a b => .node (blank a) (blank b)
  | _ => .leaf []
def left : V → V
  | .node a _ => a
  | _ => .leaf []
def right : V → V
  | .node _ b => b
  | _ => .leaf []

def upd {α} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun n => if n = x then v else f n
def argVal (E : Env) (t : Nat) (a : Place) : Val := retag t a.excl a.path (flat (E a.var))
def params (E : Env) (t : Nat) (xs : Args) : Env :=
  fun i => .leaf (match xs[i]? with | some a => argVal E t a | none => [])
def good (h : Heap) (E : Env) (xs : Args) : Prop := ∀ a ∈ xs, ∀ e ∈ flat (E a.var), valid h (ex e.1 a.path)

instance {h E xs} : Decidable (good h E xs) := by unfold good valid; infer_instance

/-- What taking the places `xs` does to older references: each `mut` one claims its source. -/
def claim (h : Heap) (E : Env) (xs : Args) : Heap :=
  { h with dead := fun s => h.dead s ||
      (xs.any (fun a => a.excl && killsB (under a.path (flat (E a.var))) s) && decide (s.stamp < h.next)) }

def tk (h : Heap) : Heap := { h with next := h.next + 1 }

inductive Res where
  | timeout | fault | ok (h : Heap) (v : V)

def one (x : Nat) : Args := [⟨x, [], false⟩]

def eval (body : Nat → Expr) : Nat → Nat → Heap → Env → Expr → Res
  | 0, _, _, _, _ => .timeout
  | k+1, n, h, E, e => match e with
    | .refs xs => if good h E xs then .ok (tk (claim h E xs)) (.leaf (xs.flatMap (argVal E h.next))) else .fault
    | .lit => .ok h (.leaf [])
    | .read x p => if good h E [⟨x, p, false⟩] then .ok h (.leaf []) else .fault
    | .write x p => if good h E [⟨x, p, true⟩] then .ok (claim h E [⟨x, p, true⟩]) (.leaf []) else .fault
    | .var x => if good h E (one x) then .ok (tk h) (copy h.next (E x)) else .fault
    | .pair x y => if good h E (one x ++ one y) then .ok (tk h) (.node (copy h.next (E x)) (copy h.next (E y))) else .fault
    | .inl x b => if good h E (one x) then .ok (tk h) (.node (copy h.next (E x)) (blank b)) else .fault
    | .inr a y => if good h E (one y) then .ok (tk h) (.node (blank a) (copy h.next (E y))) else .fault
    | .fst x => if good h E (one x) then .ok (tk h) (copy h.next (left (E x))) else .fault
    | .snd x => if good h E (one x) then .ok (tk h) (copy h.next (right (E x))) else .fault
    | .seq a b => match eval body k n h E a with
        | .ok h1 _ => eval body k n h1 E b
        | r => r
    | .letE a b => match eval body k n h E a with
        | .ok h1 v => eval body k (n+1) h1 (upd E n v) b
        | r => r
    | .own b =>
        match eval body k (n+1) (tk h) (upd E n (.store ⟨h.next, [], h.next⟩)) b with
        | .ok h1 v => .ok { h1 with dead := fun s => h1.dead s || s.obj == h.next } v
        | r => r
    | .parts x p m b => if good h E [⟨x, p, m⟩] then
        eval body k (n+2) (tk (claim h E [⟨x, p, m⟩]))
          (upd (upd E n (.leaf (retag h.next m (p ++ [false]) (flat (E x))))) (n+1) (.leaf (retag h.next m (p ++ [true]) (flat (E x))))) b
        else .fault
    | .copies x p b => if good h E [⟨x, p, false⟩] then eval body k (n+2) h (upd (upd E n (.leaf [])) (n+1) (.leaf [])) b else .fault
    | .choice a b =>
        eval body k n { h with tick := h.tick + 1 } E (if h.coin h.tick then a else b)
    | .call f xs => if good h E xs then eval body k xs.length (tk (claim h E xs)) (params E h.next xs) (body f) else .fault

/-! ## The rules

  Each may be switched off, to see that a program goes wrong without it. -/

structure Rules where
  built  : Bool := true    -- what is built of views holds what its parts refer to
  any    : Bool := true    -- it is a view if any part of its type is one, not only the first
  taken  : Bool := true    -- a view taken out of a built value holds what the whole does
  copied : Bool := true    -- so does a copy of a view
  called : Bool := true    -- the result of a call holds what `from` names
  held   : Bool := true    -- a function gives back only what its `from` names
  within : Bool := true    -- and of a parameter only the path that it names
  bound  : Bool := true    -- a name holds what its value refers to
  left   : Bool := true    -- what leaves a block refers to what the block's names referred to
  local_ : Bool := true    -- nothing that refers to an owned variable leaves its block
  arm    : Bool := true    -- an arm whose names refer holds what was matched
  apart  : Bool := true    -- a place that is lent as `mut` is lent once
def real : Rules := {}

def lvl (m : Bool) : Nat := if m then 2 else 1

def isView (r : Rules) : Ty → Bool
  | .plain => false
  | .view => true
  | .node a b => isView r a || (r.any && isView r b)

/-- What is left of each place while the roots `R` are held. -/
def freeze (G : Ctx) (R : Args) : Ctx := fun x p =>
  if R.any (fun a => a.var == x && cmp a.path p && a.excl) then 0
  else if R.any (fun a => a.var == x && cmp a.path p) then min (G x p) 1 else G x p

/-- When a value leaves the block that binds `n`, `n` is replaced by its own roots. A path through the name is dropped, so
    all of the place behind it stays held. -/
def leave (r : Rules) (n : Nat) (Rn R : Args) : Args :=
  R.flatMap fun a => if a.var = n then
    (if r.left then Rn.map (fun b => ⟨b.var, b.path, a.excl && b.excl⟩) else []) else [a]

/-- A place passed by `mut` overlaps no other of the same call. -/
def Sep (xs : Args) : Prop :=
  ∀ (i j : Nat) (a b : Place), xs[i]? = some a → xs[j]? = some b → a.var = b.var → cmp a.path b.path = true → a.excl = true → i = j

/-- The roots of a call: the places that `from` names in its arguments. The callee's body is not consulted. -/
def callRoots (frm xs : Args) : Args :=
  frm.flatMap fun a => match xs[a.var]? with | some b => [⟨b.var, b.path ++ a.path, a.excl && b.excl⟩] | none => []

/-- The roots of a value of type `t` that is made of what is in the variables `xs`. -/
def of (r : Rules) (on : Bool) (t : Ty) (xs : List Nat) : Args :=
  if on && isView r t then xs.flatMap one else []

/-- A part of the type of a variable. -/
def lhs : Ty → Option Ty
  | .node a _ => some a
  | _ => none
def rhs : Ty → Option Ty
  | .node _ b => some b
  | _ => none

inductive Ok (r : Rules) (S : Nat → Sig) : Tys → Nat → Ctx → Expr → Args → Ty → Prop where
  | refs {T n G xs} : (∀ a ∈ xs, lvl a.excl ≤ G a.var a.path) → (r.apart = true → Sep xs) → Ok r S T n G (.refs xs) xs .view
  | lit {T n G} : Ok r S T n G .lit [] .plain
  | read {T n G x p} : 1 ≤ G x p → Ok r S T n G (.read x p) [] .plain
  | write {T n G x p} : 2 ≤ G x p → Ok r S T n G (.write x p) [] .plain
  | var {T n G x} : 1 ≤ G x [] → Ok r S T n G (.var x) (of r r.copied (T x) [x]) (T x)
  | pair {T n G x y} : 1 ≤ G x [] → 1 ≤ G y [] →
      Ok r S T n G (.pair x y) (of r r.built (.node (T x) (T y)) [x, y]) (.node (T x) (T y))
  | inl {T n G x b} : 1 ≤ G x [] → Ok r S T n G (.inl x b) (of r r.built (.node (T x) b) [x]) (.node (T x) b)
  | inr {T n G a y} : 1 ≤ G y [] → Ok r S T n G (.inr a y) (of r r.built (.node a (T y)) [y]) (.node a (T y))
  | fst {T n G x a} : 1 ≤ G x [] → lhs (T x) = some a → Ok r S T n G (.fst x) (of r r.taken a [x]) a
  | snd {T n G x b} : 1 ≤ G x [] → rhs (T x) = some b → Ok r S T n G (.snd x) (of r r.taken b [x]) b
  | seq {T n G a b Ra Rb s t} : Ok r S T n G a Ra s → Ok r S T n G b Rb t → Ok r S T n G (.seq a b) Rb t
  | letE {T n G a b Ra Rb s t} : Ok r S T n G a Ra s →
      Ok r S (upd T n s) (n+1) (upd (if r.bound then freeze G Ra else G) n (fun _ => 2)) b Rb t →
      Ok r S T n G (.letE a b) (leave r n Ra Rb) t
  | own {T n G b Rb t} : Ok r S (upd T n .plain) (n+1) (upd G n (fun _ => 2)) b Rb t →
      (r.local_ = true → ∀ a ∈ Rb, a.var ≠ n) → Ok r S T n G (.own b) Rb t
  | parts {T n G x p m b Rb t} : lvl m ≤ G x p →
      Ok r S (upd (upd T n .view) (n+1) .view) (n+2)
        (upd (upd (if r.arm then freeze G [⟨x, p, m⟩] else G) n (fun _ => lvl m)) (n+1) (fun _ => lvl m)) b Rb t →
      Ok r S T n G (.parts x p m b) (leave r n [⟨x, p, m⟩] (leave r (n+1) [⟨x, p, m⟩] Rb)) t
  | copies {T n G x p b Rb t} : 1 ≤ G x p →
      Ok r S (upd (upd T n .plain) (n+1) .plain) (n+2) (upd (upd G n (fun _ => 2)) (n+1) (fun _ => 2)) b Rb t →
      (∀ a ∈ Rb, a.var ≠ n ∧ a.var ≠ n+1) → Ok r S T n G (.copies x p b) Rb t
  | choice {T n G a b Ra Rb t} : Ok r S T n G a Ra t → Ok r S T n G b Rb t → Ok r S T n G (.choice a b) (Ra ++ Rb) t
  | call {T n G f xs} : (∀ a ∈ xs, lvl a.excl ≤ G a.var a.path) → (r.apart = true → Sep xs) → xs.map (·.excl) = (S f).modes →
      Ok r S T n G (.call f xs) (if r.called && isView r (S f).ret then callRoots (S f).frm xs else []) (S f).ret

def start (ms : List Bool) : Ctx := fun i _ => match ms[i]? with | some m => lvl m | none => 0
def startT (ms : List Bool) : Tys := fun i => match ms[i]? with | some _ => .view | none => .plain

/-- Whether `from` names what the root `a` of a returned value refers to. -/
def Named (r : Rules) (frm : Args) (a : Place) : Prop :=
  ∃ b ∈ frm, b.var = a.var ∧ (r.within = true → b.path <+: a.path) ∧ (a.excl = true → b.excl = true)

/-- A function is checked once, against its own clause. -/
def FnOk (r : Rules) (S : Nat → Sig) (body : Nat → Expr) (f : Nat) : Prop :=
  ∃ R, Ok r S (startT (S f).modes) (S f).modes.length (start (S f).modes) (body f) R (S f).ret ∧
    (r.held = true → ∀ a ∈ R, Named r (S f).frm a)

/-! ## Invariant -/

def Wf (v : Val) : Prop := ∀ a ∈ v, ∀ b ∈ v, a.2 = true → ovl a.1 b.1 → a = b

/-- A value is what its type says. Of a type with no view it holds no reference. -/
def Has : Ty → V → Prop
  | .plain, .leaf v => v = []
  | .view, .leaf _ => True
  | .node a b, .node x y => Has a x ∧ Has b y
  | _, _ => False

/-- What a variable holds: a value of its type, or storage of its own. -/
def Holds (t : Ty) (v : V) : Prop := Has t v ∨ t = .plain ∧ ∃ r, v = .store r

structure Inv (T : Tys) (G : Ctx) (E : Env) (h : Heap) : Prop where
  mono : ∀ x p q, G x p ≤ G x (p ++ q)
  live : ∀ x p, 1 ≤ G x p → ∀ e ∈ flat (E x), valid h (ex e.1 p)
  sep  : ∀ x y, x ≠ y → ∀ p q, 2 ≤ G x p → 1 ≤ G y q → ∀ a ∈ flat (E x), ∀ b ∈ flat (E y), a.2 = true →
          ¬ ovl (ex a.1 p) (ex b.1 q)
  wf   : ∀ x, Wf (flat (E x))
  typed : ∀ x, Holds (T x) (E x)

/-- `r` was made from `r0`: same object, a part of it, and no older. -/
def ext (r0 r : Ref) : Prop := r0.obj = r.obj ∧ r0.path <+: r.path ∧ r0.stamp ≤ r.stamp

def Cover (G : Ctx) (E : Env) (R : Args) (v : Val) : Prop :=
  ∀ e ∈ v, ∃ a ∈ R, lvl a.excl ≤ G a.var a.path ∧ ∃ e0 ∈ flat (E a.var), ext (ex e0.1 a.path) e.1 ∧
    (e.2 = true → a.excl = true ∧ e0.2 = true)

/-- Only references younger than something `G` may write are ever killed. -/
def Frame (G : Ctx) (E : Env) (h h' : Heap) : Prop :=
  ∀ s, valid h s → valid h' s ∨ ∃ x p, 2 ≤ G x p ∧ kills (under p (flat (E x))) s

structure Post (G : Ctx) (E : Env) (R : Args) (t : Ty) (h h' : Heap) (v : V) : Prop where
  mono  : h.next ≤ h'.next
  frame : Frame G E h h'
  live  : ∀ e ∈ flat v, valid h' e.1
  cover : Cover G E R (flat v)
  wf    : Wf (flat v)
  typed : Has t v

/-! ## Lists of fields, references and values -/

theorem cmp_iff {p q} : cmp p q = true ↔ p <+: q ∨ q <+: p := by simp [cmp]

theorem ovl_symm {a b} (h : ovl a b) : ovl b a := ⟨h.1.symm, h.2.symm⟩

theorem ovl_ext {r0 r s} (e : ext r0 r) (h : ovl r s) : ovl r0 s := by
  refine ⟨e.1.trans h.1, ?_⟩
  rcases h.2 with p | p
  · exact .inl (e.2.1.trans p)
  · rcases Nat.le_total r0.path.length s.path.length with l | l
    · exact .inl (List.prefix_of_prefix_length_le e.2.1 p l)
    · exact .inr (List.prefix_of_prefix_length_le p e.2.1 l)

theorem ex_ex (r p q) : ex (ex r p) q = ex r (p ++ q) := by simp [ex]
theorem ex_nil (r) : ex r [] = r := by simp [ex]
theorem ext_refl (a) : ext a a := ⟨rfl, List.prefix_refl _, Nat.le_refl _⟩
theorem ext_trans {a b c} (x : ext a b) (y : ext b c) : ext a c :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, Nat.le_trans x.2.2 y.2.2⟩
theorem ext_ex {a b} (p) (h : ext (ex a p) b) : ext a b := ⟨h.1, (List.prefix_append _ _).trans h.2.1, h.2.2⟩
theorem ext_more {a b} (h : ext a b) (p) : ext a (ex b p) := ⟨h.1, h.2.1.trans (List.prefix_append _ _), h.2.2⟩

theorem ovl_suf {a b : Ref} {p q} (h : ovl (ex a p) (ex b q)) : ovl a b := by
  have h1 : ovl a (ex b q) :=
    ovl_ext (r := ⟨a.obj, a.path ++ p, max a.stamp a.stamp⟩) ⟨rfl, List.prefix_append _ _, Nat.le_max_right _ _⟩ h
  exact ovl_symm (ovl_ext (r := ⟨b.obj, b.path ++ q, max b.stamp b.stamp⟩)
    ⟨rfl, List.prefix_append _ _, Nat.le_max_right _ _⟩ (ovl_symm h1))

theorem ovl_same {a : Ref} {p q} (h : ovl (ex a p) (ex a q)) : cmp p q = true := by
  rw [cmp_iff]
  exact h.2.imp (List.prefix_append_right_inj a.path).1 (List.prefix_append_right_inj a.path).1

/-- The two halves of a place never overlap, however far into them one goes. -/
theorem halves {a : Ref} {s p q} : ¬ ovl (ex (ex a (s ++ [false])) p) (ex (ex a (s ++ [true])) q) := by
  intro h
  rw [ex_ex, ex_ex] at h
  have := cmp_iff.1 (ovl_same h)
  simp [List.append_assoc, List.prefix_append_right_inj] at this

theorem lvl_pos (m) : 1 ≤ lvl m := by cases m <;> simp [lvl]
theorem lvl_and (a b) : lvl (a && b) ≤ lvl b := by cases a <;> cases b <;> simp [lvl]

theorem upd_same {α} (f : Nat → α) (x v) : upd f x v x = v := by simp [upd]
theorem upd_ne {α} (f : Nat → α) {x y} (v) (h : y ≠ x) : upd f x v y = f y := by simp [upd, h]

theorem mem_retag {t m suf v e} : e ∈ retag t m suf v ↔
    ∃ e0 ∈ v, (⟨e0.1.obj, e0.1.path ++ suf, t⟩, e0.2 && m) = e := by simp [retag]

theorem retag_wf {t m suf v} (W : Wf v) : Wf (retag t m suf v) := by
  intro a ha b hb hm ho
  obtain ⟨a0, ha0, rfl⟩ := mem_retag.1 ha
  obtain ⟨b0, hb0, rfl⟩ := mem_retag.1 hb
  simp at hm
  rw [W a0 ha0 b0 hb0 hm.1 (ovl_suf (p := suf) (q := suf) ho)]

/-- A copy refers to nothing that the value did not, and only to read it. -/
theorem copy_flat {t v e} (h : e ∈ flat (copy t v)) : e ∈ retag t false [] (flat v) := by
  induction v with
  | store r => cases h
  | leaf v => exact h
  | node a b iha ihb =>
    simp only [copy, flat, List.mem_append] at h
    obtain ⟨e0, he0, q⟩ := mem_retag.1 (h.elim (fun h => show e ∈ retag t false [] (flat a ++ flat b) by
      obtain ⟨e0, m, q⟩ := mem_retag.1 (iha h); exact mem_retag.2 ⟨e0, List.mem_append_left _ m, q⟩) (fun h => by
      obtain ⟨e0, m, q⟩ := mem_retag.1 (ihb h); exact mem_retag.2 ⟨e0, List.mem_append_right _ m, q⟩))
    exact mem_retag.2 ⟨e0, he0, q⟩

theorem blank_flat (t) : flat (blank t) = [] := by
  induction t with
  | node a b iha ihb => simp [blank, flat, iha, ihb]
  | _ => rfl

theorem blank_has (t) : Has t (blank t) := by
  induction t with
  | plain => rfl
  | view => trivial
  | node a b iha ihb => exact ⟨iha, ihb⟩

/-- What a type with no view in it holds is no reference. -/
theorem no_view {t v} (n : isView real t = false) (H : Has t v) : flat v = [] := by
  induction t generalizing v with
  | plain => cases v <;> simp_all [Has, flat]
  | view => simp [isView] at n
  | node a b iha ihb =>
    simp only [isView, real, Bool.or_eq_false_iff, Bool.true_and] at n
    cases v with
    | node x y => simp only [flat, iha n.1 H.1, ihb n.2 H.2, List.append_nil]
    | store _ => exact H.elim
    | leaf _ => exact H.elim

theorem has_copy {t v s} (H : Has t v) : Has t (copy s v) := by
  induction t generalizing v with
  | plain =>
    cases v with
    | leaf v => simp only [Has] at H; subst H; rfl
    | store _ => exact H.elim
    | node _ _ => exact H.elim
  | view => cases v <;> first | exact H.elim | trivial
  | node a b iha ihb =>
    cases v with
    | node x y => exact ⟨iha H.1, ihb H.2⟩
    | store _ => exact H.elim
    | leaf _ => exact H.elim

theorem holds_copy {t v s} (H : Holds t v) : Has t (copy s v) := by
  rcases H with H | ⟨rfl, r, rfl⟩
  · exact has_copy H
  · rfl

theorem holds_node {a b v} (H : Holds (.node a b) v) :
    ∃ x y, v = .node x y ∧ Has a x ∧ Has b y := by
  rcases H with H | ⟨c, _⟩
  · cases v with
    | node x y => exact ⟨x, y, rfl, H.1, H.2⟩
    | store _ => exact H.elim
    | leaf _ => exact H.elim
  · cases c

/-! ## The heap -/

/-- The dead are old references or everything in a dropped object, and with a part of a reference dies the reference. -/
structure HW (h : Heap) : Prop where
  old  : ∀ s, h.dead s = true → s.obj < h.next ∧ (s.stamp < h.next ∨ ∀ s', s'.obj = s.obj → h.dead s' = true)
  down : ∀ r p, h.dead (ex r p) = true → h.dead r = true

theorem valid_ex {h r} (w : HW h) (v : valid h r) (p) : valid h (ex r p) :=
  ⟨Bool.eq_false_iff.2 fun d => Bool.eq_false_iff.1 v.1 (w.down r p d), v.2⟩

theorem valid_tk {h s} (v : valid h s) : valid (tk h) s :=
  ⟨v.1, Nat.lt_succ_of_lt v.2.1, Nat.lt_succ_of_lt v.2.2⟩

theorem HW.tk {h} (w : HW h) : HW (tk h) :=
  ⟨fun s d => ⟨Nat.lt_succ_of_lt (w.old s d).1, (w.old s d).2.imp (fun l => Nat.lt_succ_of_lt l) id⟩, w.down⟩

/-- A reference that is made now lives, if its object does. -/
theorem retag_live {h m suf v} (w : HW h) (L : ∀ e ∈ v, ∃ s, s.obj = e.1.obj ∧ valid h s) :
    ∀ e ∈ retag h.next m suf v, valid (tk h) e.1 := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := mem_retag.1 he
  obtain ⟨s, o, l⟩ := L e0 he0
  refine ⟨Bool.eq_false_iff.2 fun d => ?_, by rw [← o]; exact Nat.lt_succ_of_lt l.2.1, Nat.lt_succ_self _⟩
  rcases (w.old _ d).2 with q | q
  · exact Nat.lt_irrefl _ q
  · exact Bool.eq_false_iff.1 l.1 (q s o)

theorem killsB_iff {v s} : killsB v s = true ↔ kills v s := by
  simp only [killsB, kills, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, cmp_iff]
  constructor
  · rintro ⟨⟨r, m⟩, hr, ⟨hm, ho⟩, hs⟩
    simp only at hm; subst hm
    exact ⟨r, hr, ho, hs⟩
  · rintro ⟨r, hr, ho, hs⟩
    exact ⟨(r, true), hr, ⟨rfl, ho⟩, hs⟩

theorem claim_dead {h E xs s} : (claim h E xs).dead s = true ↔ h.dead s = true ∨
    (∃ a ∈ xs, a.excl = true ∧ kills (under a.path (flat (E a.var))) s) ∧ s.stamp < h.next := by
  simp only [claim, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, killsB_iff]

/-! ## Keeping the invariant -/

theorem freeze_le (G R x p) : freeze G R x p ≤ G x p := by
  unfold freeze; split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem freeze_one {G R x p} (h : 1 ≤ freeze G R x p) {a} (m : a ∈ R) (e : a.var = x) (c : cmp a.path p = true) :
    a.excl = false := by
  refine Bool.eq_false_iff.2 fun t => ?_
  have q : R.any (fun a => a.var == x && cmp a.path p && a.excl) = true :=
    List.any_eq_true.2 ⟨a, m, by simp [e, c, t]⟩
  simp [freeze, q] at h

theorem freeze_two {G R x p} (h : 2 ≤ freeze G R x p) {a} (m : a ∈ R) (e : a.var = x) : cmp a.path p = false := by
  refine Bool.eq_false_iff.2 fun c => ?_
  have q : R.any (fun a => a.var == x && cmp a.path p) = true := List.any_eq_true.2 ⟨a, m, by simp [e, c]⟩
  unfold freeze at h
  split at h
  · omega
  · have := Nat.min_le_right (G x p) 1
    omega

theorem freeze_nil (G) : freeze G [] = G := by funext x p; simp [freeze]

def Mono (G : Ctx) : Prop := ∀ x p q, G x p ≤ G x (p ++ q)

theorem cmp_shorter {a p q} (h : cmp a (p ++ q) = true) : cmp a p = true := by
  rw [cmp_iff] at h ⊢
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix h (List.prefix_append _ _)
  · exact .inr ((List.prefix_append _ _).trans h)

theorem mono_freeze {G R} (M : Mono G) : Mono (freeze G R) := by
  intro x p q
  have less : ∀ f : Place → Bool, R.any (fun a => a.var == x && cmp a.path (p ++ q) && f a) = true →
      R.any (fun a => a.var == x && cmp a.path p && f a) = true := by
    intro f h
    obtain ⟨a, m, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at h
    exact List.any_eq_true.2 ⟨a, m, by simp [h.1.1, cmp_shorter h.1.2, h.2]⟩
  have l1 := less (fun a => a.excl)
  have l2 := less (fun _ => true)
  simp only [Bool.and_true] at l2
  unfold freeze
  split
  · exact Nat.zero_le _
  · rename_i a
    rw [ite_eq_right (fun h => a (l1 h))]
    split
    · split
      · have := M x p q; omega
      · have := M x p q; omega
    · rename_i b
      rw [ite_eq_right (fun h => b (l2 h))]; exact M x p q

theorem mono_upd {G n l} (M : Mono G) : Mono (upd G n (fun _ => l)) := by
  intro x p q; unfold upd; split
  · exact Nat.le_refl _
  · exact M x p q

theorem Cover.nil {G E R} : Cover G E R [] := fun _ h => nomatch h

theorem Inv.keep {T G E h h'} (I : Inv T G E h) (F : Frame G E h h') : Inv T G E h' := by
  refine ⟨I.mono, fun x p hx e he => ?_, I.sep, I.wf, I.typed⟩
  rcases F _ (I.live x p hx e he) with v | ⟨y, q, hy, r, hr, ho, hs⟩
  · exact v
  · exfalso
    obtain ⟨e0, he0, hq⟩ := List.mem_map.1 hr
    have m : e0.2 = true := congrArg (·.2) hq
    have q1 : ex e0.1 q = r := congrArg (·.1) hq
    subst q1
    by_cases c : y = x
    · subst c
      have := I.wf y _ he0 _ he m (ovl_suf ho)
      subst this
      exact Nat.lt_irrefl _ hs
    · exact I.sep y x c q p hy hx _ he0 _ he m ho

theorem Inv.tk {T G E h} (I : Inv T G E h) : Inv T G E (tk h) :=
  ⟨I.mono, fun x p hx e he => valid_tk (I.live x p hx e he), I.sep, I.wf, I.typed⟩

theorem retag_cover {T G E h x p m R suf} (I : Inv T G E h) (hl : lvl m ≤ G x p) (hR : (⟨x, p, m⟩ : Place) ∈ R)
    (below : p <+: suf) : Cover G E R (retag h.next m suf (flat (E x))) := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := mem_retag.1 he
  refine ⟨⟨x, p, m⟩, hR, hl, e0, he0, ⟨rfl, ?_, ?_⟩, ?_⟩
  · exact (List.prefix_append_right_inj _).2 below
  · exact Nat.le_of_lt (I.live x p (Nat.le_trans (lvl_pos _) hl) e0 he0).2.2
  · intro q; simp at q; exact ⟨q.2, q.1⟩

/-- Binding covered values while their roots are held keeps the invariant. `new` says which. -/
theorem Inv.binds {T G E R h} {T' : Tys} {G' : Ctx} {E' : Env} (new : Nat → Prop) (I : Inv T G E h) (w : HW h)
    (M : Mono G')
    (old : ∀ x, ¬ new x → E' x = E x ∧ T' x = T x ∧ ∀ p, G' x p ≤ freeze G R x p)
    (C : ∀ x, new x → Cover G E R (flat (E' x))) (L : ∀ x, new x → ∀ e ∈ flat (E' x), valid h e.1)
    (W : ∀ x, new x → Wf (flat (E' x))) (H : ∀ x, new x → Holds (T' x) (E' x))
    (D : ∀ x y, new x → new y → x ≠ y → ∀ p q, 2 ≤ G' x p → 1 ≤ G' y q →
      ∀ a ∈ flat (E' x), ∀ b ∈ flat (E' y), a.2 = true → ¬ ovl (ex a.1 p) (ex b.1 q)) : Inv T' G' E' h := by
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro x p hx e he
    by_cases c : new x
    · exact valid_ex w (L x c e he) p
    · obtain ⟨o1, _, o2⟩ := old x c
      rw [o1] at he
      exact I.live x p (Nat.le_trans hx (Nat.le_trans (o2 p) (freeze_le _ _ _ _))) e he
  · intro x y hxy p q hx hy a ha b hb hm ho
    by_cases cx : new x
    · by_cases cy : new y
      · exact D x y cx cy hxy p q hx hy a ha b hb hm ho
      · obtain ⟨o1, _, o2⟩ := old y cy
        rw [o1] at hb
        have hy' := Nat.le_trans hy (o2 q)
        obtain ⟨z, hz, hl, e0, he0, hext, hmm⟩ := C x cx a ha
        obtain ⟨hz2, he2⟩ := hmm hm
        have two : 2 ≤ G z.var z.path := by rw [hz2] at hl; exact hl
        have one := Nat.le_trans hy' (freeze_le _ _ _ _)
        have o' : ovl (ex e0.1 z.path) (ex b.1 q) := ovl_ext (ext_more hext p) ho
        by_cases c : z.var = y
        · rw [c] at he0
          have := I.wf y _ he0 _ hb he2 (ovl_suf o')
          subst this
          exact Bool.eq_false_iff.1 (freeze_one hy' hz c (ovl_same o')) hz2
        · exact I.sep _ _ c _ _ two one _ he0 _ hb he2 o'
    · obtain ⟨o1, _, o2⟩ := old x cx
      rw [o1] at ha
      have hx' := Nat.le_trans hx (o2 p)
      have two := Nat.le_trans hx' (freeze_le _ _ _ _)
      by_cases cy : new y
      · obtain ⟨z, hz, hl, e0, he0, hext, _⟩ := C y cy b hb
        have o' : ovl (ex a.1 p) (ex e0.1 z.path) := ovl_symm (ovl_ext (ext_more hext q) (ovl_symm ho))
        by_cases c : z.var = x
        · rw [c] at he0
          have := I.wf x _ ha _ he0 hm (ovl_suf o')
          subst this
          exact Bool.eq_false_iff.1 (freeze_two hx' hz c) (ovl_same (ovl_symm o'))
        · exact I.sep _ _ (Ne.symm c) _ _ two (Nat.le_trans (lvl_pos _) hl) _ ha _ he0 hm o'
      · obtain ⟨p1, _, p2⟩ := old y cy
        rw [p1] at hb
        exact I.sep _ _ hxy p q two (Nat.le_trans hy (Nat.le_trans (p2 q) (freeze_le _ _ _ _))) _ ha _ hb hm ho
  · intro x
    by_cases c : new x
    · exact W x c
    · rw [(old x c).1]; exact I.wf x
  · intro x
    by_cases c : new x
    · exact H x c
    · rw [(old x c).1, (old x c).2.1]; exact I.typed x

theorem kills_cover {G E R v q s} (C : Cover G E R v) (k : kills (under q v) s) :
    ∃ x p, 2 ≤ G x p ∧ kills (under p (flat (E x))) s := by
  obtain ⟨r, hr, ho, hs⟩ := k
  obtain ⟨e, he, hq⟩ := List.mem_map.1 hr
  have m : e.2 = true := congrArg (·.2) hq
  have q1 : ex e.1 q = r := congrArg (·.1) hq
  subst q1
  obtain ⟨z, _, hl, e0, he0, hext, hmm⟩ := C e he
  obtain ⟨h1, h2⟩ := hmm m
  refine ⟨z.var, z.path, by rw [h1] at hl; exact hl, ex e0.1 z.path, ?_, ovl_ext (ext_more hext q) ho,
    Nat.lt_of_le_of_lt hext.2.2 hs⟩
  exact List.mem_map.2 ⟨e0, he0, by rw [← h2]⟩

/-- Leaving the block that binds `n`. -/
theorem Cover.leave {G G' E R Rn v n} {vn : V} (Cn : Cover G E Rn (flat vn))
    (hG : ∀ x, x ≠ n → ∀ p, G' x p ≤ G x p) (C : Cover G' (upd E n vn) R v) :
    Cover G E (leave real n Rn R) v := by
  intro e he
  obtain ⟨a, ha, hl, e0, he0, hx, hm⟩ := C e he
  by_cases c : a.var = n
  · rw [c, upd_same] at he0
    obtain ⟨b, hb, hl', e1, he1, hx', hm'⟩ := Cn e0 he0
    refine ⟨⟨b.var, b.path, a.excl && b.excl⟩, ?_, Nat.le_trans (lvl_and _ _) hl', e1, he1,
      ext_trans hx' (ext_ex _ hx), ?_⟩
    · simp only [Roots.leave, List.mem_flatMap]
      exact ⟨a, ha, by simp only [c, ite_true, real, List.mem_map]; exact ⟨b, hb, rfl⟩⟩
    · intro q; obtain ⟨q1, q2⟩ := hm q; obtain ⟨q3, q4⟩ := hm' q2
      exact ⟨by simp [q1, q3], q4⟩
  · rw [upd_ne _ _ c] at he0
    refine ⟨a, ?_, Nat.le_trans hl (hG _ c _), e0, he0, hx, hm⟩
    simp only [Roots.leave, List.mem_flatMap]
    exact ⟨a, ha, by simp [c]⟩

/-- Names that the returned value does not refer to are no part of what covers it. -/
theorem Cover.outside {G G' E E' R v} (C : Cover G' E' R v)
    (s : ∀ a ∈ R, E' a.var = E a.var ∧ G' a.var a.path ≤ G a.var a.path) : Cover G E R v := by
  intro e he
  obtain ⟨a, ha, hl, e0, he0, hx, hm⟩ := C e he
  obtain ⟨s1, s2⟩ := s a ha
  rw [s1] at he0
  exact ⟨a, ha, Nat.le_trans hl s2, e0, he0, hx, hm⟩

theorem good_of {T G E h} {xs : Args} (I : Inv T G E h) (hp : ∀ a ∈ xs, lvl a.excl ≤ G a.var a.path) : good h E xs :=
  fun a ha e he => I.live a.var a.path (Nat.le_trans (lvl_pos _) (hp a ha)) e he

/-- Arguments made at one call never overlap, unless both are reads or they are the same one. -/
theorem args_sep {T G E h t} {xs : Args} (I : Inv T G E h) (hp : ∀ a ∈ xs, lvl a.excl ≤ G a.var a.path)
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
  have o : ovl (ex e0.1 a.path) (ex e1.1 b.path) := ho
  by_cases c : a.var = b.var
  · rw [← c] at he1
    have := I.wf a.var e0 he0 e1 he1 hm.1 (ovl_suf o)
    subst this
    have ij := S i j a b ha hb c (ovl_same o) hm.2
    subst ij
    rw [ha] at hb; cases hb
    exact ⟨rfl, rfl⟩
  · exfalso
    rw [hm.2] at pa
    exact I.sep a.var b.var c _ _ pa (Nat.le_trans (lvl_pos _) pb) e0 he0 e1 he1 hm.1 o

theorem Frame.refl (G E h) : Frame G E h h := fun _ v => .inl v
theorem Frame.tk (G E h) : Frame G E h (tk h) := fun _ v => .inl (valid_tk v)

/-- Chain two steps, where the second runs under a context whose writes the first covers. -/
theorem Frame.chain {G E G' E' h h1 h2} (F : Frame G E h h1) (F' : Frame G' E' h1 h2)
    (K : ∀ x p s, 2 ≤ G' x p → kills (under p (flat (E' x))) s → ∃ y q, 2 ≤ G y q ∧ kills (under q (flat (E y))) s) :
    Frame G E h h2 := by
  intro s v
  rcases F s v with v | k
  · rcases F' s v with v | ⟨x, p, hx, k⟩
    · exact .inl v
    · exact .inr (K x p s hx k)
  · exact .inr k

def Good (G : Ctx) (E : Env) (R : Args) (t : Ty) (h : Heap) : Res → Prop
  | .timeout => True
  | .fault => False
  | .ok h' v => Post G E R t h h' v ∧ HW h'

theorem Good.pre {G E R t h h' r} (F : Frame G E h h') (e : h'.next = h.next)
    (g : Good G E R t h' r) : Good G E R t h r := by
  cases r with
  | timeout => trivial
  | fault => exact g
  | ok h2 v =>
    obtain ⟨p, w⟩ := g
    exact ⟨⟨e ▸ p.mono, F.chain p.frame (fun x p s hx k => ⟨x, p, hx, k⟩), p.live, p.cover, p.wf, p.typed⟩, w⟩

theorem claim_frame {G E h} {xs : Args} (hp : ∀ a ∈ xs, lvl a.excl ≤ G a.var a.path) :
    Frame G E h (claim h E xs) := by
  intro s v
  by_cases c : ∃ a ∈ xs, a.excl = true ∧ kills (under a.path (flat (E a.var))) s
  · obtain ⟨a, ha, hm, k⟩ := c
    have := hp a ha; rw [hm] at this
    exact .inr ⟨a.var, a.path, this, k⟩
  · refine .inl ⟨Bool.eq_false_iff.2 fun d => ?_, v.2⟩
    exact (claim_dead.1 d).elim (Bool.eq_false_iff.1 v.1) (fun q => c q.1)

theorem claim_hw {T G E h} {xs : Args} (I : Inv T G E h) (hp : ∀ a ∈ xs, lvl a.excl ≤ G a.var a.path) (w : HW h) :
    HW (claim h E xs) := by
  refine ⟨fun s d => ?_, fun r p d => ?_⟩
  · rcases claim_dead.1 d with d | ⟨⟨a, ha, _, x, hx, ho, _⟩, l⟩
    · exact ⟨(w.old s d).1, (w.old s d).2.imp id (fun q s' hs => claim_dead.2 (.inl (q s' hs)))⟩
    · refine ⟨?_, .inl l⟩
      obtain ⟨e, he, hq⟩ := List.mem_map.1 hx
      have q1 : ex e.1 a.path = x := congrArg (·.1) hq
      rw [← ho.1, ← q1]
      exact (I.live a.var a.path (Nat.le_trans (lvl_pos _) (hp a ha)) e he).2.1
  · rcases claim_dead.1 d with d | ⟨⟨a, ha, hm, x, hx, ho, hs⟩, l⟩
    · exact claim_dead.2 (.inl (w.down r p d))
    · exact claim_dead.2 (.inr ⟨⟨a, ha, hm, x, hx, ⟨ho.1, (ovl_suf (p := []) (by rwa [ex_nil])).2⟩, hs⟩, l⟩)

/-- Reading values of variables to make a new one. -/
theorem made {T G E h t v} {xs : List Nat} (I : Inv T G E h) (w : HW h) (hx : ∀ x ∈ xs, 1 ≤ G x [])
    (H : Has t v) (from_ : ∀ e ∈ flat v, ∃ x ∈ xs, e ∈ retag h.next false [] (flat (E x))) :
    Good G E (of real true t xs) t h (.ok (tk h) v) := by
  have read : ∀ e ∈ flat v, e.2 = false := by
    intro e he
    obtain ⟨x, _, r⟩ := from_ e he
    obtain ⟨e0, _, rfl⟩ := mem_retag.1 r
    simp
  refine ⟨⟨Nat.le_succ _, Frame.tk _ _ _, ?_, ?_, ?_, H⟩, w.tk⟩
  · intro e he
    obtain ⟨x, m, r⟩ := from_ e he
    exact retag_live w (fun e0 he0 => ⟨ex e0.1 [], rfl, I.live x [] (hx x m) e0 he0⟩) e r
  · cases q : isView real t with
    | false => rw [no_view q H]; exact .nil
    | true =>
      intro e he
      obtain ⟨x, m, r⟩ := from_ e he
      refine retag_cover (p := []) (suf := []) (m := false) I (hx x m) ?_ (List.prefix_refl _) e r
      simp only [of, q, Bool.and_self, ite_true, List.mem_flatMap]
      exact ⟨x, m, by simp [one]⟩
  · intro a ha b _ hm
    rw [read a ha] at hm; cases hm

theorem may_one {T G E h x} (I : Inv T G E h) (hx : 1 ≤ G x []) : good h E (one x) :=
  good_of I (by intro a ha; simp [one] at ha; subst ha; exact hx)

/-- A program the rules accept never touches a dead reference, however its branches go and
    however deep its calls nest, when each function is checked only against its own clause. -/
theorem sound (S : Nat → Sig) (body : Nat → Expr) (H : ∀ f, FnOk real S body f) :
    ∀ k T n G E e R t h, Ok real S T n G e R t → Inv T G E h → HW h → (∀ x p, n ≤ x → G x p = 0) →
      Good G E R t h (eval body k n h E e) := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
  intro T n G E e R t h O I w B
  have below : ∀ {x p}, 1 ≤ G x p → x < n := by
    intro x p l
    rcases Nat.lt_or_ge x n with c | c
    · exact c
    · have := B x p c; omega
  have deeper : ∀ (R' : Args) (y : Nat) (p : List Bool), n + 1 ≤ y → upd (freeze G R') n (fun _ => 2) y p = 0 := by
    intro R' y p hy
    rw [upd_ne _ _ (by omega)]
    have := freeze_le G R' y p; rw [B y p (by omega)] at this; omega
  cases O with
  | @refs _ _ _ xs hp hs =>
    replace hs := hs rfl
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    have nx : h.next = (claim h E R).next := rfl
    rw [nx]
    refine ⟨⟨Nat.le_succ _, Frame.tk _ _ _, ?_, ?_, ?_, trivial⟩, w.tk⟩
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_live w (fun e0 he0 => ⟨ex e0.1 a.path, rfl,
        I.live a.var a.path (Nat.le_trans (lvl_pos _) (hp a ha)) e0 he0⟩) e he
    · intro e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
      exact retag_cover I (hp a ha) ha (List.prefix_refl _) e he
    · intro a ha b hb hm ho
      obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨y, hy, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      exact (args_sep I hp hs hi hj ha hb hm ho).2
  | lit => exact ⟨⟨Nat.le_refl _, Frame.refl _ _ _, by simp [flat], .nil, by simp [Wf, flat], rfl⟩, w⟩
  | @read _ _ _ x p hx =>
    have g : good h E [⟨x, p, false⟩] := good_of I (by intro a ha; simp at ha; subst ha; exact hx)
    simp only [eval, ite_eq_left g]
    exact ⟨⟨Nat.le_refl _, Frame.refl _ _ _, by simp [flat], .nil, by simp [Wf, flat], rfl⟩, w⟩
  | @write _ _ _ x p hx =>
    have hp : ∀ a ∈ [(⟨x, p, true⟩ : Place)], lvl a.excl ≤ G a.var a.path := by
      intro a ha; simp at ha; subst ha; exact hx
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    exact ⟨⟨Nat.le_refl _, claim_frame hp, by simp [flat], .nil, by simp [Wf, flat], rfl⟩, claim_hw I hp w⟩
  | @var _ _ _ x hx =>
    simp only [eval, ite_eq_left (may_one I hx)]
    exact made (xs := [x]) I w (by simpa using hx) (holds_copy (I.typed x))
      (fun e he => ⟨x, by simp, copy_flat he⟩)
  | @pair _ _ _ x y hx hy =>
    have g : good h E (one x ++ one y) := good_of I (by
      intro a ha; simp [one] at ha; rcases ha with rfl | rfl
      · exact hx
      · exact hy)
    simp only [eval, ite_eq_left g]
    refine made (xs := [x, y]) I w (by simp [hx, hy]) ⟨holds_copy (I.typed x), holds_copy (I.typed y)⟩ (fun e he => ?_)
    rcases List.mem_append.1 he with he | he
    · exact ⟨x, by simp, copy_flat he⟩
    · exact ⟨y, by simp, copy_flat he⟩
  | @inl _ _ _ x b hx =>
    simp only [eval, ite_eq_left (may_one I hx)]
    refine made (xs := [x]) I w (by simpa using hx) ⟨holds_copy (I.typed x), blank_has b⟩ (fun e he => ?_)
    simp only [flat, blank_flat, List.append_nil] at he
    exact ⟨x, by simp, copy_flat he⟩
  | @inr _ _ _ a y hy =>
    simp only [eval, ite_eq_left (may_one I hy)]
    refine made (xs := [y]) I w (by simpa using hy) ⟨blank_has a, holds_copy (I.typed y)⟩ (fun e he => ?_)
    simp only [flat, blank_flat, List.nil_append] at he
    exact ⟨y, by simp, copy_flat he⟩
  | @fst _ _ _ x a hx ht =>
    simp only [eval, ite_eq_left (may_one I hx)]
    have ty := I.typed x
    cases q : T x with
    | node a' b =>
      rw [q] at ht ty; cases ht
      obtain ⟨u, v, ev, hu, _⟩ := holds_node ty
      rw [ev]
      refine made (xs := [x]) I w (by simpa using hx) (has_copy hu) (fun e he => ⟨x, by simp, ?_⟩)
      obtain ⟨e0, m, r⟩ := mem_retag.1 (copy_flat he)
      exact mem_retag.2 ⟨e0, by rw [ev]; exact List.mem_append_left _ m, r⟩
    | plain => rw [q] at ht; cases ht
    | view => rw [q] at ht; cases ht
  | @snd _ _ _ x b hx ht =>
    simp only [eval, ite_eq_left (may_one I hx)]
    have ty := I.typed x
    cases q : T x with
    | node a b' =>
      rw [q] at ht ty; cases ht
      obtain ⟨u, v, ev, _, hv⟩ := holds_node ty
      rw [ev]
      refine made (xs := [x]) I w (by simpa using hx) (has_copy hv) (fun e he => ⟨x, by simp, ?_⟩)
      obtain ⟨e0, m, r⟩ := mem_retag.1 (copy_flat he)
      exact mem_retag.2 ⟨e0, by rw [ev]; exact List.mem_append_right _ m, r⟩
    | plain => rw [q] at ht; cases ht
    | view => rw [q] at ht; cases ht
  | seq oa ob =>
    simp only [eval]
    have r := ih _ _ _ _ _ _ _ _ oa I w B
    revert r
    cases eval body k n h E _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v1 =>
      intro ⟨p, w1⟩
      have r := ih _ _ _ _ _ _ _ _ ob (I.keep p.frame) w1 B
      simp only
      revert r
      cases eval body k n h1 E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        exact ⟨⟨Nat.le_trans p.mono q.mono, p.frame.chain q.frame (fun x p s hx k => ⟨x, p, hx, k⟩),
          q.live, q.cover, q.wf, q.typed⟩, w2⟩
  | @letE _ _ _ _ _ Ra Rb s _ oa ob =>
    simp only [eval]
    have r := ih _ _ _ _ _ _ _ _ oa I w B
    revert r
    cases eval body k n h E _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v1 =>
      intro ⟨p, w1⟩
      have I1 := I.keep p.frame
      have I2 : Inv (upd T n s) (upd (freeze G Ra) n (fun _ => 2)) (upd E n v1) h1 := by
        refine Inv.binds (R := Ra) (fun x => x = n) I1 w1 (mono_upd (mono_freeze I.mono)) ?_ ?_ ?_ ?_ ?_ ?_
        · intro x c; rw [upd_ne _ _ c, upd_ne _ _ c, upd_ne _ _ c]; exact ⟨rfl, rfl, fun _ => Nat.le_refl _⟩
        · intro x c; subst c; rw [upd_same]; exact p.cover
        · intro x c; subst c; rw [upd_same]; exact p.live
        · intro x c; subst c; rw [upd_same]; exact p.wf
        · intro x c; subst c; rw [upd_same, upd_same]; exact .inl p.typed
        · intro x y a b c; exact absurd (a.trans b.symm) c
      have r := ih _ _ _ _ _ _ _ _ ob I2 w1 (deeper Ra)
      simp only
      revert r
      cases eval body k (n+1) h1 (upd E n v1) _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨Nat.le_trans p.mono q.mono, p.frame.chain q.frame ?_, q.live, ?_, q.wf, q.typed⟩, w2⟩
        · intro x path s hx k
          by_cases c : x = n
          · subst c; rw [upd_same] at k; exact kills_cover p.cover k
          · rw [upd_ne _ _ c] at hx k; exact ⟨x, path, Nat.le_trans hx (freeze_le _ _ _ _), k⟩
        · exact Cover.leave p.cover (fun x c p => by rw [upd_ne _ _ c]; exact freeze_le _ _ _ _) q.cover
  | own ob hn =>
    replace hn := hn rfl
    simp only [eval]
    have fresh : ∀ x p, x ≠ n → 1 ≤ G x p → ∀ e ∈ flat (E x), e.1.obj ≠ h.next := fun x p _ hx e he =>
      Nat.ne_of_lt (I.live x p hx e he).2.1
    have I2 : Inv (upd T n .plain) (upd G n (fun _ => 2)) (upd E n (.store ⟨h.next, [], h.next⟩)) (tk h) := by
      refine ⟨mono_upd I.mono, ?_, ?_, ?_, ?_⟩
      · intro x p hx e he
        by_cases c : x = n
        · subst c; rw [upd_same] at he; simp [flat] at he; subst he
          refine ⟨Bool.eq_false_iff.2 fun d => ?_, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          exact Nat.lt_irrefl _ (w.old _ d).1
        · rw [upd_ne _ _ c] at hx he; exact valid_tk (I.live x p hx e he)
      · intro x y hxy p q hx hy a ha b hb hm ho
        by_cases cx : x = n
        · subst cx; have cy : y ≠ x := fun c => hxy c.symm
          rw [upd_same] at ha; rw [upd_ne _ _ cy] at hy hb; simp [flat] at ha; subst ha
          exact fresh y q cy hy b hb ho.1.symm
        · rw [upd_ne _ _ cx] at hx ha
          by_cases cy : y = n
          · subst cy; rw [upd_same] at hb; simp [flat] at hb; subst hb
            exact fresh x p cx (by omega) a ha ho.1
          · rw [upd_ne _ _ cy] at hy hb; exact I.sep x y hxy p q hx hy a ha b hb hm ho
      · intro x
        by_cases c : x = n
        · subst c; rw [upd_same]; intro a ha b hb _ _; simp [flat] at ha hb; rw [ha, hb]
        · rw [upd_ne _ _ c]; exact I.wf x
      · intro x
        by_cases c : x = n
        · subst c; rw [upd_same, upd_same]; exact .inr ⟨rfl, _, rfl⟩
        · rw [upd_ne _ _ c, upd_ne _ _ c]; exact I.typed x
    have B2 : ∀ x p, n+1 ≤ x → upd G n (fun _ => 2) x p = 0 := by
      intro x p hx; rw [upd_ne _ _ (by omega)]; exact B x p (by omega)
    have r := ih _ _ _ _ _ _ _ _ ob I2 w.tk B2
    revert r
    cases eval body k (n+1) (tk h) (upd E n (.store ⟨h.next, [], h.next⟩)) _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h1 v =>
      intro ⟨q, w1⟩
      have C : Cover G E R (flat v) := q.cover.outside fun a ha => by
        rw [upd_ne _ _ (hn a ha), upd_ne _ _ (hn a ha)]; exact ⟨rfl, Nat.le_refl _⟩
      have dropped : ∀ s, (h1.dead s || s.obj == h.next) = true ↔ h1.dead s = true ∨ s.obj = h.next := by simp
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, ?_, ?_, C, q.wf, q.typed⟩, ?_, ?_⟩
      · intro s vs
        rcases q.frame s (valid_tk vs) with v1 | ⟨x, p, hx, r, hr, ho, hs⟩
        · refine .inl ⟨Bool.eq_false_iff.2 fun d => ?_, v1.2⟩
          exact ((dropped s).1 d).elim (Bool.eq_false_iff.1 v1.1) (Nat.ne_of_lt vs.2.1)
        · by_cases c : x = n
          · subst c; rw [upd_same] at hr; simp [under, flat, ex] at hr; subst hr
            exact absurd ho.1.symm (Nat.ne_of_lt vs.2.1)
          · rw [upd_ne _ _ c] at hx hr; exact .inr ⟨x, p, hx, r, hr, ho, hs⟩
      · intro e he
        obtain ⟨a, ha, hl, e0, he0, hx, _⟩ := C e he
        have ne := fresh a.var a.path (hn a ha) (Nat.le_trans (lvl_pos _) hl) e0 he0
        refine ⟨Bool.eq_false_iff.2 fun d => ?_, (q.live e he).2⟩
        exact ((dropped _).1 d).elim (Bool.eq_false_iff.1 (q.live e he).1) (fun d => ne (hx.1.trans d))
      · intro s d
        rcases (dropped s).1 d with d | d
        · exact ⟨(w1.old s d).1, (w1.old s d).2.imp id (fun q s' hs => (dropped s').2 (.inl (q s' hs)))⟩
        · exact ⟨by rw [d]; exact q.mono, .inr (fun s' hs => (dropped s').2 (.inr (hs.trans d)))⟩
      · intro r p d
        exact (dropped r).2 (((dropped _).1 d).imp (w1.down r p) id)
  | @parts _ _ _ x path m _ Rb _ hl ob =>
    have hp : ∀ a ∈ [(⟨x, path, m⟩ : Place)], lvl a.excl ≤ G a.var a.path := by
      intro a ha; simp at ha; subst ha; exact hl
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    have nx : h.next = (claim h E [⟨x, path, m⟩]).next := rfl
    rw [nx]
    generalize claim h E [⟨x, path, m⟩] = h at *
    have hx1 := Nat.le_trans (lvl_pos _) hl
    have xn : x < n := below hx1
    have cv (c : Bool) : Cover G E [⟨x, path, m⟩] (retag h.next m (path ++ [c]) (flat (E x))) :=
      retag_cover I hl (by simp) (List.prefix_append _ _)
    have lv (c : Bool) := retag_live (m := m) (suf := path ++ [c]) w
      (fun e0 he0 => ⟨ex e0.1 path, rfl, I.live x path hx1 e0 he0⟩)
    have dis : ∀ c d : Bool, c ≠ d → ∀ p q, ∀ a ∈ retag h.next m (path ++ [c]) (flat (E x)),
        ∀ b ∈ retag h.next m (path ++ [d]) (flat (E x)), a.2 = true → ¬ ovl (ex a.1 p) (ex b.1 q) := by
      intro c d hcd p q a ha b hb hm ho
      obtain ⟨a0, ha0, rfl⟩ := mem_retag.1 ha
      obtain ⟨b0, hb0, rfl⟩ := mem_retag.1 hb
      simp at hm
      have o : ovl (ex (ex a0.1 (path ++ [c])) p) (ex (ex b0.1 (path ++ [d])) q) := ho
      have := I.wf x a0 ha0 b0 hb0 hm.1 (ovl_suf (ovl_suf o))
      subst this
      cases c <;> cases d
      · exact hcd rfl
      · exact halves o
      · exact halves (ovl_symm o)
      · exact hcd rfl
    have nn : n ≠ n+1 := by omega
    have I2 : Inv (upd (upd T n .view) (n+1) .view)
        (upd (upd (freeze G [⟨x, path, m⟩]) n (fun _ => lvl m)) (n+1) (fun _ => lvl m))
        (upd (upd E n (.leaf (retag h.next m (path ++ [false]) (flat (E x))))) (n+1)
          (.leaf (retag h.next m (path ++ [true]) (flat (E x))))) (tk h) := by
      refine Inv.binds (R := [⟨x, path, m⟩]) (fun y => y = n ∨ y = n+1) I.tk w.tk
        (mono_upd (mono_upd (mono_freeze I.mono))) ?_ ?_ ?_ ?_ ?_ ?_
      · intro y c
        have c1 : y ≠ n := fun q => c (.inl q)
        have c2 : y ≠ n+1 := fun q => c (.inr q)
        simp only [upd_ne _ _ c2, upd_ne _ _ c1]; exact ⟨trivial, trivial, fun _ => Nat.le_refl _⟩
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact cv _
        · rw [upd_same]; exact cv _
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact lv _
        · rw [upd_same]; exact lv _
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_same]; exact retag_wf (I.wf x)
        · rw [upd_same]; exact retag_wf (I.wf x)
      · rintro y (c | c) <;> subst c
        · rw [upd_ne _ _ nn, upd_ne _ _ nn, upd_same, upd_same]; exact .inl trivial
        · rw [upd_same, upd_same]; exact .inl trivial
      · rintro y z (c | c) (d | d) hyz p q _ _ <;> subst c
        · exact absurd d.symm hyz
        · subst d; rw [upd_ne _ _ nn, upd_same, upd_same]; exact dis _ _ (by decide) _ _
        · subst d; rw [upd_same, upd_ne _ _ nn, upd_same]; exact dis _ _ (by decide) _ _
        · exact absurd d.symm hyz
    have B2 : ∀ y p, n+2 ≤ y →
        upd (upd (freeze G [⟨x, path, m⟩]) n (fun _ => lvl m)) (n+1) (fun _ => lvl m) y p = 0 := by
      intro y p hy; rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]
      have := freeze_le G [⟨x, path, m⟩] y p; rw [B y p (by omega)] at this; omega
    have r := ih _ _ _ _ _ _ _ _ ob I2 w.tk B2
    revert r
    change _ → Good _ _ _ _ _ (eval body k (n+2) (tk h) _ _)
    cases eval body k (n+2) (tk h) _ _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h2 v2 =>
      intro ⟨q, w2⟩
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, (Frame.tk _ _ _).chain q.frame ?_, q.live, ?_, q.wf, q.typed⟩, w2⟩
      · intro y p s hy k
        by_cases c2 : y = n+1
        · subst c2; rw [upd_same] at k; exact kills_cover (cv true) k
        · rw [upd_ne _ _ c2] at hy k
          by_cases c1 : y = n
          · subst c1; rw [upd_same] at k; exact kills_cover (cv false) k
          · rw [upd_ne _ _ c1] at hy k; exact ⟨y, p, Nat.le_trans hy (freeze_le _ _ _ _), k⟩
      · have C1 : Cover (upd G n (fun _ => 2)) (upd E n (.leaf (retag h.next m (path ++ [false]) (flat (E x)))))
            [⟨x, path, m⟩] (flat (.leaf (retag h.next m (path ++ [true]) (flat (E x))))) :=
          (cv true).outside fun a ha => by
            simp at ha; subst ha
            have ne : x ≠ n := Nat.ne_of_lt xn
            simp only [upd_ne _ _ ne]; exact ⟨trivial, Nat.le_refl _⟩
        have C2 := Cover.leave C1 (fun y c p => by
          rw [upd_ne _ _ c]
          by_cases d : y = n
          · subst d; rw [upd_same, upd_same]; cases m <;> simp [lvl]
          · rw [upd_ne _ _ d, upd_ne _ _ d]; exact freeze_le _ _ _ _) q.cover
        exact Cover.leave (vn := .leaf _) (cv false) (fun y c p => by rw [upd_ne _ _ c]; exact Nat.le_refl _) C2
  | @copies _ _ _ x path _ Rb _ hl ob hn =>
    have g : good h E [⟨x, path, false⟩] := good_of I (by intro a ha; simp at ha; subst ha; exact hl)
    simp only [eval, ite_eq_left g]
    have nn : n ≠ n+1 := by omega
    have I2 : Inv (upd (upd T n .plain) (n+1) .plain) (upd (upd G n (fun _ => 2)) (n+1) (fun _ => 2))
        (upd (upd E n (.leaf [])) (n+1) (.leaf [])) h := by
      have empty : ∀ y, y = n ∨ y = n+1 → upd (upd E n (.leaf [])) (n+1) (.leaf []) y = .leaf [] ∧
          upd (upd T n .plain) (n+1) .plain y = .plain := by
        rintro y (c | c) <;> subst c
        · simp only [upd_ne _ _ nn, upd_same, and_self]
        · simp only [upd_same, and_self]
      refine Inv.binds (R := []) (fun y => y = n ∨ y = n+1) I w (mono_upd (mono_upd I.mono)) ?_ ?_ ?_ ?_ ?_ ?_
      · intro y c
        have c1 : y ≠ n := fun q => c (.inl q)
        have c2 : y ≠ n+1 := fun q => c (.inr q)
        simp only [upd_ne _ _ c2, upd_ne _ _ c1, freeze_nil]; exact ⟨trivial, trivial, fun _ => Nat.le_refl _⟩
      · intro y c; rw [(empty y c).1]; exact .nil
      · intro y c; rw [(empty y c).1]; simp [flat]
      · intro y c; rw [(empty y c).1]; simp [Wf, flat]
      · intro y c; rw [(empty y c).1, (empty y c).2]; exact .inl rfl
      · intro y z c _ _ p q _ _ a ha
        rw [(empty y c).1] at ha; cases ha
    have B2 : ∀ y p, n+2 ≤ y → upd (upd G n (fun _ => 2)) (n+1) (fun _ => 2) y p = 0 := by
      intro y p hy; rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]; exact B y p (by omega)
    have r := ih _ _ _ _ _ _ _ _ ob I2 w B2
    revert r
    cases eval body k (n+2) h _ _ with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h2 v2 =>
      intro ⟨q, w2⟩
      refine ⟨⟨q.mono, fun s vs => ?_, q.live, q.cover.outside (fun a ha => ?_), q.wf, q.typed⟩, w2⟩
      · rcases q.frame s vs with v1 | ⟨y, p, hy, k⟩
        · exact .inl v1
        · by_cases c2 : y = n+1
          · subst c2; rw [upd_same] at k; obtain ⟨_, hr, _⟩ := k; cases hr
          · rw [upd_ne _ _ c2] at hy k
            by_cases c1 : y = n
            · subst c1; rw [upd_same] at k; obtain ⟨_, hr, _⟩ := k; cases hr
            · rw [upd_ne _ _ c1] at hy k; exact .inr ⟨y, p, hy, k⟩
      · simp only [upd_ne _ _ (hn a ha).2, upd_ne _ _ (hn a ha).1]; exact ⟨trivial, Nat.le_refl _⟩
  | choice oa ob =>
    simp only [eval]
    have I' : Inv T G E { h with tick := h.tick + 1 } := ⟨I.mono, I.live, I.sep, I.wf, I.typed⟩
    have w' : HW { h with tick := h.tick + 1 } := ⟨w.old, w.down⟩
    split
    · have r := ih _ _ _ _ _ _ _ _ oa I' w' B
      revert r
      cases eval body k n { h with tick := h.tick + 1 } E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨q.mono, q.frame, q.live, fun e he => ?_, q.wf, q.typed⟩, w2⟩
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_left _ ha, r⟩
    · have r := ih _ _ _ _ _ _ _ _ ob I' w' B
      revert r
      cases eval body k n { h with tick := h.tick + 1 } E _ with
      | timeout => intro _; trivial
      | fault => intro r; exact r.elim
      | ok h2 v2 =>
        intro ⟨q, w2⟩
        refine ⟨⟨q.mono, q.frame, q.live, fun e he => ?_, q.wf, q.typed⟩, w2⟩
        obtain ⟨a, ha, r⟩ := q.cover e he; exact ⟨a, List.mem_append_right _ ha, r⟩
  | @call _ _ _ f xs hp hs hm =>
    replace hs := hs rfl
    have g := good_of I hp
    simp only [eval, ite_eq_left g]
    refine Good.pre (claim_frame hp) rfl ?_
    replace w := claim_hw I hp w
    replace I := I.keep (claim_frame hp)
    have nx : h.next = (claim h E xs).next := rfl
    rw [nx]
    generalize claim h E xs = h at *
    have len : (S f).modes.length = xs.length := by rw [← hm]; simp
    have at_ : ∀ i : Nat, (S f).modes[i]? = xs[i]?.map (fun a : Place => a.excl) := by intro i; rw [← hm, List.getElem?_map]
    have st : ∀ i p, 1 ≤ start (S f).modes i p →
        ∃ b, xs[i]? = some b ∧ start (S f).modes i p = lvl b.excl ∧ params E h.next xs i = .leaf (argVal E h.next b) := by
      intro i p hi
      unfold start at hi ⊢; unfold params
      rw [at_] at hi ⊢
      cases q : xs[i]? with
      | none => rw [q] at hi; simp at hi
      | some b => exact ⟨b, rfl, rfl, rfl⟩
    have value : ∀ i, (∃ b, xs[i]? = some b ∧ flat (params E h.next xs i) = argVal E h.next b) ∨
        flat (params E h.next xs i) = [] := by
      intro i; unfold params
      cases q : xs[i]? with
      | none => exact .inr rfl
      | some b => exact .inl ⟨b, rfl, rfl⟩
    have cv : ∀ i, Cover G E xs (flat (params E h.next xs i)) := by
      intro i
      rcases value i with ⟨b, hb, pb⟩ | pb <;> rw [pb]
      · exact retag_cover I (hp b (List.mem_of_getElem? hb)) (List.mem_of_getElem? hb) (List.prefix_refl _)
      · exact .nil
    have M : Mono (start (S f).modes) := fun _ _ _ => Nat.le_refl _
    have I2 : Inv (startT (S f).modes) (start (S f).modes) (params E h.next xs) (tk h) := by
      refine Inv.binds (R := xs) (fun _ => True) I.tk w.tk M (fun _ c => absurd trivial c) (fun i _ => cv i) ?_ ?_ ?_ ?_
      · intro i _
        rcases value i with ⟨b, hb, pb⟩ | pb <;> rw [pb]
        · exact retag_live w (fun e0 he0 => ⟨ex e0.1 b.path, rfl, I.live b.var b.path
            (Nat.le_trans (lvl_pos _) (hp b (List.mem_of_getElem? hb))) e0 he0⟩)
        · simp
      · intro i _
        rcases value i with ⟨b, _, pb⟩ | pb <;> rw [pb]
        · exact retag_wf (I.wf b.var)
        · simp [Wf]
      · intro i _
        refine .inl ?_
        unfold startT params
        rw [at_]
        cases q : xs[i]? with
        | none => exact rfl
        | some b => trivial
      · intro i j _ _ hij p q _ _ a ha b hb hma ho
        rcases value i with ⟨c, hc, pc⟩ | pc
        · rcases value j with ⟨d, hd, pd⟩ | pd
          · rw [pc] at ha; rw [pd] at hb
            exact hij (args_sep I hp hs hc hd ha hb hma (ovl_suf ho)).1
          · rw [pd] at hb; cases hb
        · rw [pc] at ha; cases ha
    obtain ⟨Rf, of_, sub⟩ := H f
    replace sub := sub rfl
    rw [len] at of_
    have B2 : ∀ i p, xs.length ≤ i → start (S f).modes i p = 0 := by
      intro i p hi; unfold start; rw [List.getElem?_eq_none (by omega)]
    have r := ih _ _ _ _ _ _ _ _ of_ I2 w.tk B2
    revert r
    change _ → Good _ _ _ _ _ (eval body k xs.length (tk h) _ _)
    cases eval body k xs.length (tk h) (params E h.next xs) (body f) with
    | timeout => intro _; trivial
    | fault => intro r; exact r.elim
    | ok h2 v2 =>
      intro ⟨q, w2⟩
      refine ⟨⟨Nat.le_trans (Nat.le_succ _) q.mono, (Frame.tk _ _ _).chain q.frame ?_, q.live, ?_, q.wf, q.typed⟩, w2⟩
      · intro i p s _ k; exact kills_cover (cv i) k
      · cases v : isView real (S f).ret with
        | false => rw [no_view v q.typed]; exact .nil
        | true =>
          intro e he
          obtain ⟨a, ha, hl, e0, he0, hx, hmm⟩ := q.cover e he
          obtain ⟨b, hb, _, pb⟩ := st a.var a.path (Nat.le_trans (lvl_pos _) hl)
          rw [pb] at he0
          obtain ⟨e1, he1, rfl⟩ := mem_retag.1 he0
          obtain ⟨c, hc, c1, c2, c3⟩ := sub a ha
          replace c2 := c2 rfl
          have pp := hp b (List.mem_of_getElem? hb)
          have older := (I.live b.var b.path (Nat.le_trans (lvl_pos _) pp) e1 he1).2.2
          have far : lvl b.excl ≤ G b.var (b.path ++ c.path) := Nat.le_trans pp (I.mono _ _ _)
          refine ⟨⟨b.var, b.path ++ c.path, c.excl && b.excl⟩, ?_, Nat.le_trans (lvl_and _ _) far, e1, he1, ?_, ?_⟩
          · show _ ∈ callRoots (S f).frm xs
            simp only [callRoots, List.mem_flatMap]
            exact ⟨c, hc, by rw [c1, hb]; simp⟩
          · refine ⟨hx.1, ?_, Nat.le_trans (Nat.le_of_lt older) hx.2.2⟩
            have p0 : (e1.1.path ++ b.path) ++ c.path <+: e.1.path :=
              ((List.prefix_append_right_inj _).2 c2).trans hx.2.1
            simpa [ex, List.append_assoc] using p0
          · intro z; obtain ⟨z1, z2⟩ := hmm z; simp at z2
            exact ⟨by simp [c3 z1, z2.2], z2.1⟩

/-! ## Whole programs -/

def h0 (coin : Nat → Bool) : Heap := ⟨fun _ => false, 0, coin, 0⟩
def T0 : Tys := fun _ => .plain
def G0 : Ctx := fun _ _ => 0
def E0 : Env := fun _ => .leaf []

theorem program_safe (S body) (H : ∀ f, FnOk real S body f) {e R t} (O : Ok real S T0 0 G0 e R t)
    (k coin) : eval body k 0 (h0 coin) E0 e ≠ .fault := by
  have I : Inv T0 G0 E0 (h0 coin) :=
    ⟨fun _ _ _ => Nat.le_refl _, fun _ _ h => absurd h (by simp [G0]), fun _ _ _ _ _ h => absurd h (by simp [G0]),
      fun _ => by simp [Wf, E0, flat], fun _ => .inl rfl⟩
  have r := sound S body H k T0 0 G0 E0 e R t (h0 coin) O I
    ⟨fun _ d => (by simp [h0] at d), fun _ _ d => (by simp [h0] at d)⟩ (fun _ _ _ => rfl)
  intro q; rw [q] at r; exact r

/-! ## Deciding the rules

`check` computes what `Ok` states, for `tools/roots.py`, which asks it about random programs. -/

/-- Whether `G` allows each of `xs` in its mode. -/
def may (G : Ctx) (xs : Args) : Bool := xs.all fun a => decide (lvl a.excl ≤ G a.var a.path)

def sepB (xs : Args) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j =>
    match xs[i]?, xs[j]? with
    | some a, some b => !(a.var == b.var && cmp a.path b.path && a.excl) || i == j
    | _, _ => true

theorem may_iff {G xs} : may G xs = true ↔ ∀ a ∈ xs, lvl a.excl ≤ G a.var a.path := by simp [may]

theorem sepB_iff {xs} : sepB xs = true ↔ Sep xs := by
  simp only [sepB, List.all_eq_true, List.mem_range]
  constructor
  · intro h i j a b hi hj he hc hm
    have x := h i (List.getElem?_eq_some_iff.1 hi).1 j (List.getElem?_eq_some_iff.1 hj).1
    rw [hi, hj] at x
    simpa [he, hc, hm] using x
  · intro h i _ j _
    split
    · rename_i a b hi hj
      cases c : (a.var == b.var && cmp a.path b.path && a.excl)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at c
        simp [h i j a b hi hj c.1.1 c.1.2 c.2]
    · rfl

def check (r : Rules) (S : Nat → Sig) : Tys → Nat → Ctx → Expr → Option (Args × Ty)
  | _, _, G, .refs xs => if may G xs && (!r.apart || sepB xs) then some (xs, .view) else none
  | _, _, _, .lit => some ([], .plain)
  | _, _, G, .read x p => if 1 ≤ G x p then some ([], .plain) else none
  | _, _, G, .write x p => if 2 ≤ G x p then some ([], .plain) else none
  | T, _, G, .var x => if 1 ≤ G x [] then some (of r r.copied (T x) [x], T x) else none
  | T, _, G, .pair x y =>
    if 1 ≤ G x [] ∧ 1 ≤ G y [] then some (of r r.built (.node (T x) (T y)) [x, y], .node (T x) (T y)) else none
  | T, _, G, .inl x b => if 1 ≤ G x [] then some (of r r.built (.node (T x) b) [x], .node (T x) b) else none
  | T, _, G, .inr a y => if 1 ≤ G y [] then some (of r r.built (.node a (T y)) [y], .node a (T y)) else none
  | T, _, G, .fst x => if 1 ≤ G x [] then (lhs (T x)).map fun a => (of r r.taken a [x], a) else none
  | T, _, G, .snd x => if 1 ≤ G x [] then (rhs (T x)).map fun b => (of r r.taken b [x], b) else none
  | T, n, G, .seq a b => (check r S T n G a).bind fun _ => check r S T n G b
  | T, n, G, .letE a b => (check r S T n G a).bind fun A =>
    (check r S (upd T n A.2) (n+1) (upd (if r.bound then freeze G A.1 else G) n (fun _ => 2)) b).map
      fun B => (leave r n A.1 B.1, B.2)
  | T, n, G, .own b => (check r S (upd T n .plain) (n+1) (upd G n (fun _ => 2)) b).bind fun B =>
    if !r.local_ || B.1.all (·.var != n) then some B else none
  | T, n, G, .parts x p m b =>
    if lvl m ≤ G x p then
      (check r S (upd (upd T n .view) (n+1) .view) (n+2)
          (upd (upd (if r.arm then freeze G [⟨x, p, m⟩] else G) n (fun _ => lvl m)) (n+1) (fun _ => lvl m)) b).map
        fun B => (leave r n [⟨x, p, m⟩] (leave r (n+1) [⟨x, p, m⟩] B.1), B.2)
    else none
  | T, n, G, .copies x p b =>
    if 1 ≤ G x p then
      (check r S (upd (upd T n .plain) (n+1) .plain) (n+2) (upd (upd G n (fun _ => 2)) (n+1) (fun _ => 2)) b).bind
        fun B => if B.1.all (fun a => a.var != n && a.var != n+1) then some B else none
    else none
  | T, n, G, .choice a b => (check r S T n G a).bind fun A => (check r S T n G b).bind fun B =>
    if A.2 = B.2 then some (A.1 ++ B.1, B.2) else none
  | _, _, G, .call f xs =>
    if may G xs && (!r.apart || sepB xs) && xs.map (·.excl) == (S f).modes then
      some (if r.called && isView r (S f).ret then callRoots (S f).frm xs else [], (S f).ret) else none

theorem sep_of {r : Rules} {xs} (h : (!r.apart || sepB xs) = true) : r.apart = true → Sep xs := by
  intro a; rw [a] at h; exact sepB_iff.1 (by simpa using h)

theorem sep_to {r : Rules} {xs} (h : r.apart = true → Sep xs) : (!r.apart || sepB xs) = true := by
  cases a : r.apart
  · rfl
  · simpa using sepB_iff.2 (h a)

theorem check_of_ok {r S T n G e R t} (h : Ok r S T n G e R t) : check r S T n G e = some (R, t) := by
  induction h with
  | refs p s => simp only [check, may_iff.2 p, sep_to s, Bool.and_self, ite_true]
  | lit => rfl
  | read h => simp [check, h]
  | write h => simp [check, h]
  | var h => simp [check, h]
  | pair a b => simp [check, a, b]
  | inl h => simp [check, h]
  | inr h => simp [check, h]
  | fst h t => simp [check, h, t]
  | snd h t => simp [check, h, t]
  | seq _ _ a b => simp [check, a, b]
  | letE _ _ a b => simp [check, a, b]
  | @own _ n _ _ Rb _ _ h b =>
    have c : (!r.local_ || Rb.all (fun a : Place => a.var != n)) = true := by
      cases q : r.local_
      · rfl
      · simpa using h q
    simp only [check, b, Option.bind_some, c, ite_true]
  | parts h _ b => simp [check, h, b]
  | @copies _ n _ x p _ Rb _ h _ ne b =>
    have c : Rb.all (fun a : Place => a.var != n && a.var != n+1) = true :=
      List.all_eq_true.2 fun a m => by simp [(ne a m).1, (ne a m).2]
    simp only [check, ite_eq_left h, b, Option.bind_some, c, ite_true]
  | choice _ _ a b => simp [check, a, b]
  | call p s m => simp only [check, may_iff.2 p, sep_to s, m, BEq.rfl, Bool.and_self, ite_true]

theorem ok_of_check {r S} : ∀ {e T n G R t}, check r S T n G e = some (R, t) → Ok r S T n G e R t := by
  intro e
  induction e with
  | refs xs =>
    intro T n G R t h
    simp only [check] at h; split at h
    · rename_i c; simp only [Bool.and_eq_true] at c; cases h; exact .refs (may_iff.1 c.1) (sep_of c.2)
    · cases h
  | lit => intro T n G R t h; cases h; exact .lit
  | read x p =>
    intro T n G R t h
    simp only [check] at h; split at h
    · cases h; exact .read ‹_›
    · cases h
  | write x p =>
    intro T n G R t h
    simp only [check] at h; split at h
    · cases h; exact .write ‹_›
    · cases h
  | var x =>
    intro T n G R t h
    simp only [check] at h; split at h
    · cases h; exact .var ‹_›
    · cases h
  | pair x y =>
    intro T n G R t h
    simp only [check] at h; split at h
    · rename_i c; cases h; exact .pair c.1 c.2
    · cases h
  | inl x b =>
    intro T n G R t h
    simp only [check] at h; split at h
    · cases h; exact .inl ‹_›
    · cases h
  | inr a y =>
    intro T n G R t h
    simp only [check] at h; split at h
    · cases h; exact .inr ‹_›
    · cases h
  | fst x =>
    intro T n G R t h
    simp only [check] at h; split at h
    · obtain ⟨a, q, z⟩ := Option.map_eq_some_iff.1 h; cases z; exact .fst ‹_› q
    · cases h
  | snd x =>
    intro T n G R t h
    simp only [check] at h; split at h
    · obtain ⟨a, q, z⟩ := Option.map_eq_some_iff.1 h; cases z; exact .snd ‹_› q
    · cases h
  | seq a b iha ihb =>
    intro T n G R t h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨_, x, y⟩ := h; exact .seq (iha x) (ihb y)
  | letE a b iha ihb =>
    intro T n G R t h
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, x, _, y, z⟩ := h; cases z; exact .letE (iha x) (ihb y)
  | own b ih =>
    intro T n G R t h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨B, x, y⟩ := h
    split at y
    · rename_i c; cases y
      refine .own (ih x) fun q a m => ?_
      rw [q] at c
      simp at c
      exact c a m
    · cases y
  | parts x p m b ih =>
    intro T n G R t h
    simp only [check] at h; split at h
    · obtain ⟨_, y, z⟩ := Option.map_eq_some_iff.1 h; cases z; exact .parts ‹_› (ih y)
    · cases h
  | copies x p b ih =>
    intro T n G R t h
    simp only [check] at h; split at h
    · obtain ⟨B, y, z⟩ := Option.bind_eq_some_iff.1 h
      split at z
      · rename_i c; cases z
        refine .copies ‹_› (ih y) fun a m => ?_
        have := List.all_eq_true.1 c a m
        simpa using this
      · cases z
    · cases h
  | choice a b iha ihb =>
    intro T n G R t h
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, s⟩, x, ⟨_, u⟩, y, z⟩ := h
    split at z
    · rename_i c; cases z; simp only at c; subst c; exact .choice (iha x) (ihb y)
    · cases z
  | call f xs =>
    intro T n G R t h
    simp only [check] at h; split at h
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; cases h
      exact .call (may_iff.1 c.1.1) (sep_of c.1.2) c.2
    · cases h

/-- The procedure agrees with the rules. -/
theorem check_iff {r S T n G e R t} : check r S T n G e = some (R, t) ↔ Ok r S T n G e R t :=
  ⟨ok_of_check, check_of_ok⟩

def namedB (r : Rules) (frm : Args) (a : Place) : Bool :=
  frm.any fun b => b.var == a.var && (!r.within || b.path.isPrefixOf a.path) && (!a.excl || b.excl)

theorem namedB_iff {r frm a} : namedB r frm a = true ↔ Named r frm a := by
  simp only [namedB, Named, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  cases r.within <;> cases a.excl <;> cases b.excl <;> simp

def fnOkB (r : Rules) (S : Nat → Sig) (body : Nat → Expr) (f : Nat) : Bool :=
  match check r S (startT (S f).modes) (S f).modes.length (start (S f).modes) (body f) with
  | some (R, t) => decide (t = (S f).ret) && (!r.held || R.all (namedB r (S f).frm))
  | none => false

theorem fnOkB_iff {r S body f} : fnOkB r S body f = true ↔ FnOk r S body f := by
  unfold fnOkB FnOk
  constructor
  · intro h
    split at h
    · rename_i R t e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      refine ⟨R, ok_of_check e, fun q a m => namedB_iff.1 ?_⟩
      rw [q] at h
      exact List.all_eq_true.1 (by simpa using h) a m
    · cases h
  · intro ⟨R, o, s⟩
    rw [check_of_ok o]
    cases q : r.held
    · simp
    · simpa using fun a m => namedB_iff.2 (s q a m)

/-- A whole program as a list of functions, each with its signature and body, and what runs first. -/
def sigs (fns : List (Sig × Expr)) (f : Nat) : Sig := (fns[f]?.map (·.1)).getD ⟨[], [], .view⟩
def bodies (fns : List (Sig × Expr)) (f : Nat) : Expr := (fns[f]?.map (·.2)).getD (.refs [])
def accepts (r : Rules) (fns : List (Sig × Expr)) (e : Expr) : Bool :=
  (List.range fns.length).all (fnOkB r (sigs fns) (bodies fns)) && (check r (sigs fns) T0 0 G0 e).isSome

theorem accepts_safe {fns e} (h : accepts real fns e = true) (k coin) :
    eval (bodies fns) k 0 (h0 coin) E0 e ≠ .fault := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  obtain ⟨hf, ⟨R, t⟩, m⟩ := h
  refine program_safe (sigs fns) (bodies fns) (fun f => ?_) (ok_of_check m) k coin
  by_cases c : f < fns.length
  · exact fnOkB_iff.1 (hf f c)
  · have s : sigs fns f = ⟨[], [], .view⟩ := by simp [sigs, List.getElem?_eq_none (Nat.le_of_not_lt c)]
    have b : bodies fns f = .refs [] := by simp [bodies, List.getElem?_eq_none (Nat.le_of_not_lt c)]
    refine ⟨[], ?_, by simp⟩
    rw [s, b]
    exact .refs (by simp) (fun _ i j a b hi => by simp at hi)

/-! ## Without any one rule a program goes wrong

  Each program is refused, is accepted without one rule, and then touches a dead reference. -/

def Res.faulted : Res → Bool
  | .fault => true
  | _ => false

def Shown (r : Rules) (fns : List (Sig × Expr)) (e : Expr) : Bool :=
  !accepts real fns e && accepts r fns e && (eval (bodies fns) 20 0 (h0 fun _ => true) E0 e).faulted

/-- All of variable `x`, to read. -/
def rd (x : Nat) : Place := ⟨x, [], false⟩
/-- `var s; let x = { let v = s[..]; …inner… }; change s; read x`: variable 0 is `s`, and `inner` sees the view as 1. -/
def kept (inner : Expr) : Expr :=
  .own (.letE (.letE (.refs [rd 0]) inner) (.seq (.write 0 []) (.read 1 [])))
/-- `fn f(a) -> str from a { a }`, and with other clauses or another body. -/
def give (frm : Args) (of_ : Args) : Sig × Expr := (⟨[false], frm, .view⟩, .refs of_)

example : Shown { built := false } [] (kept (.pair 1 1)) = true := by decide
/-- `ok` of a view, where the other side has none. -/
example : Shown { any := false } [] (kept (.inr .plain 1)) = true := by decide
/-- An element of a list of views. -/
example : Shown { taken := false } [] (kept (.letE (.pair 1 1) (.fst 2))) = true := by decide
example : Shown { copied := false } [] (kept (.var 1)) = true := by decide
example : Shown { left := false } [] (kept (.refs [rd 1])) = true := by decide
example : Shown { called := false } [give [rd 0] [rd 0]] (kept (.call 0 [rd 1])) = true := by decide
/-- A function that says `from const`, a `from` that names nothing, and gives back its parameter. -/
example : Shown { held := false } [give [] [rd 0]] (kept (.call 0 [rd 1])) = true := by decide
/-- `from a.0` that gives back `a.1`, and the caller changes `s.1`. -/
example : Shown { within := false } [give [⟨0, [false], false⟩] [⟨0, [true], false⟩]]
    (.own (.letE (.call 0 [rd 0]) (.seq (.write 0 [true]) (.read 1 [])))) = true := by decide
example : Shown { bound := false } [] (.own (.letE (.refs [rd 0]) (.seq (.write 0 []) (.read 1 [])))) = true := by decide
example : Shown { local_ := false } [] (.letE (.own (.refs [rd 0])) (.read 0 [])) = true := by decide
example : Shown { arm := false } [] (.own (.parts 0 [] false (.seq (.write 0 []) (.read 1 [])))) = true := by decide
/-- `f(mut s, mut s)`, where `f` lends from one and changes the other. -/
example : Shown { apart := false }
    [(⟨[true, true], [], .plain⟩, .letE (.refs [⟨0, [], true⟩]) (.seq (.write 1 []) (.seq (.read 2 []) .lit)))]
    (.own (.call 0 [⟨0, [], true⟩, ⟨0, [], true⟩])) = true := by decide

/-! ## What is accepted -/

/-- `from a.0` leaves only `s.0` held: `s.1` may be changed beside the result. -/
example : accepts real [give [⟨0, [false], false⟩] [⟨0, [false], false⟩]]
    (.own (.letE (.call 0 [rd 0]) (.seq (.write 0 [true]) (.read 1 [])))) = true := by decide
/-- An arm whose names do not refer holds nothing. -/
example : accepts real [] (.own (.copies 0 [] (.write 0 []))) = true := by decide
/-- `fn word(r: mut reader) -> str from r`: the argument is passed by `mut`, and `from` gives back a read. -/
def word : Sig × Expr := (⟨[true], [rd 0], .view⟩, .seq (.write 0 []) (.refs [rd 0]))
/-- `r` may be read beside the result, and not written. -/
example : accepts real [word] (.own (.letE (.call 0 [⟨0, [], true⟩]) (.seq (.read 0 []) (.read 1 [])))) = true := by decide
example : accepts real [word] (.own (.letE (.call 0 [⟨0, [], true⟩]) (.write 0 []))) = false := by decide

end Roots

#print axioms Roots.program_safe
#print axioms Roots.check_iff
#print axioms Roots.accepts_safe
