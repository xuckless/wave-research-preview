/-
  Cancel.lean: LINEAR VALUES, CANCELLATION and NURSERIES in one model.

  Linear.lean proves that one function consumes its linear values on every exit, with cancellation as
  one more exit that happens at once. Here cleanup runs step by step and may itself wait, tasks take
  turns in any order, and a nursery cancels its tasks and its own block when one of them fails or its
  time is up.

  A state holds tasks, nurseries and a history for every value and every deferred statement. Nothing
  stops a wrong program: consuming twice just writes `con` twice into the history. The theorems say
  what the histories of an accepted program look like.

  A block `{ a; defer c; b }` is written `seq a (defer c b)`: the second part is what the `defer` covers.
  A call is written with its body in place.

  Left out: values on their way into a call, linear parts of other values, `replace`, loops over
  iterators, `with`, locks, channels, `par for`, the slots of a `nursery[4]`, which error a nursery
  fails with, traps and the five seconds. A task that is cancelled may notice it late or never.
  Names are not scoped: what a block leaves behind is refused at the end of the task, not of the block.
-/
namespace Cancel

abbrev Name := Nat
def upd {α} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun n => if n = x then v else f n

inductive Cmd where
  | skip
  | acq (x : Name)                         -- `let x = open()`
  | use (x : Name)                         -- `x` is lent to a call
  | con (x : Name)                         -- `close(move x)`
  | await                                  -- a pause: goes on, or notices that it is cancelled
  | fail | ret | brk
  | seq (a b : Cmd) | ite (a b : Cmd) | loop (b : Cmd)
  | call (c : Cmd)                         -- a function, which `ret` leaves
  | rescue (a b : Cmd)                      -- `a catch e { b }`
  | shield (c : Cmd)                       -- `drain`, `close`, `discard`, `persist`
  | defer (err : Bool) (xs : List Name) (c b : Cmd)
      -- `defer c`, or `errdefer c` when `err`; `xs` are the names that `c` moves; then `b`
  | nursery (fl dl : Bool) (b : Cmd)       -- `fl`: it can fail; `dl`: it has a `within`
  | spawn (j : Nat) (mv rf : List Name) (c : Cmd)
      -- into the `j`th open nursery from inside; takes `mv` along by move and refers to `rf`

/-- How a piece of code ends. -/
inductive How where
  | norm | err | canc | ret | brk
deriving DecidableEq

/-- What happened to a value (the first three) or to a deferred statement. -/
inductive Ev where
  | acq | use | con
  | reg (err : Bool) | beg | fin | off
deriving DecidableEq

inductive Frame where
  | seq (c : Cmd) | loop (b : Cmd) | fn | rescue (c : Cmd)
  | dfr (i : Nat) (err : Bool) (xs : List Name) (c : Cmd)       -- waits for the end of its block
  | cl (i : Nat) (err : Bool) (h : How)                         -- runs now; then the exit `h` goes on
  | nurs (n : Nat) (fl : Bool)

inductive Ctl where
  | new (c : Cmd) | run (c : Cmd) | out (h : How)

structure Task where
  home : Nat                               -- the nursery it was started in
  env  : Name → Nat × Bool                 -- the value a name stands for, and whether it is still here
  ctl  : Ctl
  k    : List Frame

structure Nur where
  failed : Bool := false                   -- a task or the block failed, or time is up
  fl : Bool := false
  dl : Bool := false
  up : Option Nat := none                  -- the nursery whose cancelling reaches this one

structure St where
  task : Nat → Option Task
  nur  : Nat → Nur
  hp   : Nat → List Ev                     -- the history of each value and deferred statement, latest first
  next : Nat                               -- values, deferred statements, tasks and nurseries share one count

/-- Rules of the language that can be switched off, to show what they are for. -/
structure Rules where
  shields : Bool                           -- cleanup is shielded from cancellation
  starts  : Bool                           -- every spawned task starts
  waits   : Bool                           -- a nursery waits for its tasks
def real : Rules := ⟨true, true, true⟩

/-! ## Running -/

/-- The nearest nursery whose cancelling is noticed here. Cleanup hides those outside it. -/
def upOf (r : Rules) (home : Nat) : List Frame → Option Nat
  | [] => some home
  | .nurs n _ :: _ => some n
  | .cl _ _ _ :: k => if r.shields then none else upOf r home k
  | _ :: k => upOf r home k

def seen : Nat → (Nat → Nur) → Nat → Bool
  | 0, _, _ => false
  | f + 1, nur, n => (nur n).failed || match (nur n).up with | some m => seen f nur m | none => false
/-- Nursery `n` is cancelled, by itself or from outside. -/
def Seen (nur : Nat → Nur) (n : Nat) : Prop := ∃ f, seen f nur n = true
def Sees (r : Rules) (nur : Nat → Nur) (home : Nat) (k : List Frame) : Prop :=
  ∃ u, upOf r home k = some u ∧ Seen nur u

/-- The `j`th open nursery. A deferred statement does not see those outside it. -/
def nth : List Frame → Nat → Option Nat
  | .nurs n _ :: _, 0 => some n
  | .nurs _ _ :: k, j + 1 => nth k j
  | .cl _ _ _ :: _, _ => none
  | [], _ => none
  | _ :: k, j => nth k j

/-- Steps that touch neither values nor other tasks. -/
inductive Pure : Ctl → List Frame → Ctl → List Frame → Prop where
  | start {c k} : Pure (.new c) k (.run c) k
  | skip {k} : Pure (.run .skip) k (.out .norm) k
  | await {k} : Pure (.run .await) k (.out .norm) k
  | fail {k} : Pure (.run .fail) k (.out .err) k
  | ret {k} : Pure (.run .ret) k (.out .ret) k
  | brk {k} : Pure (.run .brk) k (.out .brk) k
  | seq {a b k} : Pure (.run (.seq a b)) k (.run a) (.seq b :: k)
  | iteL {a b k} : Pure (.run (.ite a b)) k (.run a) k
  | iteR {a b k} : Pure (.run (.ite a b)) k (.run b) k
  | loop0 {b k} : Pure (.run (.loop b)) k (.out .norm) k
  | loopS {b k} : Pure (.run (.loop b)) k (.run b) (.loop b :: k)
  | call {c k} : Pure (.run (.call c)) k (.run c) (.fn :: k)
  | rescue {a b k} : Pure (.run (.rescue a b)) k (.run a) (.rescue b :: k)
  | seqN {c k} : Pure (.out .norm) (.seq c :: k) (.run c) k
  | seqX {c k h} : h ≠ .norm → Pure (.out h) (.seq c :: k) (.out h) k
  | loopN {b k} : Pure (.out .norm) (.loop b :: k) (.run (.loop b)) k
  | loopB {b k} : Pure (.out .brk) (.loop b :: k) (.out .norm) k
  | loopX {b k h} : h ≠ .norm → h ≠ .brk → Pure (.out h) (.loop b :: k) (.out h) k
  | fnR {k} : Pure (.out .ret) (.fn :: k) (.out .norm) k
  | fnX {k h} : h ≠ .ret → Pure (.out h) (.fn :: k) (.out h) k
  | catchE {b k} : Pure (.out .err) (.rescue b :: k) (.run b) k
  | catchX {b k h} : h ≠ .err → Pure (.out h) (.rescue b :: k) (.out h) k

/-- `defer` runs on every exit; `errdefer` on failure and cancellation, unless a name it moves is gone. -/
def runs (err : Bool) (h : How) (xs : List Name) (here : Name → Bool) : Bool :=
  !err || ((h == .err || h == .canc) && xs.all here)

def St.put (σ : St) (t : Nat) (T : Task) : St := { σ with task := upd σ.task t (some T) }
def St.log (σ : St) (i : Nat) (e : Ev) : St := { σ with hp := upd σ.hp i (e :: σ.hp i) }
def St.new (σ : St) (l : List Ev) : St := { σ with hp := upd σ.hp σ.next l, next := σ.next + 1 }
def St.fails (σ : St) (n : Nat) : St := { σ with nur := upd σ.nur n { σ.nur n with failed := true } }
/-- No task of nursery `n` is left. -/
def St.over (σ : St) (n : Nat) : Prop := ∀ t < σ.next, ∀ T, σ.task t = some T → T.home ≠ n

/-- One step of any one task, or of a clock. -/
inductive Step (r : Rules) : St → St → Prop where
  | pure {σ t o e c k c' k'} : σ.task t = some ⟨o, e, c, k⟩ → Pure c k c' k' →
      Step r σ (σ.put t ⟨o, e, c', k'⟩)
  /- "Every `await` may end the task." -/
  | cancel {σ t o e k} : σ.task t = some ⟨o, e, .run .await, k⟩ → Sees r σ.nur o k →
      Step r σ (σ.put t ⟨o, e, .out .canc, k⟩)
  | acq {σ t o e x k} : σ.task t = some ⟨o, e, .run (.acq x), k⟩ →
      Step r σ ((σ.new [.acq]).put t ⟨o, upd e x (σ.next, true), .out .norm, k⟩)
  | use {σ t o e x k} : σ.task t = some ⟨o, e, .run (.use x), k⟩ →
      Step r σ ((σ.log (e x).1 .use).put t ⟨o, e, .out .norm, k⟩)
  | con {σ t o e x k} : σ.task t = some ⟨o, e, .run (.con x), k⟩ →
      Step r σ ((σ.log (e x).1 .con).put t ⟨o, upd e x ((e x).1, false), .out .norm, k⟩)
  | defer {σ t o e b xs c d k} : σ.task t = some ⟨o, e, .run (.defer b xs c d), k⟩ →
      Step r σ ((σ.new [.reg b]).put t ⟨o, e, .run d, .dfr σ.next b xs c :: k⟩)
  | shield {σ t o e c k} : σ.task t = some ⟨o, e, .run (.shield c), k⟩ →
      Step r σ ((σ.new [.beg, .reg false]).put t ⟨o, e, .run c, .cl σ.next false .norm :: k⟩)
  | beg {σ t o e h i b xs c k} : σ.task t = some ⟨o, e, .out h, .dfr i b xs c :: k⟩ →
      runs b h xs (fun x => (e x).2) = true →
      Step r σ ((σ.log i .beg).put t ⟨o, e, .run c, .cl i b h :: k⟩)
  | off {σ t o e h i b xs c k} : σ.task t = some ⟨o, e, .out h, .dfr i b xs c :: k⟩ →
      runs b h xs (fun x => (e x).2) = false →
      Step r σ ((σ.log i .off).put t ⟨o, e, .out h, k⟩)
  | fin {σ t o e h i b k} : σ.task t = some ⟨o, e, .out .norm, .cl i b h :: k⟩ →
      Step r σ ((σ.log i .fin).put t ⟨o, e, .out h, k⟩)
  | opens {σ t o e fl dl b k} : σ.task t = some ⟨o, e, .run (.nursery fl dl b), k⟩ →
      Step r σ (St.put { σ with nur := upd σ.nur σ.next ⟨false, fl, dl, upOf r o k⟩, next := σ.next + 1 }
        t ⟨o, e, .run b, .nurs σ.next fl :: k⟩)
  /- "Every spawned task starts": this needs no pause. -/
  | spawn {σ t o e j mv rf c k n} : σ.task t = some ⟨o, e, .run (.spawn j mv rf c), k⟩ →
      nth k j = some n →
      Step r σ (St.put (St.put { σ with next := σ.next + 1 }
        t ⟨o, fun x => ((e x).1, (e x).2 && !mv.contains x), .out .norm, k⟩)
        σ.next ⟨n, fun x => ((e x).1, mv.contains x || rf.contains x), .new c, []⟩)
  /- "The block counts as a task here." -/
  | mark {σ t o e n fl k} : σ.task t = some ⟨o, e, .out .err, .nurs n fl :: k⟩ →
      Step r σ (σ.fails n)
  /- "Leaving the block waits for the tasks, also by `return` or `break`." -/
  | leave {σ t o e h n fl k} : σ.task t = some ⟨o, e, .out h, .nurs n fl :: k⟩ →
      (r.waits = true → σ.over n) → h ≠ .err → (σ.nur n).failed = false →
      Step r σ (σ.put t ⟨o, e, .out h, k⟩)
  /- "A failure also wins over a `return` or `break`." -/
  | leaveE {σ t o e h n fl k} : σ.task t = some ⟨o, e, .out h, .nurs n fl :: k⟩ →
      (r.waits = true → σ.over n) → (σ.nur n).failed = true →
      Step r σ (σ.put t ⟨o, e, .out .err, k⟩)
  /- The wait is a pause too. -/
  | leaveC {σ t o e h n fl k} : σ.task t = some ⟨o, e, .out h, .nurs n fl :: k⟩ →
      (r.waits = true → σ.over n) → Sees r σ.nur o k →
      Step r σ (σ.put t ⟨o, e, .out .canc, k⟩)
  | done {σ t o e h} : σ.task t = some ⟨o, e, .out h, []⟩ → h ≠ .err →
      Step r σ { σ with task := upd σ.task t none }
  /- "When a task ends in a failure, its siblings are cancelled." -/
  | doneE {σ t o e} : σ.task t = some ⟨o, e, .out .err, []⟩ →
      Step r σ { σ.fails o with task := upd σ.task t none }
  /- "`within d` cancels the nursery." For nursery 0, the world outside, this is a cancel from there. -/
  | timer {σ n} : (σ.nur n).dl = true → Step r σ (σ.fails n)
  /- Not in the language: a task cancelled before its first step disappears. -/
  | dropped {σ t o e c k} : r.starts = false → σ.task t = some ⟨o, e, .new c, k⟩ → Seen σ.nur o →
      Step r σ { σ with task := upd σ.task t none }
  /- Not in the language: a cancelled cleanup ends where it is. -/
  | cut {σ t o e i b h k} : r.shields = false → σ.task t = some ⟨o, e, .out .canc, .cl i b h :: k⟩ →
      Step r σ (σ.put t ⟨o, e, .out .canc, k⟩)

inductive Steps (r : Rules) : St → St → Prop where
  | refl {σ} : Steps r σ σ
  | tail {σ τ υ} : Steps r σ τ → Step r τ υ → Steps r σ υ

/-- Task 0 runs the program in nursery 0, which the world outside may cancel at any time. -/
def init (c : Cmd) : St where
  task := upd (fun _ => none) 0 (some ⟨0, fun _ => (0, false), .run c, []⟩)
  nur  := upd (fun _ => {}) 0 { fl := true, dl := true }
  hp   := fun _ => []
  next := 1

/-! ## The rules: those of src/flow.rs -/

inductive V where
  | dead                                   -- moved, or without a value yet
  | own
  | bor                                    -- a task refers to it; somebody else owns it
deriving DecidableEq

/-- What is known at a point of the code: each name, and which nursery holds which names. -/
structure S where
  m : Name → V
  h : List (Nat × Name)

/-- Paths join when they agree on each name. What is held on one of them is held. -/
def S.le (a b : S) : Prop := a.m = b.m ∧ ∀ e ∈ a.h, e ∈ b.h
def S.set (a : S) (x : Name) (v : V) : S := ⟨upd a.m x v, a.h⟩
/-- Nursery number `l`, counted from outside, is over. -/
def S.rel (l : Nat) (a : S) : S := ⟨a.m, a.h.filter (fun e => e.1 != l)⟩
def S.none (a : S) : Prop := ∀ x, a.m x ≠ .own
def S.free (a : S) (x : Name) : Prop := a.m x = .own ∧ ∀ l, (l, x) ∉ a.h

/-- What stands around a point of the code. The states are those in which code goes on there. -/
inductive SF where
  | root (fl : Bool)                       -- the task; `fl`: it can fail
  | loop (s : S) | fn (s : S) | rescue (s : S)
  | dfr (err : Bool) (xs : List Name) (c : Cmd)
  | cl
  | nurs (fl : Bool) (s : S)

def lvl : List SF → Nat
  | [] => 0
  | .nurs _ _ :: f => lvl f + 1
  | _ :: f => lvl f
def nthS : List SF → Nat → Option (Bool × Nat)
  | .nurs fl _ :: f, 0 => some (fl, lvl f)
  | .nurs _ _ :: f, j + 1 => nthS f j
  | .cl :: _, _ => none
  | [], _ => none
  | _ :: f, j => nthS f j

def kid (mv rf : List Name) : S := ⟨fun x => if x ∈ mv then .own else if x ∈ rf then .bor else .dead, []⟩
def gave (a : S) (l : Nat) (mv rf : List Name) : S :=
  ⟨fun x => if x ∈ mv then .dead else a.m x, rf.map (fun x => (l, x)) ++ a.h⟩

mutual
/-- `Ok f s c s'`: inside `f` and with `s`, the code `c` is accepted and leaves `s'`. -/
inductive Ok : List SF → S → Cmd → S → Prop where
  | skip {f s} : Ok f s .skip s
  /- "Assigning over a linear value is an error." -/
  | acq {f s x} : s.m x = .dead → Ok f s (.acq x) (s.set x .own)
  | use {f s x} : s.m x ≠ .dead → Ok f s (.use x) s
  /- "The source is dead afterwards." "A captured variable stays held until the nursery ends." -/
  | con {f s x} : s.free x → Ok f s (.con x) (s.set x .dead)
  /- "Every `await` may end the task." -/
  | await {f s} : Out f .canc s → Ok f s .await s
  | fail {f s s'} : Out f .err s → Ok f s .fail s'
  | ret {f s s'} : Out f .ret s → Ok f s .ret s'
  | brk {f s s'} : Out f .brk s → Ok f s .brk s'
  | seq {f s a b s1 s2} : Ok f s a s1 → Ok f s1 b s2 → Ok f s (.seq a b) s2
  /- "A value's state must agree wherever paths join, and may not change across a loop iteration." -/
  | ite {f s a b s1 s2 s'} : Ok f s a s1 → Ok f s b s2 → s1.le s' → s2.le s' → Ok f s (.ite a b) s'
  | loop {f s b s1 s'} : s.le s' → Ok (.loop s' :: f) s' b s1 → s1.le s' → Ok f s (.loop b) s'
  | call {f s c s1 s'} : Ok (.fn s' :: f) s c s1 → s1.le s' → Ok f s (.call c) s'
  | rescue {f s a b t s1 s2 s'} : Ok (.rescue t :: f) s a s1 → Ok f t b s2 → s1.le s' → s2.le s' →
      Ok f s (.rescue a b) s'
  /- "Deferred statements may not fail." "`drain` is shielded from cancellation." -/
  | shield {f s c s'} : Ok (.cl :: f) s c s' → Ok f s (.shield c) s'
  | defer {f s xs c b s1 s'} : Ok (.dfr false xs c :: f) s b s1 → Ok (.cl :: f) s1 c s' →
      Ok f s (.defer false xs c b) s'
  | errdefer {f s xs c b s'} : Ok (.dfr true xs c :: f) s b s' → Ok f s (.defer true xs c b) s'
  /- `t` is how things stand when it has failed. The wait for its tasks is a pause. -/
  | nursery {f s fl dl b t s1 s'} : (dl = true → fl = true) → Ok (.nurs fl t :: f) s b s1 →
      (s1.rel (lvl f)).le s' → Out f .canc (s1.rel (lvl f)) →
      (fl = true → (s1.rel (lvl f)).le t) → (fl = true → Out f .canc t) → (fl = true → Out f .err t) →
      Ok f s (.nursery fl dl b) s'
  /- "Anything else is moved in." The body is checked as a task of its own. -/
  | spawn {f s j mv rf c fl l s1} : nthS f j = some (fl, l) →
      (∀ x ∈ mv, s.free x) → (∀ x ∈ rf, s.m x ≠ .dead ∧ x ∉ mv) →
      Ok [.root fl] (kid mv rf) c s1 → s1.none → Ok f s (.spawn j mv rf c) (gave s l mv rf)

/-- `Out f h s`: leaving by `h` from here loses nothing. Deferred statements are checked with what
    there is at each exit. This is `leave` and `unwind` of the checker. -/
inductive Out : List SF → How → S → Prop where
  /- "A linear value must be consumed on every path." -/
  | root {fl h s} : s.none → h ≠ .norm → h ≠ .brk → (h = .err → fl = true) → Out [.root fl] h s
  | run {f err xs c h s s'} : h ≠ .norm → (err = true → (h = .err ∨ h = .canc) ∧ ∀ x ∈ xs, s.m x ≠ .dead) →
      Ok (.cl :: f) s c s' → Out f h s' → Out (.dfr err xs c :: f) h s
  /- "One named in an `errdefer` may be moved, which disarms it." -/
  | off {f xs c h s} : h ≠ .norm → (h = .ret ∨ h = .brk ∨ ∃ x ∈ xs, s.m x = .dead) →
      Out f h s → Out (.dfr true xs c :: f) h s
  | brk {f s t} : s.le t → Out (.loop t :: f) .brk s
  | loop {f h s t} : h ≠ .brk → Out f h s → Out (.loop t :: f) h s
  | ret {f s t} : s.le t → Out (.fn t :: f) .ret s
  | fn {f h s t} : h ≠ .ret → Out f h s → Out (.fn t :: f) h s
  | err {f s t} : s.le t → Out (.rescue t :: f) .err s
  | rescue {f h s t} : h ≠ .err → Out f h s → Out (.rescue t :: f) h s
  | fails {f s t} : (s.rel (lvl f)).le t → Out (.nurs true t :: f) .err s
  | nurs {f h s fl t} : h ≠ .err → (fl = true → (s.rel (lvl f)).le t) → Out f .canc (s.rel (lvl f)) →
      Out f h (s.rel (lvl f)) → Out (.nurs fl t :: f) h s
  /- Cleanup is shielded, but only from outside. -/
  | cl {f s} : Out (.cl :: f) .canc s
end

def Accepted (c : Cmd) : Prop := ∃ s : S, Ok [.root true] (kid [] []) c s ∧ s.none

/-! ## Invariant -/

theorem S.le_refl (a : S) : a.le a := ⟨rfl, fun _ h => h⟩

/-- Going on normally from `s`, the frames `k` lose nothing. -/
inductive KTy : List Frame → List SF → S → Prop where
  | nil {fl s} : s.none → KTy [] [.root fl] s
  | seq {c k f s s1 s2} : Ok f s c s1 → s1.le s2 → KTy k f s2 → KTy (.seq c :: k) f s
  | loop {b k f s t s1 u} : s.le t → Ok (.loop t :: f) t b s1 → s1.le t → t.le u → KTy k f u →
      KTy (.loop b :: k) (.loop t :: f) s
  | fn {k f s t u} : s.le u → KTy k f u → KTy (.fn :: k) (.fn t :: f) s
  | rescue {b k f s t u} : s.le u → KTy k f u → KTy (.rescue b :: k) (.rescue t :: f) s
  | dfr {i xs c k f s s1 s2} : Ok (.cl :: f) s c s1 → s1.le s2 → KTy k f s2 →
      KTy (.dfr i false xs c :: k) (.dfr false xs c :: f) s
  | edf {i xs c k f s s1} : s.le s1 → KTy k f s1 → KTy (.dfr i true xs c :: k) (.dfr true xs c :: f) s
  | clN {i e k f s t} : s.le t → KTy k f t → KTy (.cl i e .norm :: k) (.cl :: f) s
  | clX {i e h k f s t} : h ≠ .norm → s.le t → Out f h t → KTy (.cl i e h :: k) (.cl :: f) s
  | nurs {n fl k f s t u} : (s.rel (lvl f)).le u → KTy k f u → Out f .canc (s.rel (lvl f)) →
      (fl = true → (s.rel (lvl f)).le t) → KTy (.nurs n fl :: k) (.nurs fl t :: f) s

/-- Wherever an exit can lead, code goes on from a state that is fine there. -/
inductive WK (fl0 : Bool) : List Frame → List SF → Prop where
  | nil : WK fl0 [] [.root fl0]
  | seq {c k f} : WK fl0 k f → WK fl0 (.seq c :: k) f
  | loop {b k f t s1 u} : Ok (.loop t :: f) t b s1 → s1.le t → t.le u → KTy k f u → WK fl0 k f →
      WK fl0 (.loop b :: k) (.loop t :: f)
  | fn {k f t u} : t.le u → KTy k f u → WK fl0 k f → WK fl0 (.fn :: k) (.fn t :: f)
  | rescue {b k f t s1 u} : Ok f t b s1 → s1.le u → KTy k f u → WK fl0 k f →
      WK fl0 (.rescue b :: k) (.rescue t :: f)
  | dfr {i e xs c k f} : WK fl0 k f → WK fl0 (.dfr i e xs c :: k) (.dfr e xs c :: f)
  | cl {i e h k f} : WK fl0 k f → WK fl0 (.cl i e h :: k) (.cl :: f)
  | nurs {n fl k f t} : (fl = true → Out f .canc t) → (fl = true → Out f .err t) → WK fl0 k f →
      WK fl0 (.nurs n fl :: k) (.nurs fl t :: f)

def COk (c : Ctl) (k : List Frame) (f : List SF) (s : S) : Prop :=
  match c with
  | .new c | .run c => ∃ s1 s2, Ok f s c s1 ∧ s1.le s2 ∧ KTy k f s2
  | .out h => (h = .norm → KTy k f s) ∧ (h ≠ .norm → Out f h s)

def nursOf : List Frame → List Nat
  | [] => []
  | .nurs n _ :: k => n :: nursOf k
  | _ :: k => nursOf k
/-- The deferred statements that wait or run, each with its history. -/
def toks : List Frame → List (Nat × List Ev)
  | [] => []
  | .dfr i e _ _ :: k => (i, [.reg e]) :: toks k
  | .cl i e _ :: k => (i, [.beg, .reg e]) :: toks k
  | _ :: k => toks k
def ids (k : List Frame) : List Nat := (toks k).map (·.1)

/-- The frames of a task agree with the nurseries they name. -/
def RK (σ : St) (home : Nat) : List Frame → Prop
  | [] => True
  | .nurs n fl :: k => n < σ.next ∧ (σ.nur n).fl = fl ∧ (σ.nur n).up = upOf real home k ∧ RK σ home k
  | .cl _ _ h :: k => (h = .canc → Sees real σ.nur home k) ∧ RK σ home k
  | _ :: k => RK σ home k

def Live (l : List Ev) : Prop := ∃ n, l = List.replicate n .use ++ [.acq]
/-- Acquired, used any number of times, consumed once, and nothing after that. -/
def Gone (l : List Ev) : Prop := ∃ n, l = .con :: (List.replicate n .use ++ [.acq])
/-- Registered, begun once and finished; or an `errdefer` that was not needed. -/
def Done (l : List Ev) : Prop := (∃ e, l = [.fin, .beg, .reg e]) ∨ l = [.off, .reg true]

structure TI (σ : St) (T : Task) (f : List SF) (s : S) : Prop where
  wk   : WK (σ.nur T.home).fl T.k f
  ty   : COk T.ctl T.k f s
  rk   : RK σ T.home T.k
  sees : T.ctl = .out .canc → Sees real σ.nur T.home T.k
  here : ∀ x, (T.env x).2 = true ↔ s.m x ≠ .dead
  live : ∀ x, s.m x ≠ .dead → Live (σ.hp (T.env x).1)
  home : T.home < σ.next
  tk   : ∀ e ∈ toks T.k, σ.hp e.1 = e.2
  nd   : (ids T.k).Nodup

structure G (σ : St) (F : Nat → List SF) (Z : Nat → S) : Prop where
  ti   : ∀ t T, σ.task t = some T → TI σ T (F t) (Z t)
  lt   : ∀ t T, σ.task t = some T → t < σ.next
  uniq : ∀ t T t' T' x x', σ.task t = some T → σ.task t' = some T' → (Z t).m x = .own →
         (Z t').m x' = .own → (T.env x).1 = (T'.env x').1 → t = t' ∧ x = x'
  /- What a task refers to is held by the one that opened its nursery. -/
  par  : ∀ t T, σ.task t = some T → t = 0 ∧ (∀ x, (Z t).m x ≠ .bor) ∨
         ∃ p P a b, p < t ∧ σ.task p = some P ∧ nursOf P.k = a ++ T.home :: b ∧
         ∀ x, (Z t).m x = .bor →
           ∃ y, (b.length, y) ∈ (Z p).h ∧ (Z p).m y ≠ .dead ∧ (P.env y).1 = (T.env x).1
  toku : ∀ t T t' T' i, σ.task t = some T → σ.task t' = some T' → i ∈ ids T.k → i ∈ ids T'.k → t = t'
  shape : ∀ i, σ.hp i = [] ∨ (Live (σ.hp i) ∧ ∃ t T x, σ.task t = some T ∧ (Z t).m x = .own ∧ (T.env x).1 = i)
         ∨ Gone (σ.hp i) ∨ (∃ t T, σ.task t = some T ∧ i ∈ ids T.k) ∨ Done (σ.hp i)
  fr   : ∀ i, σ.next ≤ i → σ.hp i = [] ∧ σ.nur i = {}
  fl   : ∀ n, (σ.nur n).failed = true → (σ.nur n).fl = true
  dl   : ∀ n, (σ.nur n).dl = true → (σ.nur n).fl = true

theorem upd_same {α} (f : Nat → α) (x v) : upd f x v x = v := by simp [upd]
theorem upd_ne {α} (f : Nat → α) {x y} (v) (h : y ≠ x) : upd f x v y = f y := by simp [upd, h]
theorem upd_cases {α} {f : Nat → Option α} {t u v w} (h : upd f t v u = some w) :
    u = t ∧ v = some w ∨ u ≠ t ∧ f u = some w := by
  by_cases e : u = t
  · subst e; rw [upd_same] at h; exact .inl ⟨rfl, h⟩
  · rw [upd_ne _ _ e] at h; exact .inr ⟨e, h⟩

theorem S.le.trans {a b c : S} (h : a.le b) (k : b.le c) : a.le c :=
  ⟨h.1.trans k.1, fun e he => k.2 e (h.2 e he)⟩

/-- What changes about nurseries: new ones appear, and old ones may be cancelled. -/
structure Ext (σ τ : St) : Prop where
  next : σ.next ≤ τ.next
  old  : ∀ n, n < σ.next → (τ.nur n).fl = (σ.nur n).fl ∧ (τ.nur n).up = (σ.nur n).up
  fail : ∀ n, (σ.nur n).failed = true → (τ.nur n).failed = true
  up   : ∀ n m, (σ.nur n).up = some m → (τ.nur n).up = some m

theorem Seen.ext {σ τ : St} (x : Ext σ τ) {n} : Seen σ.nur n → Seen τ.nur n := by
  rintro ⟨f, h⟩; refine ⟨f, ?_⟩
  induction f generalizing n with
  | zero => simp [seen] at h
  | succ f ih =>
    simp only [seen, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl (x.fail _ h)
    · right; split at h
      · rename_i m hm; rw [x.up _ _ hm]; exact ih h
      · cases h

theorem Sees.ext {σ τ : St} (x : Ext σ τ) {r o k} : Sees r σ.nur o k → Sees r τ.nur o k
  | ⟨u, a, b⟩ => ⟨u, a, b.ext x⟩

theorem RK.ext {σ τ : St} (x : Ext σ τ) {o k} : RK σ o k → RK τ o k := by
  induction k with
  | nil => exact id
  | cons a k ih =>
    cases a <;> simp only [RK] <;> try exact ih
    · rintro ⟨h, r⟩; exact ⟨fun e => (h e).ext x, ih r⟩
    · rintro ⟨h, a, b, r⟩
      exact ⟨Nat.lt_of_lt_of_le h x.next, (x.old _ h).1.trans a, (x.old _ h).2.trans b, ih r⟩

theorem Ext.same {σ τ : St} (h : τ.nur = σ.nur) (n : σ.next ≤ τ.next) : Ext σ τ :=
  ⟨n, fun _ _ => by simp [h], fun _ _ => by rwa [h], fun _ _ _ => by rwa [h]⟩

theorem RK.same {σ τ : St} {o k} (r : RK σ o k) (h : τ.nur = σ.nur) (n : σ.next ≤ τ.next) : RK τ o k :=
  r.ext (.same h n)

theorem lvl_eq {fl k f} (w : WK fl k f) : lvl f = (nursOf k).length := by
  induction w <;> simp_all [lvl, nursOf]

theorem nth_ok {fl0 k f} (w : WK fl0 k f) : ∀ {j fl l}, nthS f j = some (fl, l) →
    ∃ n a b, nth k j = some n ∧ nursOf k = a ++ n :: b ∧ b.length = l ∧
      ∀ σ o, RK σ o k → n < σ.next ∧ (σ.nur n).fl = fl := by
  induction w with
  | nil => intro j fl l h; simp [nthS] at h
  | cl => intro j fl l h; simp [nthS] at h
  | @nurs n fl1 k f t _ _ w ih =>
    intro j fl l h
    cases j with
    | zero =>
      simp only [nthS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨n, [], nursOf k, rfl, rfl, (lvl_eq w).symm, fun σ o r => ⟨r.1, r.2.1⟩⟩
    | succ j =>
      obtain ⟨m, a, b, h1, h2, h3, h4⟩ := ih (by simpa only [nthS] using h)
      exact ⟨m, n :: a, b, h1, by simp [nursOf, h2], h3, fun σ o r => h4 σ o r.2.2.2⟩
  | seq _ ih => intro j fl l h; exact ih (by simpa only [nthS] using h)
  | loop _ _ _ _ _ ih => intro j fl l h; exact ih (by simpa only [nthS] using h)
  | fn _ _ _ ih => intro j fl l h; exact ih (by simpa only [nthS] using h)
  | rescue _ _ _ _ ih => intro j fl l h; exact ih (by simpa only [nthS] using h)
  | dfr _ ih => intro j fl l h; exact ih (by simpa only [nthS] using h)

theorem Pure.same {c k c' k'} (p : Pure c k c' k') : toks k' = toks k ∧ nursOf k' = nursOf k ∧
    (∀ o, upOf real o k' = upOf real o k) ∧ (∀ σ o, RK σ o k → RK σ o k') ∧
    (c' = .out .canc → c = .out .canc) := by
  cases p <;> simp_all [toks, nursOf, upOf, RK]

theorem S.le.rel {a b : S} (h : a.le b) (l) : (a.rel l).le (b.rel l) :=
  ⟨h.1, fun e he => by simp only [S.rel, List.mem_filter] at he ⊢; exact ⟨h.2 e he.1, he.2⟩⟩

/-- Control moves on as the rules say. -/
theorem Pure.ty {c k c' k' fl f s} (p : Pure c k c' k') (w : WK fl k f) (o : COk c k f s) :
    ∃ f' s', s.le s' ∧ WK fl k' f' ∧ COk c' k' f' s' := by
  cases p with
  | start => exact ⟨f, s, s.le_refl, w, o⟩
  | skip =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a
    exact ⟨f, s2, b, w, fun _ => d, by simp⟩
  | await =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a
    exact ⟨f, s2, b, w, fun _ => d, by simp⟩
  | fail => obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | fail a => exact ⟨f, s, s.le_refl, w, by simp, fun _ => a⟩
  | ret => obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | ret a => exact ⟨f, s, s.le_refl, w, by simp, fun _ => a⟩
  | brk => obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | brk a => exact ⟨f, s, s.le_refl, w, by simp, fun _ => a⟩
  | seq =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | seq a1 a2 =>
    exact ⟨f, s, s.le_refl, .seq w, _, _, a1, S.le_refl _, .seq a2 b d⟩
  | iteL =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | ite a1 a2 l1 l2 =>
    exact ⟨f, s, s.le_refl, w, _, _, a1, l1.trans b, d⟩
  | iteR =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | ite a1 a2 l1 l2 =>
    exact ⟨f, s, s.le_refl, w, _, _, a2, l2.trans b, d⟩
  | loop0 =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | loop l1 a l2 =>
    exact ⟨f, s2, l1.trans b, w, fun _ => d, by simp⟩
  | loopS =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | loop l1 a l2 =>
    exact ⟨_, _, l1, .loop a l2 b d w, _, _, a, l2, .loop (S.le_refl _) a l2 b d⟩
  | call =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | call a l1 =>
    exact ⟨_, _, s.le_refl, .fn b d w, _, _, a, l1.trans b, .fn (S.le_refl _) d⟩
  | rescue =>
    obtain ⟨s1, s2, a, b, d⟩ := o; cases a with | rescue a1 a2 l1 l2 =>
    exact ⟨_, _, s.le_refl, .rescue a2 (l2.trans b) d w, _, _, a1, l1.trans b, .rescue (S.le_refl _) d⟩
  | seqN =>
    cases w with | seq w =>
    cases o.1 rfl with | seq a b d => exact ⟨f, s, s.le_refl, w, _, _, a, b, d⟩
  | seqX h =>
    cases w with | seq w => exact ⟨f, s, s.le_refl, w, by simp [h], fun _ => o.2 h⟩
  | loopN =>
    cases w with | loop _ _ _ _ w =>
    cases o.1 rfl with | loop l1 a l2 l3 d =>
    exact ⟨_, _, l1, w, _, _, .loop (S.le_refl _) a l2, l3, d⟩
  | loopB =>
    cases w with | loop _ _ l3 d w =>
    cases o.2 (by simp) with
    | brk l => exact ⟨_, _, l.trans l3, w, fun _ => d, by simp⟩
    | loop h => exact absurd rfl h
  | loopX h1 h2 =>
    cases w with | loop _ _ _ d w =>
    cases o.2 h1 with
    | brk l => exact absurd rfl h2
    | loop _ a => exact ⟨_, _, S.le_refl _, w, by simp [h1], fun _ => a⟩
  | fnR =>
    cases w with | fn l1 d w =>
    cases o.2 (by simp) with
    | ret l => exact ⟨_, _, l.trans l1, w, fun _ => d, by simp⟩
    | fn h => exact absurd rfl h
  | @fnX _ h h1 =>
    cases w with | fn _ d w =>
    by_cases e : h = .norm
    · subst e; cases o.1 rfl with | fn l d => exact ⟨_, _, l, w, fun _ => d, by simp⟩
    · cases o.2 e with
      | ret l => exact absurd rfl h1
      | fn _ a => exact ⟨_, _, S.le_refl _, w, by simp [e], fun _ => a⟩
  | catchE =>
    cases w with | rescue a l1 d w =>
    cases o.2 (by simp) with
    | err l => exact ⟨_, _, l, w, _, _, a, l1, d⟩
    | rescue h => exact absurd rfl h
  | @catchX _ _ h h1 =>
    cases w with | rescue _ _ d w =>
    by_cases e : h = .norm
    · subst e; cases o.1 rfl with | rescue l d => exact ⟨_, _, l, w, fun _ => d, by simp⟩
    · cases o.2 e with
      | err l => exact absurd rfl h1
      | rescue _ a => exact ⟨_, _, S.le_refl _, w, by simp [e], fun _ => a⟩

theorem live_no {l} (h : Live l) : l ≠ [] ∧ (∀ e, l ≠ [.reg e]) ∧ (∀ e, l ≠ [.beg, .reg e]) ∧ ¬ Done l := by
  obtain ⟨n, rfl⟩ := h
  unfold Done
  cases n with
  | zero => simp
  | succ n => cases n <;> simp [List.replicate_succ]

theorem toks_no {k : List Frame} {e} (h : e ∈ toks k) : ¬ Live e.2 := by
  intro l
  induction k with
  | nil => simp [toks] at h
  | cons a k ih =>
    cases a <;> simp only [toks, List.mem_cons] at h <;> try exact ih h
    · rcases h with rfl | h
      · exact (live_no l).2.1 _ rfl
      · exact ih h
    · rcases h with rfl | h
      · exact (live_no l).2.2.1 _ rfl
      · exact ih h

theorem toks_ne {k : List Frame} {e} (h : e ∈ toks k) : e.2 ≠ [] := by
  induction k with
  | nil => simp [toks] at h
  | cons a k ih =>
    cases a <;> simp only [toks, List.mem_cons] at h <;> try exact ih h
    all_goals rcases h with rfl | h
    all_goals first | exact ih h | simp

/-- What a task refers to is owned by a task further out, and held there. -/
theorem G.owner {σ F Z} (g : G σ F Z) : ∀ (t : Nat) T x, σ.task t = some T → (Z t).m x = .bor →
    ∃ q Q z l, σ.task q = some Q ∧ (Z q).m z = .own ∧ (l, z) ∈ (Z q).h ∧ (Q.env z).1 = (T.env x).1 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro T x ht hb
    rcases g.par t T ht with ⟨_, h⟩ | ⟨p, P, a, b, lt, hp, hn, h⟩
    · exact absurd hb (h x)
    · obtain ⟨y, h1, h2, h3⟩ := h x hb
      cases hy : (Z p).m y with
      | dead => exact absurd hy h2
      | own => exact ⟨p, P, y, _, hp, hy, h1, h3⟩
      | bor =>
        obtain ⟨q, Q, z, l, c1, c2, c3, c4⟩ := ih p lt P y hp hy
        exact ⟨q, Q, z, l, c1, c2, c3, c4.trans h3⟩

/-- One task moves on without touching a value; it may register, begin or finish a deferred statement. -/
theorem G.move {σ τ : St} {F Z t T T' f s} (g : G σ F Z) (ht : σ.task t = some T)
    (ht' : τ.task = upd σ.task t (some T')) (ho : T'.home = T.home) (he : T'.env = T.env)
    (hm : (Z t).m = s.m) (x : Ext σ τ)
    (wk : WK (τ.nur T.home).fl T'.k f) (ty : COk T'.ctl T'.k f s) (rk : RK τ T.home T'.k)
    (sees : T'.ctl = .out .canc → Sees real τ.nur T.home T'.k)
    (keep : ∀ u U a b, σ.task u = some U → nursOf T.k = a ++ U.home :: b →
      ∃ a', nursOf T'.k = a' ++ U.home :: b ∧ ∀ y, (b.length, y) ∈ (Z t).h → (b.length, y) ∈ s.h)
    (tk : ∀ e ∈ toks T'.k, τ.hp e.1 = e.2) (nd : (ids T'.k).Nodup)
    (sub : ∀ i ∈ ids T'.k, i ∈ ids T.k ∨ σ.next ≤ i)
    (chg : ∀ i, τ.hp i = σ.hp i ∧ (i ∈ ids T.k → i ∈ ids T'.k) ∨
      (i ∈ ids T.k ∨ σ.next ≤ i) ∧ (i ∈ ids T'.k ∨ Done (τ.hp i)))
    (fr : ∀ i, τ.next ≤ i → τ.hp i = [] ∧ τ.nur i = {})
    (fl : ∀ n, (τ.nur n).failed = true → (τ.nur n).fl = true)
    (dl : ∀ n, (τ.nur n).dl = true → (τ.nur n).fl = true) :
    G τ (upd F t f) (upd Z t s) := by
  have idlive : ∀ i ∈ ids T.k, ¬ Live (σ.hp i) := by
    intro i hi l
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hi
    rw [(g.ti t T ht).tk e h1] at l; exact toks_no h1 l
  have hlive : ∀ i, Live (σ.hp i) → τ.hp i = σ.hp i := by
    intro i hl
    rcases chg i with h | ⟨h | h, _⟩
    · exact h.1
    · exact absurd hl (idlive i h)
    · rw [(g.fr i h).1] at hl; exact absurd rfl (live_no hl).1
  have hZ : ∀ u, (upd Z t s u).m = (Z u).m := by
    intro u; by_cases e : u = t
    · subst e; rw [upd_same, hm]
    · rw [upd_ne _ _ e]
  have back : ∀ u U, τ.task u = some U → ∃ U0, σ.task u = some U0 ∧ U.env = U0.env ∧ U.home = U0.home := by
    intro u U hu; rw [ht'] at hu
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨_, h⟩
    · cases h; exact ⟨T, ht, he, ho⟩
    · exact ⟨U, h, rfl, rfl⟩
  have forth : ∀ u U, σ.task u = some U → ∃ U1, τ.task u = some U1 ∧ U1.env = U.env ∧
      (u ≠ t → U1 = U) ∧ (u = t → U1 = T') := by
    intro u U hu; rw [ht']
    by_cases e : u = t
    · subst e; rw [ht] at hu; cases hu; exact ⟨T', upd_same _ _ _, he, by simp, by simp⟩
    · exact ⟨U, by rw [upd_ne _ _ e]; exact hu, rfl, by simp, fun h => absurd h e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fr, fl, dl⟩
  · intro u U hu; rw [ht'] at hu
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
    · cases h
      have i := g.ti _ _ ht
      rw [upd_same, upd_same]
      refine ⟨by rw [ho]; exact wk, ty, by rw [ho]; exact rk, by rw [ho]; exact sees, ?_, ?_,
        by rw [ho]; exact Nat.lt_of_lt_of_le i.home x.next, tk, nd⟩
      · rw [he, ← hm]; exact i.here
      · rw [he, ← hm]; intro y hy; rw [hlive _ (i.live y hy)]; exact i.live y hy
    · have i := g.ti _ _ h
      rw [upd_ne _ _ ne, upd_ne _ _ ne]
      refine ⟨by rw [(x.old _ i.home).1]; exact i.wk, i.ty, i.rk.ext x, fun h => (i.sees h).ext x, i.here,
        ?_, Nat.lt_of_lt_of_le i.home x.next, ?_, i.nd⟩
      · intro y hy; rw [hlive _ (i.live y hy)]; exact i.live y hy
      · intro e h1
        have hi : e.1 ∈ ids U.k := List.mem_map.2 ⟨e, h1, rfl⟩
        rcases chg e.1 with c | ⟨c | c, _⟩
        · rw [c.1]; exact i.tk e h1
        · exact absurd (g.toku _ _ _ _ _ h ht hi c) ne
        · have := i.tk e h1; rw [(g.fr _ c).1] at this
          exact absurd rfl (this ▸ toks_ne h1)
  · intro u U hu
    obtain ⟨U0, h, _⟩ := back u U hu
    exact Nat.lt_of_lt_of_le (g.lt _ _ h) x.next
  · intro u U u' U' y y' hu hu' h1 h2 h3
    obtain ⟨V, a1, a2, _⟩ := back u U hu
    obtain ⟨V', b1, b2, _⟩ := back u' U' hu'
    rw [hZ] at h1 h2; rw [a2, b2] at h3
    exact g.uniq _ _ _ _ _ _ a1 b1 h1 h2 h3
  · intro u U hu
    obtain ⟨V, a1, a2, a3⟩ := back u U hu
    simp only [hZ, a2, a3]
    rcases g.par u V a1 with h | ⟨p, P, a, b, lt, hp, hn, h⟩
    · exact .inl h
    · right
      obtain ⟨P1, p1, p2, p3, p4⟩ := forth p P hp
      by_cases e : p = t
      · subst e
        rw [ht] at hp; cases hp
        obtain ⟨a', k1, k2⟩ := keep u V a b a1 hn
        refine ⟨p, P1, a', b, lt, p1, by rw [p4 rfl]; exact k1, fun y hy => ?_⟩
        obtain ⟨z, z1, z2, z3⟩ := h y hy
        exact ⟨z, by rw [upd_same]; exact k2 z z1, z2, by rw [p2]; exact z3⟩
      · refine ⟨p, P1, a, b, lt, p1, by rw [p3 e]; exact hn, fun y hy => ?_⟩
        obtain ⟨z, z1, z2, z3⟩ := h y hy
        exact ⟨z, by rw [upd_ne _ _ e]; exact z1, z2, by rw [p2]; exact z3⟩
  · have key : ∀ u U i, σ.task u = some U → i ∈ ids U.k → i ∈ ids T'.k → u = t := by
      intro u U i h1 h2 h3
      rcases sub i h3 with h | h
      · exact g.toku _ _ _ _ _ h1 ht h2 h
      · exfalso
        obtain ⟨e, h4, rfl⟩ := List.mem_map.1 h2
        have h5 := (g.ti _ _ h1).tk e h4
        rw [(g.fr _ h).1] at h5
        exact absurd rfl (h5 ▸ toks_ne h4)
    intro u U u' U' i hu hu' h1 h2
    rw [ht'] at hu hu'
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩ <;> rcases upd_cases hu' with ⟨rfl, h'⟩ | ⟨ne', h'⟩
    · rfl
    · cases h; exact (key _ _ _ h' h2 h1).symm
    · cases h'; exact key _ _ _ h h1 h2
    · exact g.toku _ _ _ _ _ h h' h1 h2
  · intro i
    rcases chg i with ⟨c, d⟩ | ⟨_, c | c⟩
    · rw [c]
      rcases g.shape i with h | ⟨h, u, U, y, h1, h2, h3⟩ | h | ⟨u, U, h1, h2⟩ | h
      · exact .inl h
      · right; left
        obtain ⟨U1, u1, u2, _⟩ := forth u U h1
        exact ⟨h, u, U1, y, u1, by rw [hZ]; exact h2, by rw [u2]; exact h3⟩
      · exact .inr (.inr (.inl h))
      · right; right; right; left
        obtain ⟨U1, u1, _, u3, u4⟩ := forth u U h1
        refine ⟨u, U1, u1, ?_⟩
        by_cases e : u = t
        · subst e; rw [ht] at h1; cases h1; rw [u4 rfl]; exact d h2
        · rw [u3 e]; exact h2
      · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl ⟨t, T', by rw [ht', upd_same], c⟩)))
    · exact .inr (.inr (.inr (.inr c)))

/-- The same when the deferred statements stay as they are. -/
theorem G.quiet {σ τ : St} {F Z t T T' f s} (g : G σ F Z) (ht : σ.task t = some T)
    (ht' : τ.task = upd σ.task t (some T')) (ho : T'.home = T.home) (he : T'.env = T.env)
    (hp : τ.hp = σ.hp) (hk : toks T'.k = toks T.k)
    (hm : (Z t).m = s.m) (x : Ext σ τ)
    (wk : WK (τ.nur T.home).fl T'.k f) (ty : COk T'.ctl T'.k f s) (rk : RK τ T.home T'.k)
    (sees : T'.ctl = .out .canc → Sees real τ.nur T.home T'.k)
    (keep : ∀ u U a b, σ.task u = some U → nursOf T.k = a ++ U.home :: b →
      ∃ a', nursOf T'.k = a' ++ U.home :: b ∧ ∀ y, (b.length, y) ∈ (Z t).h → (b.length, y) ∈ s.h)
    (fr : ∀ i, τ.next ≤ i → τ.nur i = {})
    (fl : ∀ n, (τ.nur n).failed = true → (τ.nur n).fl = true)
    (dl : ∀ n, (τ.nur n).dl = true → (τ.nur n).fl = true) :
    G τ (upd F t f) (upd Z t s) := by
  have hi : ids T'.k = ids T.k := by simp only [ids, hk]
  have i := g.ti _ _ ht
  refine g.move ht ht' ho he hm x wk ty rk sees keep ?_ (hi ▸ i.nd) ?_ ?_ ?_ fl dl
  · rw [hk, hp]; exact i.tk
  · rw [hi]; exact fun _ h => .inl h
  · rw [hi, hp]; exact fun _ => .inl ⟨rfl, id⟩
  · intro j hj; exact ⟨by rw [hp]; exact (g.fr j (Nat.le_trans x.next hj)).1, fr j hj⟩

/-- The same when one deferred statement gets a new entry: it is new, it begins, or it is over. -/
theorem G.token {σ : St} {F Z t T T' f s i l n} (g : G σ F Z) (ht : σ.task t = some T)
    (ho : T'.home = T.home) (he : T'.env = T.env) (hm : (Z t).m = s.m)
    (hn : σ.next ≤ n) (hi : i ∈ ids T.k ∨ σ.next ≤ i ∧ i < n)
    (wk : WK (σ.nur T.home).fl T'.k f) (ty : COk T'.ctl T'.k f s) (rk : RK σ T.home T'.k)
    (sees : T'.ctl = .out .canc → Sees real σ.nur T.home T'.k)
    (hns : nursOf T'.k = nursOf T.k) (hh : ∀ e ∈ (Z t).h, e ∈ s.h)
    (tk : ∀ e ∈ toks T'.k, e = (i, l) ∨ e.1 ≠ i ∧ e ∈ toks T.k) (nd : (ids T'.k).Nodup)
    (rest : ∀ j ∈ ids T.k, j ≠ i → j ∈ ids T'.k) (fin : i ∈ ids T'.k ∨ Done l) :
    G { σ with task := upd σ.task t (some T'), hp := upd σ.hp i l, next := n } (upd F t f) (upd Z t s) := by
  have ti := g.ti _ _ ht
  have x : Ext σ { σ with task := upd σ.task t (some T'), hp := upd σ.hp i l, next := n } :=
    ⟨hn, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h, fun _ _ h => h⟩
  refine g.move ht rfl ho he hm x wk ty (rk.ext x) sees ?_ ?_ nd ?_ ?_ ?_ g.fl g.dl
  · intro u U a b _ h; exact ⟨a, by rw [hns]; exact h, fun y hy => hh _ hy⟩
  · intro e h
    rcases tk e h with rfl | ⟨h1, h2⟩
    · exact upd_same _ _ _
    · exact (upd_ne _ _ h1).trans (ti.tk e h2)
  · intro j hj
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hj
    rcases tk e h1 with rfl | ⟨_, h2⟩
    · exact hi.imp id (·.1)
    · exact .inl (List.mem_map.2 ⟨e, h2, rfl⟩)
  · intro j
    by_cases e : j = i
    · subst e; exact .inr ⟨hi.imp id (·.1), fin.imp id (fun h => by simpa only [upd_same] using h)⟩
    · exact .inl ⟨upd_ne _ _ e, fun h => rest j h e⟩
  · intro j hj
    have hj : n ≤ j := hj
    have h := g.fr j (Nat.le_trans hn hj)
    refine ⟨?_, h.2⟩
    show upd σ.hp i l j = []
    rw [upd_ne]; exact h.1
    rintro rfl
    rcases hi with h1 | h1
    · obtain ⟨e, h2, rfl⟩ := List.mem_map.1 h1
      exact absurd ((ti.tk e h2).symm.trans h.1) (toks_ne h2)
    · omega

theorem ids_no {σ F Z} (g : G σ F Z) {i} (h : Live (σ.hp i) ∨ σ.next ≤ i) {u U} (hu : σ.task u = some U) :
    i ∉ ids U.k := by
  intro hi
  obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hi
  have h2 := (g.ti _ _ hu).tk e h1
  rcases h with h | h
  · rw [h2] at h; exact toks_no h1 h
  · rw [(g.fr _ h).1] at h2; exact toks_ne h1 h2.symm

/-- One task touches the value `i` through its name `x`. -/
theorem G.value {σ : St} {F Z t T T' s i l n x} (g : G σ F Z) (ht : σ.task t = some T)
    (ho : T'.home = T.home) (hk : T'.k = T.k) (hn : σ.next ≤ n) (hx : (T'.env x).1 = i)
    (hin : i < n) (hlv : Live (σ.hp i) ∨ σ.next ≤ i)
    (hm : ∀ y, y ≠ x → s.m y = (Z t).m y) (he : ∀ y, y ≠ x → T'.env y = T.env y) (hh : ∀ e ∈ (Z t).h, e ∈ s.h)
    (own : (Z t).m x = .own → (T.env x).1 = i)
    (ty : COk T'.ctl T'.k (F t) s) (sees : T'.ctl ≠ .out .canc)
    (here : (T'.env x).2 = true ↔ s.m x ≠ .dead)
    (others : Live l ∨ s.m x = .dead ∧ ∀ u U y, σ.task u = some U → (Z u).m y ≠ .dead → (U.env y).1 = i → u = t ∧ y = x)
    (uniq : s.m x = .own → ∀ u U y, σ.task u = some U → (Z u).m y = .own → (U.env y).1 = i → u = t ∧ y = x)
    (held : (∃ l, (l, x) ∈ (Z t).h) → (Z t).m x ≠ .dead → s.m x ≠ .dead ∧ (T'.env x).1 = (T.env x).1)
    (bor : s.m x = .bor → (Z t).m x = .bor ∧ (T'.env x).1 = (T.env x).1)
    (sh : Live l ∧ (s.m x = .own ∨ ∃ u U y, σ.task u = some U ∧ (Z u).m y = .own ∧ (U.env y).1 = i ∧ (u = t → y ≠ x)) ∨ Gone l) :
    G { σ with task := upd σ.task t (some T'), hp := upd σ.hp i l, next := n } F (upd Z t s) := by
  have ti := g.ti _ _ ht
  have xt : Ext σ { σ with task := upd σ.task t (some T'), hp := upd σ.hp i l, next := n } :=
    ⟨hn, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h, fun _ _ h => h⟩
  have lv : ∀ u U y, σ.task u = some U → (Z u).m y ≠ .dead → (u = t → y ≠ x) → Live (upd σ.hp i l (U.env y).1) := by
    intro u U y hu h1 h2
    by_cases e : (U.env y).1 = i
    · rw [e, upd_same]
      rcases others with h | ⟨_, h⟩
      · exact h
      · obtain ⟨a, b⟩ := h u U y hu h1 e; exact absurd b (h2 a)
    · rw [upd_ne _ _ e]; exact (g.ti _ _ hu).live y h1
  have tks : ∀ u U, σ.task u = some U → ∀ e ∈ toks U.k, upd σ.hp i l e.1 = e.2 := by
    intro u U hu e h1
    rw [upd_ne]; exact (g.ti _ _ hu).tk e h1
    intro h; exact ids_no g hlv hu (h ▸ List.mem_map.2 ⟨e, h1, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, g.fl, g.dl⟩
  · intro u U hu
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
    · cases h; rw [upd_same]
      refine ⟨by rw [ho, hk]; exact ti.wk, ty, by rw [ho, hk]; exact ti.rk.ext xt, fun h => absurd h sees, ?_, ?_,
        by rw [ho]; exact Nat.lt_of_lt_of_le ti.home hn, by rw [hk]; exact tks _ _ ht, by rw [hk]; exact ti.nd⟩
      · intro y; by_cases e : y = x
        · subst e; exact here
        · rw [hm y e, he y e]; exact ti.here y
      · intro y hy; by_cases e : y = x
        · subst e; show Live (upd σ.hp i l (T'.env y).1); rw [hx, upd_same]
          rcases others with h | ⟨h, _⟩
          · exact h
          · exact absurd h hy
        · rw [hm y e] at hy; rw [he y e]; exact lv _ _ _ ht hy (fun _ => e)
    · rw [upd_ne _ _ ne]
      have i := g.ti _ _ h
      exact ⟨i.wk, i.ty, i.rk.ext xt, i.sees, i.here, fun y hy => lv _ _ _ h hy (fun e => absurd e ne),
        Nat.lt_of_lt_of_le i.home hn, tks _ _ h, i.nd⟩
  · intro u U hu
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
    · exact Nat.lt_of_lt_of_le (g.lt _ _ ht) hn
    · exact Nat.lt_of_lt_of_le (g.lt _ _ h) hn
  · have mine : ∀ u U y, upd σ.task t (some T') u = some U → (upd Z t s u).m y = .own →
        (u = t ∧ y = x ∧ U = T') ∨ ∃ U0, σ.task u = some U0 ∧ (Z u).m y = .own ∧ (U.env y) = (U0.env y) := by
      intro u U y hu h1
      rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
      · cases h; rw [upd_same] at h1
        by_cases e : y = x
        · exact .inl ⟨rfl, e, rfl⟩
        · rw [hm y e] at h1; exact .inr ⟨T, ht, h1, he y e⟩
      · rw [upd_ne _ _ ne] at h1; exact .inr ⟨U, h, h1, rfl⟩
    intro u U u' U' y y' hu hu' h1 h2 h3
    rcases mine u U y hu h1 with ⟨rfl, rfl, rfl⟩ | ⟨V, a1, a2, a3⟩ <;>
      rcases mine u' U' y' hu' h2 with ⟨rfl, rfl, rfl⟩ | ⟨V', b1, b2, b3⟩
    · exact ⟨rfl, rfl⟩
    · rw [upd_same] at h1
      obtain ⟨c, d⟩ := uniq h1 u' V' y' b1 b2 (by rw [← b3, ← h3, hx]); exact ⟨c.symm, d.symm⟩
    · rw [upd_same] at h2
      exact uniq h2 u V y a1 a2 (by rw [← a3, h3, hx])
    · exact g.uniq _ _ _ _ _ _ a1 b1 a2 b2 (by rw [← a3, ← b3]; exact h3)
  · intro u U hu
    have look : ∃ U0, σ.task u = some U0 ∧ U.home = U0.home ∧
        ∀ y, (upd Z t s u).m y = .bor → (Z u).m y = .bor ∧ (U.env y).1 = (U0.env y).1 := by
      rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
      · cases h; refine ⟨T, ht, ho, fun y hy => ?_⟩
        rw [upd_same] at hy
        by_cases e : y = x
        · subst e; exact bor hy
        · rw [hm y e] at hy; exact ⟨hy, by rw [he y e]⟩
      · refine ⟨U, h, rfl, fun y hy => ?_⟩
        rw [upd_ne _ _ ne] at hy; exact ⟨hy, rfl⟩
    obtain ⟨U0, h0, h1, h2⟩ := look
    rcases g.par u U0 h0 with ⟨a, b⟩ | ⟨p, P, a, b, lt, hp, hn, h⟩
    · exact .inl ⟨a, fun y hy => b y (h2 y hy).1⟩
    · right
      by_cases e : p = t
      · subst e; rw [ht] at hp; cases hp
        refine ⟨p, T', a, b, lt, upd_same _ _ _, by rw [hk, h1]; exact hn, fun y hy => ?_⟩
        obtain ⟨z, z1, z2, z3⟩ := h y (h2 y hy).1
        rw [upd_same, (h2 y hy).2, ← z3]
        by_cases ex : z = x
        · subst ex
          obtain ⟨c, d⟩ := held ⟨_, z1⟩ z2
          exact ⟨z, hh _ z1, c, d⟩
        · exact ⟨z, hh _ z1, by rw [hm z ex]; exact z2, by rw [he z ex]⟩
      · refine ⟨p, P, a, b, lt, (upd_ne _ _ e).trans hp, by rw [h1]; exact hn, fun y hy => ?_⟩
        obtain ⟨z, z1, z2, z3⟩ := h y (h2 y hy).1
        rw [upd_ne _ _ e, (h2 y hy).2]; exact ⟨z, z1, z2, z3⟩
  · intro u U u' U' j hu hu' h1 h2
    have look : ∀ u U, upd σ.task t (some T') u = some U → ∃ U0, σ.task u = some U0 ∧ U.k = U0.k := by
      intro u U hu
      rcases upd_cases hu with ⟨rfl, h⟩ | ⟨ne, h⟩
      · cases h; exact ⟨T, ht, hk⟩
      · exact ⟨U, h, rfl⟩
    obtain ⟨V, a1, a2⟩ := look _ _ hu
    obtain ⟨V', b1, b2⟩ := look _ _ hu'
    exact g.toku _ _ _ _ _ a1 b1 (a2 ▸ h1) (b2 ▸ h2)
  · have fwd : ∀ u U y, σ.task u = some U → (Z u).m y = .own → (u = t → y ≠ x) →
        ∃ t' T1 x', upd σ.task t (some T') t' = some T1 ∧ (upd Z t s t').m x' = .own ∧ (T1.env x').1 = (U.env y).1 := by
      intro u U y hu h1 h2
      by_cases e : u = t
      · subst e; rw [ht] at hu; cases hu
        exact ⟨u, T', y, upd_same _ _ _, by rw [upd_same, hm y (h2 rfl)]; exact h1, by rw [he y (h2 rfl)]⟩
      · exact ⟨u, U, y, (upd_ne _ _ e).trans hu, by rw [upd_ne _ _ e]; exact h1, rfl⟩
    intro j
    by_cases e : j = i
    · subst e; show upd σ.hp j l j = [] ∨ _; simp only [upd_same]
      rcases sh with ⟨h, h1 | ⟨u, U, y, h1, h2, h3, h4⟩⟩ | h
      · exact .inr (.inl ⟨h, t, T', x, upd_same _ _ _, by rw [upd_same]; exact h1, hx⟩)
      · right; left; refine ⟨h, ?_⟩; rw [← h3]; exact fwd u U y h1 h2 h4
      · exact .inr (.inr (.inl h))
    · show upd σ.hp i l j = [] ∨ _; simp only [upd_ne _ _ e]
      rcases g.shape j with h | ⟨h, u, U, y, h1, h2, h3⟩ | h | ⟨u, U, h1, h2⟩ | h
      · exact .inl h
      · right; left; refine ⟨h, ?_⟩; rw [← h3]
        refine fwd u U y h1 h2 ?_
        rintro rfl rfl; rw [ht] at h1; cases h1; exact e (h3 ▸ own h2)
      · exact .inr (.inr (.inl h))
      · right; right; right; left
        by_cases c : u = t
        · subst c; rw [ht] at h1; cases h1; exact ⟨u, T', upd_same _ _ _, by rw [hk]; exact h2⟩
        · exact ⟨u, U, (upd_ne _ _ c).trans h1, h2⟩
      · exact .inr (.inr (.inr (.inr h)))
  · intro j hj
    have hj : n ≤ j := hj
    have h := g.fr j (Nat.le_trans hn hj)
    exact ⟨(upd_ne _ _ (by omega)).trans h.1, h.2⟩

/-- Something out of reach of the tasks' own steps is marked as failed. -/
theorem G.fails {σ : St} {F Z} (g : G σ F Z) {n} (hf : (σ.nur n).fl = true) :
    Ext σ (σ.fails n) ∧ G (σ.fails n) F Z := by
  have e : ∀ m, ((σ.fails n).nur m).fl = (σ.nur m).fl ∧ ((σ.fails n).nur m).up = (σ.nur m).up ∧
      ((σ.fails n).nur m).dl = (σ.nur m).dl := by
    intro m; simp only [St.fails]; by_cases h : m = n
    · subst h; simp [upd_same]
    · simp [upd_ne _ _ h]
  have x : Ext σ (σ.fails n) := by
    refine ⟨Nat.le_refl _, fun m _ => ⟨(e m).1, (e m).2.1⟩, fun m h => ?_, fun m u h => by rw [(e m).2.1]; exact h⟩
    simp only [St.fails]; by_cases c : m = n
    · subst c; simp [upd_same]
    · rw [upd_ne _ _ c]; exact h
  refine ⟨x, fun t T ht => ?_, g.lt, g.uniq, g.par, g.toku, g.shape, fun i hi => ⟨(g.fr i hi).1, ?_⟩, ?_, ?_⟩
  · have i := g.ti t T ht
    exact ⟨by rw [(e _).1]; exact i.wk, i.ty, i.rk.ext x, fun h => (i.sees h).ext x, i.here, i.live, i.home, i.tk, i.nd⟩
  · simp only [St.fails]; rw [upd_ne]
    · exact (g.fr i hi).2
    · rintro rfl; rw [(g.fr _ hi).2] at hf; simp at hf
  · intro m h; rw [(e m).1]
    simp only [St.fails] at h; by_cases c : m = n
    · subst c; exact hf
    · rw [upd_ne _ _ c] at h; exact g.fl m h
  · intro m h; rw [(e m).1]; rw [(e m).2.2] at h; exact g.dl m h

theorem Seen.up {nur n} (h : Seen nur n) (nf : (nur n).failed = false) : ∃ m, (nur n).up = some m ∧ Seen nur m := by
  obtain ⟨f, h⟩ := h
  cases f with
  | zero => simp [seen] at h
  | succ f =>
    simp only [seen, nf, Bool.false_or] at h
    split at h
    · rename_i m hm; exact ⟨m, hm, f, h⟩
    · cases h

/-- Leaving a nursery: its tasks are over, and its names are free again. -/
theorem G.leaves {σ : St} {F Z t o e h h' n fl k} (g : G σ F Z)
    (ht : σ.task t = some ⟨o, e, .out h, .nurs n fl :: k⟩) (hv : σ.over n)
    (ty : ∀ f' tt s, (h = .norm → KTy (.nurs n fl :: k) (.nurs fl tt :: f') s) → (h ≠ .norm → Out (.nurs fl tt :: f') h s) →
      (fl = true → Out f' .canc tt) → (fl = true → Out f' .err tt) →
      ∃ s', (s.rel (lvl f')).le s' ∧ COk (.out h') k f' s')
    (sees : h' = .canc → Sees real σ.nur o k) :
    ∃ F' Z', G (σ.put t ⟨o, e, .out h', k⟩) F' Z' := by
  have i := g.ti _ _ ht
  have w := i.wk
  have ty0 := i.ty
  generalize F t = f at w ty0
  cases w with
  | @nurs _ _ _ f' tt w1 w2 w =>
  obtain ⟨s', l, c⟩ := ty f' tt (Z t) ty0.1 ty0.2 w1 w2
  refine ⟨_, _, g.quiet (T' := ⟨o, e, .out h', k⟩) ht rfl rfl rfl rfl rfl l.1 (Ext.same rfl (Nat.le_refl _)) w c (i.rk.2.2.2.same rfl (Nat.le_refl _))
    (fun x => sees (by cases x; rfl)) ?_ (fun j hj => (g.fr j hj).2) g.fl g.dl⟩
  intro u U a b hu hn
  cases a with
  | nil =>
    simp only [nursOf, List.nil_append, List.cons.injEq] at hn
    exact absurd hn.1.symm (hv u (g.lt _ _ hu) U hu)
  | cons a0 a =>
    simp only [nursOf, List.cons_append, List.cons.injEq] at hn
    refine ⟨a, hn.2, fun y hy => l.2 _ ?_⟩
    simp only [S.rel, List.mem_filter]; refine ⟨hy, ?_⟩
    rw [lvl_eq w, hn.2]; simp; omega

/-- A task that ends owns nothing and has nothing open. -/
theorem G.ends {σ : St} {F Z t o e h} (g : G σ F Z) (ht : σ.task t = some ⟨o, e, .out h, []⟩) :
    G { σ with task := upd σ.task t none } F Z := by
  have i := g.ti _ _ ht
  have no : (Z t).none := by
    have w := i.wk; have ty := i.ty
    generalize F t = f at w ty
    cases w
    by_cases c : h = .norm
    · cases ty.1 c with | nil h => exact h
    · cases ty.2 c with | root h => exact h
  have back : ∀ u U, upd σ.task t none u = some U → u ≠ t ∧ σ.task u = some U := by
    intro u U hu; rcases upd_cases hu with ⟨_, h⟩ | h
    · cases h
    · exact h
  refine ⟨fun u U hu => ?_, fun u U hu => g.lt _ _ (back _ _ hu).2, ?_, ?_, ?_, ?_, g.fr, g.fl, g.dl⟩
  · have j := g.ti _ _ (back _ _ hu).2
    exact ⟨j.wk, j.ty, j.rk.same rfl (Nat.le_refl _), j.sees, j.here, j.live, j.home, j.tk, j.nd⟩
  · intro u U u' U' y y' hu hu'; exact g.uniq _ _ _ _ _ _ (back _ _ hu).2 (back _ _ hu').2
  · intro u U hu
    rcases g.par u U (back _ _ hu).2 with h | ⟨p, P, a, b, lt, hp, hn, h⟩
    · exact .inl h
    · right; refine ⟨p, P, a, b, lt, ?_, hn, h⟩
      refine (upd_ne _ _ ?_).trans hp
      rintro rfl; rw [ht] at hp; cases hp; simp [nursOf] at hn
  · intro u U u' U' j hu hu'; exact g.toku _ _ _ _ _ (back _ _ hu).2 (back _ _ hu').2
  · intro j
    rcases g.shape j with h | ⟨h, u, U, y, h1, h2, h3⟩ | h | ⟨u, U, h1, h2⟩ | h
    · exact .inl h
    · right; left; refine ⟨h, u, U, y, (upd_ne _ _ ?_).trans h1, h2, h3⟩
      rintro rfl; exact no y h2
    · exact .inr (.inr (.inl h))
    · right; right; right; left; refine ⟨u, U, (upd_ne _ _ ?_).trans h1, h2⟩
      rintro rfl; rw [ht] at h1; cases h1; simp [ids, toks] at h2
    · exact .inr (.inr (.inr (.inr h)))

theorem runs_ty {err h xs c f s} {here : Name → Bool} (hh : ∀ x, here x = true ↔ s.m x ≠ .dead) (hn : h ≠ .norm)
    (o : Out (.dfr err xs c :: f) h s) :
    (runs err h xs here = true → ∃ s', Ok (.cl :: f) s c s' ∧ Out f h s') ∧
    (runs err h xs here = false → Out f h s) := by
  cases o with
  | run _ h1 a b =>
    refine ⟨fun _ => ⟨_, a, b⟩, fun r => ?_⟩
    exfalso
    cases err with
    | false => simp [runs] at r
    | true =>
      obtain ⟨c1, c2⟩ := h1 rfl
      have : xs.all here = true := List.all_eq_true.2 fun x hx => (hh x).2 (c2 x hx)
      rcases c1 with rfl | rfl <;> simp [runs, this] at r
  | off _ h1 a =>
    refine ⟨fun r => ?_, fun _ => a⟩
    exfalso
    simp only [runs, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at r
    rcases h1 with rfl | rfl | ⟨x, hx, hd⟩
    · simp at r
    · simp at r
    · exact (hh x).1 (List.all_eq_true.1 r.2 x hx) hd

theorem G.spawns {σ : St} {F Z t o e j mv rf c k n} (g : G σ F Z)
    (ht : σ.task t = some ⟨o, e, .run (.spawn j mv rf c), k⟩) (hj : nth k j = some n) :
    ∃ F' Z', G (St.put (St.put { σ with next := σ.next + 1 }
        t ⟨o, fun x => ((e x).1, (e x).2 && !mv.contains x), .out .norm, k⟩)
        σ.next ⟨n, fun x => ((e x).1, mv.contains x || rf.contains x), .new c, []⟩) F' Z' := by
  have i := g.ti _ _ ht
  obtain ⟨s1, s2, a, l12, kt⟩ := i.ty
  cases a with
  | @spawn _ _ _ _ _ _ fl l s3 a1 a2 a3 a4 a5 =>
  obtain ⟨n', a, b, b1, b2, b3, b4⟩ := nth_ok i.wk a1
  have b1 := b1.symm.trans hj
  cases b1
  obtain ⟨n1, n2⟩ := b4 _ _ i.rk
  have ne : t ≠ σ.next := Nat.ne_of_lt (g.lt _ _ ht)
  have hm : ∀ x, s2.m x = if x ∈ mv then .dead else (Z t).m x := fun x => (congrFun l12.1 x).symm
  have hh : ∀ e ∈ (Z t).h, e ∈ s2.h := fun e he => l12.2 _ (List.mem_append_right _ he)
  have hr : ∀ x ∈ rf, (l, x) ∈ s2.h := fun x hx => l12.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  have xt : ∀ u v, Ext σ (St.put (St.put { σ with next := σ.next + 1 } t u) σ.next v) :=
    fun u v => .same rfl (Nat.le_succ _)
  let T1 : Task := ⟨o, fun x => ((e x).1, (e x).2 && !mv.contains x), .out .norm, k⟩
  let T2 : Task := ⟨n, fun x => ((e x).1, mv.contains x || rf.contains x), .new c, []⟩
  let Z' := upd (upd Z t s2) σ.next (kid mv rf)
  have look : ∀ u U, upd (upd σ.task t (some T1)) σ.next (some T2) u = some U →
      (u = σ.next ∧ U = T2 ∧ Z' u = kid mv rf) ∨ (u = t ∧ U = T1 ∧ Z' u = s2) ∨
      (u ≠ t ∧ σ.task u = some U ∧ Z' u = Z u) := by
    intro u U hu
    rcases upd_cases hu with ⟨rfl, h⟩ | ⟨h1, h⟩
    · cases h; exact .inl ⟨rfl, rfl, upd_same _ _ _⟩
    · rcases upd_cases h with ⟨rfl, h'⟩ | ⟨h2, h⟩
      · cases h'; exact .inr (.inl ⟨rfl, rfl, by simp only [Z', upd_ne _ _ h1, upd_same]⟩)
      · exact .inr (.inr ⟨h2, h, by simp only [Z', upd_ne _ _ h1, upd_ne _ _ h2]⟩)
  have t2 : upd (upd σ.task t (some T1)) σ.next (some T2) σ.next = some T2 := upd_same _ _ _
  have t1 : upd (upd σ.task t (some T1)) σ.next (some T2) t = some T1 := by rw [upd_ne _ _ ne, upd_same]
  have z2 : Z' σ.next = kid mv rf := upd_same _ _ _
  have z1 : Z' t = s2 := by simp only [Z', upd_ne _ _ ne, upd_same]
  have old : ∀ u U, σ.task u = some U → u ≠ t →
      upd (upd σ.task t (some T1)) σ.next (some T2) u = some U ∧ Z' u = Z u := by
    intro u U hu h1
    have h2 : u ≠ σ.next := Nat.ne_of_lt (g.lt _ _ hu)
    exact ⟨by rw [upd_ne _ _ h2, upd_ne _ _ h1]; exact hu, by simp only [Z', upd_ne _ _ h2, upd_ne _ _ h1]⟩
  have kd : ∀ x, (kid mv rf).m x ≠ .dead → (Z t).m x ≠ .dead := by
    intro x h; simp only [kid] at h
    split at h
    · rename_i hx; rw [(a2 x hx).1]; simp
    · split at h
      · rename_i hx; exact (a3 x hx).1
      · exact absurd rfl h
  refine ⟨upd F σ.next [.root fl], Z', ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.fl, g.dl⟩
  · intro u U hu
    rcases look u U hu with ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨h1, h2, z⟩
    · rw [z, upd_same]
      refine ⟨?_, ⟨s3, s3, a4, S.le_refl _, .nil a5⟩, trivial, by simp [T2], ?_, fun x hx => i.live x (kd x hx),
        Nat.lt_succ_of_lt n1, by simp [T2, toks], by simp [T2, ids, toks]⟩
      · show WK (σ.nur n).fl [] _; rw [n2]; exact .nil
      · intro x; simp only [T2, kid]
        by_cases h1 : x ∈ mv <;> by_cases h2 : x ∈ rf <;> simp [h1, h2]
    · rw [z, upd_ne _ _ ne]
      refine ⟨i.wk, ⟨fun _ => kt, by simp⟩, i.rk.ext (xt _ _), by simp [T1], ?_, ?_, Nat.lt_succ_of_lt i.home, i.tk, i.nd⟩
      · intro x; rw [hm]; have := i.here x
        by_cases h1 : x ∈ mv <;> simp_all [T1]
      · intro x hx; rw [hm] at hx; split at hx
        · exact absurd rfl hx
        · exact i.live x hx
    · have w := g.ti _ _ h2
      rw [z, upd_ne _ _ (Nat.ne_of_lt (g.lt _ _ h2))]
      exact ⟨w.wk, w.ty, w.rk.ext (xt _ _), w.sees, w.here, w.live, Nat.lt_succ_of_lt w.home, w.tk, w.nd⟩
  · intro u U hu
    rcases look u U hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h, _⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (g.lt _ _ ht)
    · exact Nat.lt_succ_of_lt (g.lt _ _ h)
  · have from_ : ∀ u U y, upd (upd σ.task t (some T1)) σ.next (some T2) u = some U → (Z' u).m y = .own →
        ∃ u0 U0, σ.task u0 = some U0 ∧ (Z u0).m y = .own ∧ (U0.env y).1 = (U.env y).1 ∧
          (u0 = t ∧ (u = σ.next ∧ y ∈ mv ∨ u = t ∧ y ∉ mv) ∨ u0 ≠ t ∧ u = u0) := by
      intro u U y hu h
      rcases look u U hu with ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨h1, h2, z⟩
      · rw [z] at h; simp only [kid] at h
        split at h
        · rename_i hy; exact ⟨t, _, ht, (a2 y hy).1, rfl, .inl ⟨rfl, .inl ⟨rfl, hy⟩⟩⟩
        · split at h <;> cases h
      · rw [z, hm] at h; split at h
        · cases h
        · rename_i hy; exact ⟨u, _, ht, h, rfl, .inl ⟨rfl, .inr ⟨rfl, hy⟩⟩⟩
      · rw [z] at h; exact ⟨u, U, h2, h, rfl, .inr ⟨h1, rfl⟩⟩
    intro u U u' U' y y' hu hu' h1 h2 h3
    obtain ⟨v, V, c1, c2, c3, c4⟩ := from_ u U y hu h1
    obtain ⟨v', V', d1, d2, d3, d4⟩ := from_ u' U' y' hu' h2
    obtain ⟨rfl, rfl⟩ := g.uniq _ _ _ _ _ _ c1 d1 c2 d2 (by rw [c3, d3, h3])
    refine ⟨?_, rfl⟩
    rcases c4 with ⟨r, c4⟩ | ⟨r, c4⟩ <;> rcases d4 with ⟨r', d4⟩ | ⟨r', d4⟩
    · rcases c4 with ⟨q, m⟩ | ⟨q, m⟩ <;> rcases d4 with ⟨q', m'⟩ | ⟨q', m'⟩
      · rw [q, q']
      · exact absurd m m'
      · exact absurd m' m
      · rw [q, q']
    · exact absurd r r'
    · exact absurd r' r
    · rw [c4, d4]
  · have link : ∀ u U0, σ.task u = some U0 → (u = 0 ∧ (∀ x, (Z u).m x ≠ .bor)) ∨
        ∃ p P a b, p < u ∧ upd (upd σ.task t (some T1)) σ.next (some T2) p = some P ∧
          nursOf P.k = a ++ U0.home :: b ∧ ∀ x, (Z u).m x = .bor →
          ∃ y, (b.length, y) ∈ (Z' p).h ∧ (Z' p).m y ≠ .dead ∧ (P.env y).1 = (U0.env x).1 := by
      intro u U0 hu
      rcases g.par u U0 hu with h | ⟨p, P, a, b, lt, hp, hn, h⟩
      · exact .inl h
      · right
        by_cases c : p = t
        · subst c; rw [ht] at hp; cases hp
          refine ⟨p, T1, a, b, lt, t1, hn, fun x hx => ?_⟩
          obtain ⟨y, y1, y2, y3⟩ := h x hx
          refine ⟨y, z1 ▸ hh _ y1, ?_, y3⟩
          rw [z1, hm, ite_eq_right]; exact y2
          intro hy; exact (a2 y hy).2 _ y1
        · obtain ⟨o1, o2⟩ := old p P hp c
          exact ⟨p, P, a, b, lt, o1, hn, by rw [o2]; exact h⟩
    intro u U hu
    rcases look u U hu with ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨h1, h2, z⟩
    · right; refine ⟨t, T1, a, b, g.lt _ _ ht, t1, b2, fun x hx => ?_⟩
      rw [z] at hx; simp only [kid] at hx
      split at hx
      · cases hx
      · rename_i h1; split at hx
        · rename_i h2
          refine ⟨x, by rw [z1, b3]; exact hr x h2, ?_, rfl⟩
          rw [z1, hm, ite_eq_right h1]; exact (a3 x h2).1
        · cases hx
    · rw [z]
      have q : ∀ x, s2.m x = .bor → (Z u).m x = .bor := by
        intro x hx; rw [hm] at hx; split at hx
        · cases hx
        · exact hx
      rcases link u _ ht with ⟨h1, h⟩ | ⟨p, P, a, b, lt, hp, hn, h⟩
      · exact .inl ⟨h1, fun x hx => h x (q x hx)⟩
      · exact .inr ⟨p, P, a, b, lt, hp, hn, fun x hx => h x (q x hx)⟩
    · rw [z]; exact link u U h2
  · have q : ∀ u U i, upd (upd σ.task t (some T1)) σ.next (some T2) u = some U → i ∈ ids U.k →
        ∃ U0, σ.task u = some U0 ∧ i ∈ ids U0.k := by
      intro u U i hu hi
      rcases look u U hu with ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩ | ⟨h1, h2, z⟩
      · simp [T2, ids, toks] at hi
      · exact ⟨_, ht, hi⟩
      · exact ⟨U, h2, hi⟩
    intro u U u' U' i hu hu' h1 h2
    obtain ⟨V, c1, c2⟩ := q u U i hu h1
    obtain ⟨V', d1, d2⟩ := q u' U' i hu' h2
    exact g.toku _ _ _ _ _ c1 d1 c2 d2
  · intro i
    rcases g.shape i with h | ⟨h, u, U, y, h1, h2, h3⟩ | h | ⟨u, U, h1, h2⟩ | h
    · exact .inl h
    · right; left; refine ⟨h, ?_⟩
      by_cases c : u = t
      · subst c; rw [ht] at h1; cases h1
        by_cases d : y ∈ mv
        · exact ⟨_, T2, y, t2, by rw [z2]; simp [kid, d], h3⟩
        · exact ⟨_, T1, y, t1, by rw [z1, hm, ite_eq_right d]; exact h2, h3⟩
      · obtain ⟨o1, o2⟩ := old u U h1 c
        exact ⟨u, U, y, o1, by rw [o2]; exact h2, h3⟩
    · exact .inr (.inr (.inl h))
    · right; right; right; left
      by_cases c : u = t
      · subst c; rw [ht] at h1; cases h1; exact ⟨u, T1, t1, h2⟩
      · exact ⟨u, U, (old u U h1 c).1, h2⟩
    · exact .inr (.inr (.inr (.inr h)))
  · intro i hi
    exact g.fr i (Nat.le_of_succ_le hi)

theorem use_live {l} : Live l → Live (.use :: l) := fun ⟨n, h⟩ => ⟨n + 1, by simp [h, List.replicate_succ]⟩

/-- Every step of an accepted program keeps the invariant. -/
theorem G.step {σ τ : St} {F Z} (g : G σ F Z) (st : Step real σ τ) : ∃ F' Z', G τ F' Z' := by
  cases st with
  | @pure t o e c k c' k' ht p =>
    have i := g.ti _ _ ht
    obtain ⟨f', s', l, w, ty⟩ := p.ty i.wk i.ty
    obtain ⟨p1, p2, p3, p4, p5⟩ := p.same
    refine ⟨_, _, g.quiet (T' := ⟨o, e, c', k'⟩) ht rfl rfl rfl rfl p1 l.1 (.same rfl (Nat.le_refl _)) w ty
      ((p4 _ _ i.rk).same rfl (Nat.le_refl _)) (fun h => ?_) ?_ (fun j hj => (g.fr j hj).2) g.fl g.dl⟩
    · obtain ⟨u, a, b⟩ := i.sees (p5 h); exact ⟨u, (p3 _).trans a, b⟩
    · intro u U a b _ h; exact ⟨a, by rw [p2]; exact h, fun y hy => l.2 _ hy⟩
  | @cancel t o e k ht hs =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, b, d⟩ := i.ty
    cases a with | await a =>
    exact ⟨_, _, g.quiet (T' := ⟨o, e, .out .canc, k⟩) ht rfl rfl rfl rfl rfl rfl (.same rfl (Nat.le_refl _)) i.wk
      ⟨by simp, fun _ => a⟩ (i.rk.same rfl (Nat.le_refl _)) (fun _ => hs)
      (fun u U a b _ h => ⟨a, h, fun y hy => hy⟩) (fun j hj => (g.fr j hj).2) g.fl g.dl⟩
  | @acq t o e x k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, b, d⟩ := i.ty
    cases a with | acq a =>
    have hm : ∀ y, s2.m y = upd (Z t).m x .own y := fun y => (congrFun b.1 y).symm
    have hx : s2.m x = .own := by rw [hm, upd_same]
    have old : ∀ u U y, σ.task u = some U → (Z u).m y ≠ .dead → (U.env y).1 ≠ σ.next := by
      intro u U y hu h1 h2
      have := (g.ti _ _ hu).live y h1
      rw [h2, (g.fr _ (Nat.le_refl _)).1] at this; exact (live_no this).1 rfl
    exact ⟨_, _, g.value (T' := ⟨o, upd e x (σ.next, true), .out .norm, k⟩) (x := x) (s := s2) ht rfl rfl
      (Nat.le_succ _) (by simp [upd_same]) (Nat.lt_succ_self _) (.inr (Nat.le_refl _))
      (fun y hy => by rw [hm, upd_ne _ _ hy]) (fun y hy => upd_ne _ _ hy) b.2 (by simp [a]) ⟨fun _ => d, by simp⟩
      (by simp) (by simp [upd_same, hx]) (.inl ⟨0, rfl⟩)
      (fun _ u U y hu h1 h2 => absurd h2 (old u U y hu (by simp [h1]))) (fun _ h => absurd a h) (by simp [hx])
      (.inl ⟨⟨0, rfl⟩, .inl hx⟩)⟩
  | @use t o e x k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, b, d⟩ := i.ty
    cases a with | use a =>
    have hl := i.live x a
    have hn : (e x).1 < σ.next := by
      rcases Nat.lt_or_ge (e x).1 σ.next with h | h
      · exact h
      · have : Live (σ.hp (e x).1) := hl
        rw [(g.fr _ h).1] at this; exact absurd rfl (live_no this).1
    have hm : ∀ y, s2.m y = (Z t).m y := fun y => (congrFun b.1 y).symm
    refine ⟨_, _, g.value (T' := ⟨o, e, .out .norm, k⟩) (x := x) (s := s2) ht rfl rfl
      (Nat.le_refl _) rfl hn (.inl hl)
      (fun y _ => hm y) (fun y _ => rfl) b.2 (fun _ => rfl) ⟨fun _ => d, by simp⟩
      (by simp) (by rw [hm]; exact i.here x) (.inl (use_live hl))
      (fun h u U y hu h1 h2 => ?_) (fun _ _ => ⟨by rw [hm]; exact a, rfl⟩) (fun h => ⟨by rw [← hm]; exact h, rfl⟩)
      (.inl ⟨use_live hl, ?_⟩)⟩
    · rw [hm] at h; exact g.uniq _ _ _ _ _ _ hu ht h1 h h2
    · cases hv : (Z t).m x with
      | dead => exact absurd hv a
      | own => exact .inl (by rw [hm]; exact hv)
      | bor =>
        obtain ⟨q, Q, z, l, c1, c2, c3, c4⟩ := g.owner t _ x ht hv
        exact .inr ⟨q, Q, z, c1, c2, c4, by rintro rfl rfl; rw [hv] at c2; cases c2⟩
  | @con t o e x k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, b, d⟩ := i.ty
    cases a with | con a =>
    have hl := i.live x (by simp [a.1])
    have hn : (e x).1 < σ.next := by
      rcases Nat.lt_or_ge (e x).1 σ.next with h | h
      · exact h
      · have : Live (σ.hp (e x).1) := hl
        rw [(g.fr _ h).1] at this; exact absurd rfl (live_no this).1
    have hm : ∀ y, s2.m y = upd (Z t).m x .dead y := fun y => (congrFun b.1 y).symm
    have hx : s2.m x = .dead := by rw [hm, upd_same]
    refine ⟨_, _, g.value (T' := ⟨o, upd e x ((e x).1, false), .out .norm, k⟩) (x := x) (s := s2) ht rfl rfl
      (Nat.le_refl _) (by simp [upd_same]) hn (.inl hl)
      (fun y hy => by rw [hm, upd_ne _ _ hy]) (fun y hy => upd_ne _ _ hy) b.2 (fun _ => rfl) ⟨fun _ => d, by simp⟩
      (by simp) (by simp [upd_same, hx]) (.inr ⟨hx, fun u U y hu h1 h2 => ?_⟩)
      (by simp [hx]) (fun ⟨l, h⟩ _ => absurd h (a.2 l)) (by simp [hx])
      (.inr ?_)⟩
    · cases hv : (Z u).m y with
      | dead => exact absurd hv h1
      | own => exact g.uniq _ _ _ _ _ _ hu ht hv a.1 h2
      | bor =>
        obtain ⟨q, Q, z, l, c1, c2, c3, c4⟩ := g.owner u _ y hu hv
        obtain ⟨rfl, rfl⟩ := g.uniq _ _ _ _ _ _ c1 ht c2 a.1 (c4.trans h2)
        exact absurd c3 (a.2 l)
    · obtain ⟨n, h⟩ := hl; exact ⟨n, congrArg _ h⟩
  | @defer t o e b xs c d' k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, l, d⟩ := i.ty
    have fresh : σ.next ∉ ids k := ids_no g (.inr (Nat.le_refl _)) ht
    have key : ∃ s', Ok (.dfr b xs c :: F t) (Z t) d' s' ∧ KTy (.dfr σ.next b xs c :: k) (.dfr b xs c :: F t) s' := by
      cases a with
      | defer a1 a2 => exact ⟨_, a1, .dfr a2 l d⟩
      | errdefer a1 => exact ⟨_, a1, .edf l d⟩
    obtain ⟨s', a, d⟩ := key
    exact ⟨_, _, g.token (T' := ⟨o, e, .run _, .dfr σ.next b xs c :: k⟩) (i := σ.next) (l := [.reg b]) ht rfl rfl rfl
      (Nat.le_succ _) (.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) (.dfr i.wk) ⟨_, _, a, S.le_refl _, d⟩ i.rk (by simp) rfl
      (fun _ h => h) (by
        intro e he; simp only [toks, List.mem_cons] at he
        exact he.imp id fun h => ⟨fun h1 => fresh (h1 ▸ List.mem_map.2 ⟨e, h, rfl⟩), h⟩)
      (List.nodup_cons.2 ⟨fresh, i.nd⟩) (fun j h _ => List.mem_cons_of_mem _ h) (.inl (List.mem_cons_self ..))⟩
  | @shield t o e c k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, l, d⟩ := i.ty
    have fresh : σ.next ∉ ids k := ids_no g (.inr (Nat.le_refl _)) ht
    cases a with | shield a =>
    exact ⟨_, _, g.token (T' := ⟨o, e, .run c, .cl σ.next false .norm :: k⟩) (i := σ.next) (l := [.beg, .reg false]) ht rfl rfl rfl
      (Nat.le_succ _) (.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) (.cl i.wk) ⟨_, _, a, S.le_refl _, .clN l d⟩
      ⟨by simp, i.rk⟩ (by simp) rfl
      (fun _ h => h) (by
        intro e he; simp only [toks, List.mem_cons] at he
        exact he.imp id fun h => ⟨fun h1 => fresh (h1 ▸ List.mem_map.2 ⟨e, h, rfl⟩), h⟩)
      (List.nodup_cons.2 ⟨fresh, i.nd⟩) (fun j h _ => List.mem_cons_of_mem _ h) (.inl (List.mem_cons_self ..))⟩
  | @beg t o e h j b xs c k ht hr =>
    have i := g.ti _ _ ht
    have w := i.wk; have ty := i.ty; have nd := i.nd; have hh := i.here
    have hj : σ.hp j = [.reg b] := i.tk (j, [.reg b]) (List.mem_cons_self ..)
    generalize hf : F t = f at w ty
    cases w with | @dfr _ _ _ _ _ f' w =>
    have key : ∃ s1 s2, Ok (.cl :: f') (Z t) c s1 ∧ s1.le s2 ∧ KTy (.cl j b h :: k) (.cl :: f') s2 := by
      by_cases ch : h = .norm
      · subst ch
        cases ty.1 rfl with
        | dfr a l d => exact ⟨_, _, a, l, .clN (S.le_refl _) d⟩
        | edf => simp [runs] at hr
      · obtain ⟨s', a, d⟩ := (runs_ty hh ch (ty.2 ch)).1 hr
        exact ⟨_, _, a, S.le_refl _, .clX ch (S.le_refl _) d⟩
    have r := g.token (T' := ⟨o, e, .run c, .cl j b h :: k⟩) (i := j) (l := [.beg, .reg b]) (n := σ.next) ht rfl rfl rfl
      (Nat.le_refl _) (.inl (List.mem_cons_self ..)) (.cl w) key
      ⟨by rintro rfl; exact i.sees rfl, i.rk⟩ (by simp) rfl (fun _ h => h) (by
        intro e he; simp only [toks, List.mem_cons] at he
        refine he.imp id fun h => ⟨fun h1 => (List.nodup_cons.1 nd).1 (h1 ▸ List.mem_map.2 ⟨e, h, rfl⟩), List.mem_cons_of_mem _ h⟩)
      nd (fun j h _ => h) (.inl (List.mem_cons_self ..))
    rw [← hj] at r; exact ⟨_, _, r⟩
  | @off t o e h j b xs c k ht hr =>
    have i := g.ti _ _ ht
    have w := i.wk; have ty := i.ty; have nd := i.nd; have hh := i.here
    have hj : σ.hp j = [.reg b] := i.tk (j, [.reg b]) (List.mem_cons_self ..)
    have hb : b = true := by cases b <;> simp [runs] at hr ⊢
    subst hb
    generalize hf : F t = f at w ty
    cases w with | @dfr _ _ _ _ _ f' w =>
    have key : ∃ s2, (Z t).le s2 ∧ COk (.out h) k f' s2 := by
      by_cases ch : h = .norm
      · subst ch
        cases ty.1 rfl with | edf l d => exact ⟨_, l, fun _ => d, by simp⟩
      · exact ⟨_, S.le_refl _, by simp [ch], fun _ => (runs_ty hh ch (ty.2 ch)).2 hr⟩
    obtain ⟨s2, l, d⟩ := key
    have r := g.token (T' := ⟨o, e, .out h, k⟩) (i := j) (l := [.off, .reg true]) (n := σ.next) ht rfl rfl l.1
      (Nat.le_refl _) (.inl (List.mem_cons_self ..)) w d i.rk (fun x => by cases x; exact i.sees rfl) rfl l.2 (by
        intro e he
        exact .inr ⟨fun h1 => (List.nodup_cons.1 nd).1 (h1 ▸ List.mem_map.2 ⟨e, he, rfl⟩), List.mem_cons_of_mem _ he⟩)
      (List.nodup_cons.1 nd).2 (fun q h hq => (List.mem_cons.1 h).resolve_left hq) (.inr (.inr rfl))
    rw [← hj] at r; exact ⟨_, _, r⟩
  | @fin t o e h j b k ht =>
    have i := g.ti _ _ ht
    have w := i.wk; have ty := i.ty; have nd := i.nd
    have hj : σ.hp j = [.beg, .reg b] := i.tk (j, [.beg, .reg b]) (List.mem_cons_self ..)
    generalize hf : F t = f at w ty
    cases w with | @cl _ _ _ _ f' w =>
    have key : ∃ s2, (Z t).le s2 ∧ COk (.out h) k f' s2 := by
      cases ty.1 rfl with
      | clN l d => exact ⟨_, l, fun _ => d, by simp⟩
      | clX ch l d => exact ⟨_, l, by simp [ch], fun _ => d⟩
    obtain ⟨s2, l, d⟩ := key
    have r := g.token (T' := ⟨o, e, .out h, k⟩) (i := j) (l := [.fin, .beg, .reg b]) (n := σ.next) ht rfl rfl l.1
      (Nat.le_refl _) (.inl (List.mem_cons_self ..)) w d i.rk.2 (fun x => by cases x; exact i.rk.1 rfl) rfl l.2 (by
        intro e he
        exact .inr ⟨fun h1 => (List.nodup_cons.1 nd).1 (h1 ▸ List.mem_map.2 ⟨e, he, rfl⟩), List.mem_cons_of_mem _ he⟩)
      (List.nodup_cons.1 nd).2 (fun q h hq => (List.mem_cons.1 h).resolve_left hq) (.inr (.inl ⟨b, rfl⟩))
    rw [← hj] at r; exact ⟨_, _, r⟩
  | @opens t o e fl dl b k ht =>
    have i := g.ti _ _ ht
    obtain ⟨s1, s2, a, l, d⟩ := i.ty
    cases a with | nursery a0 a a1 a2 a3 a4 a5 =>
    have lt : σ.next < σ.next + 1 := Nat.lt_succ_self _
    have no : ∀ m, m ≠ σ.next → ∀ v, upd σ.nur σ.next v m = σ.nur m := fun m h v => upd_ne _ _ h
    have x : Ext σ (St.put { σ with nur := upd σ.nur σ.next ⟨false, fl, dl, upOf real o k⟩, next := σ.next + 1 }
        t ⟨o, e, .run b, .nurs σ.next fl :: k⟩) := by
      refine ⟨Nat.le_succ _, fun m h => ?_, fun m h => ?_, fun m u h => ?_⟩
      · simp only [St.put]; rw [no m (Nat.ne_of_lt h)]; exact ⟨rfl, rfl⟩
      · simp only [St.put]; rw [no m]; exact h
        rintro rfl; rw [(g.fr _ (Nat.le_refl _)).2] at h; cases h
      · simp only [St.put]; rw [no m]; exact h
        rintro rfl; rw [(g.fr _ (Nat.le_refl _)).2] at h; cases h
    refine ⟨_, _, g.quiet (T' := ⟨o, e, .run b, .nurs σ.next fl :: k⟩) ht rfl rfl rfl rfl rfl rfl x
      (.nurs a4 a5 (by rw [(x.old _ i.home).1]; exact i.wk))
      ⟨_, _, a, S.le_refl _, .nurs (a1.trans l) d a2 a3⟩
      ⟨lt, by simp [St.put, upd_same], by simp [St.put, upd_same], i.rk.ext x⟩ (by simp) ?_ ?_ ?_ ?_⟩
    · intro u U a b _ h; exact ⟨σ.next :: a, congrArg _ h, fun y hy => hy⟩
    · intro m hm
      have hm : σ.next + 1 ≤ m := hm
      simp only [St.put]; rw [no m (by omega)]; exact (g.fr m (by omega)).2
    · intro m h; simp only [St.put] at h ⊢; by_cases c : m = σ.next
      · subst c; simp [upd_same] at h
      · rw [no m c] at h ⊢; exact g.fl m h
    · intro m h; simp only [St.put] at h ⊢; by_cases c : m = σ.next
      · subst c; simp only [upd_same] at h ⊢; exact a0 h
      · rw [no m c] at h ⊢; exact g.dl m h
  | spawn ht hj => exact g.spawns ht hj
  | @mark t o e n fl k ht =>
    have i := g.ti _ _ ht
    refine ⟨F, Z, (g.fails ?_).2⟩
    have w := i.wk; have ty := i.ty.2 (by simp)
    generalize F t = f at w ty
    rw [i.rk.2.1]
    cases w with | nurs =>
    cases ty with
    | fails => rfl
    | nurs h => exact absurd rfl h
  | @leave t o e h n fl k ht hv hh hf =>
    have i := g.ti _ _ ht
    refine g.leaves ht (hv rfl) ?_ ?_
    · intro f' tt s a b _ _
      by_cases c : h = .norm
      · subst c; cases a rfl with | nurs l1 kt _ _ => exact ⟨_, l1, fun _ => kt, by simp⟩
      · cases b c with
        | fails => exact absurd rfl hh
        | nurs _ _ _ a => exact ⟨_, S.le_refl _, by simp [c], fun _ => a⟩
    · rintro rfl
      obtain ⟨u, h1, h2⟩ := i.sees rfl
      simp only [upOf, Option.some.injEq] at h1; subst h1
      obtain ⟨m, h3, h4⟩ := h2.up hf
      exact ⟨m, i.rk.2.2.1.symm.trans h3, h4⟩
  | @leaveE t o e h n fl k ht hv hf =>
    have i := g.ti _ _ ht
    have hfl : fl = true := i.rk.2.1 ▸ g.fl _ hf
    subst hfl
    refine g.leaves ht (hv rfl) ?_ (by simp)
    intro f' tt s a b _ w2
    refine ⟨tt, ?_, by simp, fun _ => w2 rfl⟩
    by_cases c : h = .norm
    · cases a c with | nurs _ _ _ l => exact l rfl
    · cases b c with
      | fails l => exact l
      | nurs _ l _ _ => exact l rfl
  | @leaveC t o e h n fl k ht hv hs =>
    refine g.leaves ht (hv rfl) ?_ (fun _ => hs)
    intro f' tt s a b w1 _
    by_cases c : h = .norm
    · cases a c with | nurs _ _ d _ => exact ⟨_, S.le_refl _, by simp, fun _ => d⟩
    · cases b c with
      | fails l => exact ⟨_, l, by simp, fun _ => w1 rfl⟩
      | nurs _ _ d _ => exact ⟨_, S.le_refl _, by simp, fun _ => d⟩
  | done ht _ => exact ⟨F, Z, g.ends ht⟩
  | @doneE t o e ht =>
    have i := g.ti _ _ ht
    have h : (σ.nur o).fl = true := by
      have w := i.wk; have ty := i.ty.2 (by simp)
      generalize F t = f at w ty
      cases w; cases ty with | root _ _ _ h => exact h rfl
    exact ⟨F, Z, (g.fails h).2.ends ht⟩
  | timer hd => exact ⟨F, Z, (g.fails (g.dl _ hd)).2⟩
  | dropped h => cases h
  | cut h => cases h

theorem init_one {c} (t T) (ht : (init c).task t = some T) : t = 0 ∧ T = ⟨0, fun _ => (0, false), .run c, []⟩ := by
  have ht : upd (fun _ => none) 0 (some (Task.mk 0 (fun _ => (0, false)) (.run c) [])) t = some T := ht
  rcases upd_cases ht with ⟨h1, h2⟩ | ⟨_, h2⟩
  · cases h2; exact ⟨h1, rfl⟩
  · cases h2

theorem G.init {c} (ok : Accepted c) : ∃ F Z, G (init c) F Z := by
  obtain ⟨s, a, h⟩ := ok
  have one := @init_one c
  have nn : ∀ n, n ≠ 0 → (Cancel.init c).nur n = {} := fun n h => upd_ne (fun _ => ({} : Nur)) _ h
  refine ⟨fun _ => [.root true], fun _ => kid [] [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t T ht; obtain ⟨rfl, rfl⟩ := one t T ht
    exact ⟨.nil, ⟨_, _, a, S.le_refl _, .nil h⟩, trivial, by simp, by simp [kid], by simp [kid], Nat.lt_succ_self 0,
      by simp [toks], by simp [ids, toks]⟩
  · intro t T ht; obtain ⟨rfl, rfl⟩ := one t T ht; exact Nat.lt_succ_self 0
  · intro t T t' T' x x' _ _ h; simp [kid] at h
  · intro t T ht; exact .inl ⟨(one t T ht).1, by simp [kid]⟩
  · intro t T t' T' i ht _ h; obtain ⟨rfl, rfl⟩ := one t T ht; simp [ids, toks] at h
  · intro i; exact .inl rfl
  · intro i hi; exact ⟨rfl, nn i (Nat.ne_of_gt hi)⟩
  · intro n h; by_cases e : n = 0
    · subst e; rfl
    · rw [nn n e] at h; cases h
  · intro n h; by_cases e : n = 0
    · subst e; rfl
    · rw [nn n e] at h; cases h

theorem reach {c σ} (ok : Accepted c) (st : Steps real (init c) σ) : ∃ F Z, G σ F Z := by
  generalize h : init c = σ0 at st
  induction st with
  | refl => subst h; exact G.init ok
  | tail _ st ih => obtain ⟨F, Z, g⟩ := ih; exact g.step st

/-! ## The theorems -/

/-- At every moment, whatever was cancelled: no value is used or consumed after it was consumed, and no
    deferred statement begins twice. -/
theorem always {c σ} (ok : Accepted c) (st : Steps real (init c) σ) (i : Nat) :
    σ.hp i = [] ∨ Live (σ.hp i) ∨ Gone (σ.hp i) ∨ (∃ e, σ.hp i = [.reg e]) ∨ (∃ e, σ.hp i = [.beg, .reg e]) ∨
      Done (σ.hp i) := by
  obtain ⟨F, Z, g⟩ := reach ok st
  rcases g.shape i with h | ⟨h, _⟩ | h | ⟨u, U, h1, h2⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain ⟨e, h3, rfl⟩ := List.mem_map.1 h2
    rw [(g.ti _ _ h1).tk e h3]
    have : ∀ k : List Frame, e ∈ toks k → (∃ b, e.2 = [.reg b]) ∨ ∃ b, e.2 = [.beg, .reg b] := by
      intro k; induction k with
      | nil => simp [toks]
      | cons a k ih =>
        intro h; cases a <;> simp only [toks, List.mem_cons] at h <;> try exact ih h
        · rcases h with rfl | h
          · exact .inl ⟨_, rfl⟩
          · exact ih h
        · rcases h with rfl | h
          · exact .inr ⟨_, rfl⟩
          · exact ih h
    rcases this _ h3 with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- When a nursery is over, none of its tasks is left, so none holds what it captured. -/
theorem nursery_over {c σ n} (ok : Accepted c) (st : Steps real (init c) σ)
    (h : ∀ t T, σ.task t = some T → n ∉ nursOf T.k) : ∀ t T, σ.task t = some T → t ≠ 0 → T.home ≠ n := by
  obtain ⟨F, Z, g⟩ := reach ok st
  rintro t T ht h0 rfl
  rcases g.par t T ht with ⟨h1, _⟩ | ⟨p, P, a, b, _, hp, hn, _⟩
  · exact h0 h1
  · exact h p P hp (by rw [hn]; simp)

/-- The main theorem. For every accepted program, every order of turns and every moment of cancellation:
    when the outermost block has ended, no task is left, every value was consumed exactly once, and every
    deferred statement was begun and finished once, or was an `errdefer` that was not needed. -/
theorem exactly_once {c σ} (ok : Accepted c) (st : Steps real (init c) σ) (done : σ.task 0 = none) :
    (∀ t, σ.task t = none) ∧ ∀ i, σ.hp i = [] ∨ Gone (σ.hp i) ∨ Done (σ.hp i) := by
  obtain ⟨F, Z, g⟩ := reach ok st
  have no : ∀ t T, σ.task t ≠ some T := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro T ht
      rcases g.par t T ht with ⟨rfl, _⟩ | ⟨p, P, a, b, lt, hp, _⟩
      · rw [done] at ht; cases ht
      · exact ih p lt P hp
  refine ⟨fun t => ?_, fun i => ?_⟩
  · cases h : σ.task t with
    | none => rfl
    | some T => exact absurd h (no t T)
  · rcases g.shape i with h | ⟨_, u, U, y, h1, _⟩ | h | ⟨u, U, h1, h2⟩ | h
    · exact .inl h
    · exact absurd h1 (no u U)
    · exact .inr (.inl h)
    · exact absurd h1 (no u U)
    · exact .inr (.inr h)

/-! ## A value given away on one path only -/

/- "Where a plain value was moved on some of the paths that meet, each of the others drops it at its end." The compiler
   writes that drop, so what runs is a program of this file, and all the theorems hold for it. What is proved here is that the
   drop is always one that the rules accept, and that the paths agree after it. Linear values never get here: E0207. -/

/-- `_ = move x` for each of `xs`. -/
def letGo : List Name → Cmd
  | [] => .skip
  | x :: xs => .seq (.con x) (letGo xs)

def S.lets (s : S) (xs : List Name) : S := ⟨fun x => if x ∈ xs then .dead else s.m x, s.h⟩

theorem letGo_ok {f} : ∀ {xs : List Name} {s : S}, xs.Nodup → (∀ x ∈ xs, s.free x) → Ok f s (letGo xs) (s.lets xs)
  | [], s, _, _ => by have : s.lets [] = s := by simp [S.lets]
                      rw [this]; exact .skip
  | x :: xs, s, nd, h => by
    have nd := List.nodup_cons.1 nd
    have rest : Ok f (s.set x .dead) (letGo xs) ((s.set x .dead).lets xs) := by
      refine letGo_ok nd.2 fun y hy => ⟨?_, (h y (List.mem_cons_of_mem _ hy)).2⟩
      have ne : y ≠ x := fun e => nd.1 (e ▸ hy)
      simp only [S.set]; rw [upd_ne _ _ ne]; exact (h y (List.mem_cons_of_mem _ hy)).1
    have same : (s.set x .dead).lets xs = s.lets (x :: xs) := by
      simp only [S.lets, S.set, S.mk.injEq, and_true]
      funext y; by_cases e : y = x <;> by_cases i : y ∈ xs <;> simp [upd, e, i]
    exact same ▸ .seq (.con (h x List.mem_cons_self)) rest

/-- Two arms may leave a name in different states if one has given it away and the other still owns it, lent to nobody:
    `xs` are those that only the second arm gave away, and `ys` those that only the first did. Then the arms with their drops
    are accepted, and behind them each such name is gone and every other one is as both left it. -/
theorem arms_meet {f s a b s1 s2} {xs ys : List Name} (ha : Ok f s a s1) (hb : Ok f s b s2)
    (nx : xs.Nodup) (ny : ys.Nodup) (fx : ∀ x ∈ xs, s1.free x ∧ s2.m x = .dead) (fy : ∀ y ∈ ys, s2.free y ∧ s1.m y = .dead)
    (same : ∀ x, x ∉ xs → x ∉ ys → s1.m x = s2.m x) :
    Ok f s (.ite (.seq a (letGo xs)) (.seq b (letGo ys))) ⟨(s1.lets xs).m, s1.h ++ s2.h⟩ ∧
      ∀ x, (s1.lets xs).m x = if x ∈ xs ∨ x ∈ ys then .dead else s1.m x := by
  have agree : (s2.lets ys).m = (s1.lets xs).m := by
    funext x; simp only [S.lets]
    by_cases i : x ∈ xs <;> by_cases j : x ∈ ys <;> simp only [i, j, ite_true, ite_false]
    · exact (fx x i).2
    · exact (fy x j).2.symm
    · exact (same x i j).symm
  refine ⟨.ite (.seq ha (letGo_ok nx fun x h => (fx x h).1)) (.seq hb (letGo_ok ny fun y h => (fy y h).1))
    ⟨rfl, fun e h => List.mem_append_left _ h⟩ ⟨agree, fun e h => List.mem_append_right _ h⟩, fun x => ?_⟩
  simp only [S.lets]
  by_cases i : x ∈ xs <;> by_cases j : x ∈ ys <;> simp only [i, j, ite_true, ite_false, or_true, or_false]
  exact (fy x j).2

/-- An arm that leaves meets nobody, so the other one keeps what it has. -/
theorem arm_leaves {f s a b s1} (ha : ∀ t, Ok f s a t) (hb : Ok f s b s1) : Ok f s (.ite a b) s1 :=
  .ite (ha s1) hb (S.le_refl _) (S.le_refl _)

/-- While a task may still use a value, the other arm cannot let go of it: this is E0312. -/
theorem held_stays {f s s'} {x : Name} {l} (h : (l, x) ∈ s.h) : ¬ Ok f s (.con x) s' := by
  intro o; cases o with | con free => exact free.2 l h

/-! ## Work that another thread goes on with -/

/- `await isolate.run(…)` begins the work here, and begins it again as the only task of a nursery if that takes too long. So
   it needs no rule of its own: what it was lent is held until the thread has let go, also after a cancel, and `always`,
   `nursery_over` and `exactly_once` hold for it as it stands. That the helper runs beside all tasks is one of the orders of
   turns: only it and those who read touch what is lent. A deadline is a trap, and a trap is a `fail`. -/

/-- The work looks at each of `xs`. -/
def reads : List Name → Cmd
  | [] => .skip
  | x :: xs => .seq (.use x) (reads xs)
def work (xs : List Name) : Cmd := .seq (.loop (reads xs)) (.ite .skip .fail)
def away (xs : List Name) : Cmd :=
  .seq (.loop (reads xs)) (.ite .skip (.ite .fail (.nursery true false (.spawn 0 [] xs (work xs)))))

theorem reads_ok {f s} : ∀ {xs : List Name}, (∀ x ∈ xs, s.m x ≠ .dead) → Ok f s (reads xs) s
  | [], _ => .skip
  | x :: _, h => .seq (.use (h x List.mem_cons_self)) (reads_ok fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- It is accepted wherever a pause and a failure are and all that is lent is there, and changes nothing for the caller.
    `new`: every hold is that of a nursery that is open already. -/
theorem away_ok {f s xs} (there : ∀ x ∈ xs, s.m x ≠ .dead) (new : ∀ e ∈ s.h, e.1 ≠ lvl f)
    (canc : Out f .canc s) (err : Out f .err s) : Ok f s (away xs) s := by
  have le := S.le_refl s
  have back : (gave s (lvl f) [] xs).rel (lvl f) = s := by
    have a : (xs.map fun x => (lvl f, x)).filter (fun e => e.1 != lvl f) = [] := by
      simp [List.filter_eq_nil_iff]
    have b : s.h.filter (fun e => e.1 != lvl f) = s.h := by
      rw [List.filter_eq_self]; intro e h; simpa using new e h
    simp [S.rel, gave, a, b]
  have lent : ∀ x ∈ xs, (kid [] xs).m x ≠ .dead := fun x h => by simp [kid, h]
  have none : (kid [] xs).none := fun x => by by_cases h : x ∈ xs <;> simp [kid, h]
  have child : Ok [.root true] (kid [] xs) (work xs) (kid [] xs) :=
    .seq (.loop (S.le_refl _) (reads_ok lent) (S.le_refl _))
      (.ite .skip (.fail (.root none (by simp) (by simp) fun _ => rfl)) (S.le_refl _) (S.le_refl _))
  refine .seq (.loop le (reads_ok there) le) (.ite .skip (.ite (.fail err) ?_ le le) le le)
  refine .nursery (t := s) (s1 := gave s (lvl f) [] xs) (by simp) (.spawn rfl (by simp) (fun x h => ⟨there x h, by simp⟩) child none) ?_ ?_ ?_ ?_ ?_
  · rw [back]; exact le
  · rw [back]; exact canc
  · intro _; rw [back]; exact le
  · intro _; exact canc
  · intro _; exact err

/-! ## Every accepted program can still reach its end from wherever it is -/

/-- A nursery is open in one task only. -/
structure Uq (σ : St) : Prop where
  pos  : 0 < σ.next
  root : ∀ T, σ.task 0 = some T → T.home = 0
  lt   : ∀ t T n, σ.task t = some T → n ∈ nursOf T.k → 0 < n ∧ n < σ.next
  uniq : ∀ t T t' T' n, σ.task t = some T → σ.task t' = some T' → n ∈ nursOf T.k → n ∈ nursOf T'.k → t = t'

theorem Uq.by {σ τ : St} (u : Uq σ) (nx : σ.next ≤ τ.next)
    (h : ∀ t T, τ.task t = some T → t ≠ 0 ∧ nursOf T.k = [] ∨ ∃ T0, σ.task t = some T0 ∧ T.home = T0.home ∧
      ∀ n ∈ nursOf T.k, n ∈ nursOf T0.k ∨ n = σ.next ∧ n < τ.next ∧ ∀ t' T', τ.task t' = some T' → n ∈ nursOf T'.k → t' = t) :
    Uq τ := by
  refine ⟨Nat.lt_of_lt_of_le u.pos nx, fun T hT => ?_, fun t T n hT hn => ?_, fun t T t' T' n hT hT' hn hn' => ?_⟩
  · rcases h 0 T hT with ⟨h, _⟩ | ⟨T0, h1, h2, _⟩
    · exact absurd rfl h
    · exact h2.trans (u.root _ h1)
  · rcases h t T hT with ⟨_, h⟩ | ⟨T0, h1, _, h3⟩
    · rw [h] at hn; cases hn
    · rcases h3 n hn with h | ⟨rfl, h, _⟩
      · exact ⟨(u.lt _ _ _ h1 h).1, Nat.lt_of_lt_of_le (u.lt _ _ _ h1 h).2 nx⟩
      · exact ⟨u.pos, h⟩
  · rcases h t T hT with ⟨_, h⟩ | ⟨T0, h1, _, h3⟩
    · rw [h] at hn; cases hn
    rcases h t' T' hT' with ⟨_, h⟩ | ⟨T0', h1', _, h3'⟩
    · rw [h] at hn'; cases hn'
    rcases h3 n hn with a | ⟨_, _, a⟩
    · rcases h3' n hn' with b | ⟨_, _, b⟩
      · exact u.uniq _ _ _ _ _ h1 h1' a b
      · exact b t T hT hn
    · exact (a t' T' hT' hn').symm

theorem Uq.one {σ τ : St} {t T T'} (u : Uq σ) (ht : σ.task t = some T) (h : τ.task = upd σ.task t (some T'))
    (nx : σ.next ≤ τ.next) (ho : T'.home = T.home) (hk : ∀ n ∈ nursOf T'.k, n ∈ nursOf T.k) : Uq τ :=
  u.by nx fun v V hv => by
    rw [h] at hv
    rcases upd_cases hv with ⟨rfl, h1⟩ | ⟨_, h⟩
    · cases h1; exact .inr ⟨T, ht, ho, fun _ hn => .inl (hk _ hn)⟩
    · exact .inr ⟨V, h, rfl, fun _ hn => .inl hn⟩

theorem Uq.less {σ τ : St} (u : Uq σ) (nx : σ.next ≤ τ.next) (h : ∀ t T, τ.task t = some T → σ.task t = some T) : Uq τ :=
  u.by nx fun v V hv => .inr ⟨V, h v V hv, rfl, fun _ hn => .inl hn⟩

theorem Uq.step {r σ τ} (u : Uq σ) (st : Step r σ τ) : Uq τ := by
  have rm : ∀ t v V, upd σ.task t none v = some V → σ.task v = some V := by
    intro t v V h; rcases upd_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact h
  have r0 : σ.next ≤ σ.next := Nat.le_refl _
  have r1 : σ.next ≤ σ.next + 1 := Nat.le_succ _
  cases st with
  | pure ht p => exact u.one ht rfl r0 rfl (by simp [p.same.2.1])
  | cancel ht _ => exact u.one ht rfl r0 rfl (fun _ h => h)
  | acq ht => exact u.one ht rfl r1 rfl (fun _ h => h)
  | use ht => exact u.one ht rfl r0 rfl (fun _ h => h)
  | con ht => exact u.one ht rfl r0 rfl (fun _ h => h)
  | defer ht => exact u.one ht rfl r1 rfl (fun _ h => h)
  | shield ht => exact u.one ht rfl r1 rfl (fun _ h => h)
  | beg ht _ => exact u.one ht rfl r0 rfl (fun _ h => h)
  | off ht _ => exact u.one ht rfl r0 rfl (fun _ h => h)
  | fin ht => exact u.one ht rfl r0 rfl (fun _ h => h)
  | leave ht => exact u.one ht rfl r0 rfl (fun _ h => List.mem_cons_of_mem _ h)
  | leaveE ht => exact u.one ht rfl r0 rfl (fun _ h => List.mem_cons_of_mem _ h)
  | leaveC ht => exact u.one ht rfl r0 rfl (fun _ h => List.mem_cons_of_mem _ h)
  | mark _ => exact u.less r0 (fun _ _ h => h)
  | timer _ => exact u.less r0 (fun _ _ h => h)
  | done _ _ => exact u.less r0 (rm _)
  | doneE _ => exact u.less r0 (rm _)
  | dropped _ _ _ => exact u.less r0 (rm _)
  | cut _ ht => exact u.one ht rfl r0 rfl (fun _ h => h)
  | @opens t o e fl dl b k ht =>
    refine u.by r1 fun v V hv => ?_
    rcases upd_cases hv with ⟨rfl, h⟩ | ⟨_, h⟩
    · cases h; refine .inr ⟨_, ht, rfl, fun n hn => ?_⟩
      rcases List.mem_cons.1 hn with rfl | hn
      · refine .inr ⟨rfl, Nat.lt_succ_self _, fun w W hw hm => ?_⟩
        rcases upd_cases hw with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exact absurd (u.lt _ _ _ h hm).2 (Nat.lt_irrefl _)
      · exact .inl hn
    · exact .inr ⟨V, h, rfl, fun _ hn => .inl hn⟩
  | spawn ht _ =>
    refine u.by r1 fun v V hv => ?_
    rcases upd_cases hv with ⟨rfl, h⟩ | ⟨_, hv⟩
    · cases h; exact .inl ⟨Nat.ne_of_gt u.pos, rfl⟩
    · rcases upd_cases hv with ⟨rfl, h⟩ | ⟨_, h⟩
      · cases h; exact .inr ⟨_, ht, rfl, fun _ hn => .inl hn⟩
      · exact .inr ⟨V, h, rfl, fun _ hn => .inl hn⟩

theorem Uq.init (c) : Uq (init c) := by
  have one := @init_one c
  refine ⟨Nat.one_pos, fun T h => by rw [(one _ _ h).2], fun t T n h hn => ?_, fun t T t' T' n h h' _ _ => ?_⟩
  · rw [(one _ _ h).2] at hn; cases hn
  · rw [(one _ _ h).1, (one _ _ h').1]

theorem Steps.trans {r a b c} (h : Steps r a b) (k : Steps r b c) : Steps r a c := by
  induction k with | refl => exact h | tail _ s ih => exact .tail ih s

/-- What is left to do when no loop goes round again. -/
def sz : Cmd → Nat
  | .skip | .acq _ | .use _ | .con _ | .await | .fail | .ret | .brk | .loop _ => 1
  | .seq a b | .ite a b | .rescue a b => sz a + sz b + 2
  | .call c | .shield c | .nursery _ _ c => sz c + 2
  | .defer _ _ c b => sz c + sz b + 3
  | .spawn _ _ _ c => sz c + 3
def fw : Frame → Nat
  | .seq c | .rescue c => sz c + 1
  | .dfr _ _ _ c => sz c + 2
  | .loop _ => 2
  | .fn | .cl _ _ _ | .nurs _ _ => 1
def kw : List Frame → Nat
  | [] => 0
  | a :: k => fw a + kw k
def cw : Ctl → Nat
  | .new c => sz c + 1
  | .run c => sz c
  | .out _ => 0
def tw : Option Task → Nat
  | none => 0
  | some T => cw T.ctl + kw T.k + 1
def total (f : Nat → Option Task) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + tw (f n)
def St.left (σ : St) : Nat := total σ.task σ.next

theorem total_same {f g : Nat → Option Task} {n} (h : ∀ t < n, f t = g t) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; rw [ih fun t ht => h t (Nat.lt_succ_of_lt ht), h n (Nat.lt_succ_self n)]

theorem total_upd (f : Nat → Option Task) {n t v} (h : t < n) : total (upd f t v) n + tw (f t) = total f n + tw v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [total]
    by_cases e : t = n
    · subst e; rw [upd_same, total_same (g := f) fun u hu => upd_ne _ _ (Nat.ne_of_lt hu)]; omega
    · rw [upd_ne _ _ (Ne.symm e)]; have := ih (by omega); omega

theorem left_one {σ τ : St} {t v} (hl : t < σ.next) (h : τ.task = upd σ.task t v)
    (hw : tw v < tw (σ.task t)) (nx : τ.next = σ.next ∨ τ.next = σ.next + 1 ∧ σ.task σ.next = none) : τ.left < σ.left := by
  have a := total_upd σ.task (v := v) hl
  simp only [St.left, h]
  rcases nx with e | ⟨e, z⟩ <;> rw [e]
  · omega
  · simp only [total]; rw [upd_ne _ _ (Nat.ne_of_gt hl), z]; simp only [tw]; omega

/-- The youngest task can always go on, towards its end. -/
theorem G.nearer {σ F Z t T} (g : G σ F Z) (u : Uq σ) (ht : σ.task t = some T) (top : ∀ v V, σ.task v = some V → v ≤ t) :
    ∃ τ, Steps real σ τ ∧ τ.left < σ.left := by
  have hl := g.lt _ _ ht
  have nx : σ.task σ.next = none := by
    cases h : σ.task σ.next with
    | none => rfl
    | some V => exact absurd (g.lt _ _ h) (Nat.lt_irrefl _)
  have go : ∀ {τ v}, Step real σ τ → τ.task = upd σ.task t v → tw v < tw (some T) →
      (τ.next = σ.next ∨ τ.next = σ.next + 1) → ∃ τ, Steps real σ τ ∧ τ.left < σ.left := by
    intro τ v st h hw n
    exact ⟨τ, .tail .refl st, left_one hl h (by rw [ht]; exact hw) (n.imp id (⟨·, nx⟩))⟩
  have over : ∀ n, n ∈ nursOf T.k → σ.over n := by
    rintro n hn v _ V hv rfl
    rcases g.par v V hv with ⟨rfl, _⟩ | ⟨p, P, a, b, lt, hp, hP, _⟩
    · rw [u.root _ hv] at hn; exact absurd (u.lt _ _ _ ht hn).1 (Nat.lt_irrefl _)
    · have := u.uniq _ _ _ _ _ ht hp hn (by rw [hP]; simp)
      have := top v V hv; omega
  have i := g.ti _ _ ht
  obtain ⟨o, e, c, k⟩ := T
  have pure : ∀ {c' k'}, Pure c k c' k' → cw c' + kw k' < cw c + kw k → ∃ τ, Steps real σ τ ∧ τ.left < σ.left :=
    fun p h => go (.pure ht p) rfl (by simp only [tw]; omega) (.inl rfl)
  cases c with
  | new c => exact pure .start (by simp [cw])
  | run c =>
    cases c with
    | skip => exact pure .skip (by simp [cw, sz])
    | await => exact pure .await (by simp [cw, sz])
    | fail => exact pure .fail (by simp [cw, sz])
    | ret => exact pure .ret (by simp [cw, sz])
    | brk => exact pure .brk (by simp [cw, sz])
    | loop b => exact pure .loop0 (by simp [cw, sz])
    | seq a b => exact pure .seq (by simp only [cw, sz, kw, fw]; omega)
    | ite a b => exact pure .iteL (by simp only [cw, sz]; omega)
    | call a => exact pure .call (by simp only [cw, sz, kw, fw]; omega)
    | rescue a b => exact pure .rescue (by simp only [cw, sz, kw, fw]; omega)
    | acq x => exact go (.acq ht) rfl (by simp [tw, cw, sz]) (.inr rfl)
    | use x => exact go (.use ht) rfl (by simp [tw, cw, sz]) (.inl rfl)
    | con x => exact go (.con ht) rfl (by simp [tw, cw, sz]) (.inl rfl)
    | shield c => exact go (.shield ht) rfl (by simp only [tw, cw, sz, kw, fw]; omega) (.inr rfl)
    | defer b xs c d => exact go (.defer ht) rfl (by simp only [tw, cw, sz, kw, fw]; omega) (.inr rfl)
    | nursery fl dl b => exact go (.opens ht) rfl (by simp only [tw, cw, sz, kw, fw]; omega) (.inr rfl)
    | spawn j mv rf c =>
      obtain ⟨s1, s2, a, _⟩ := i.ty
      cases a with | spawn a1 =>
      obtain ⟨n, _, _, hn, _⟩ := nth_ok i.wk a1
      refine ⟨_, .tail .refl (.spawn ht hn), ?_⟩
      have a := total_upd σ.task (v := some ⟨o, fun x => ((e x).1, (e x).2 && !mv.contains x), .out .norm, k⟩) hl
      rw [ht] at a
      simp only [St.left, St.put, total, upd_same]
      rw [total_same (g := upd σ.task t _) fun v hv => upd_ne _ _ (Nat.ne_of_lt hv)]
      simp only [tw, cw, kw, sz] at a ⊢; omega
  | out h =>
    cases k with
    | nil =>
      by_cases c : h = .err
      · subst c; exact go (.doneE ht) rfl (by simp [tw]) (.inl rfl)
      · exact go (.done ht c) rfl (by simp [tw]) (.inl rfl)
    | cons a k =>
      cases a with
      | seq c =>
        by_cases ch : h = .norm
        · subst ch; exact pure .seqN (by simp only [cw, kw, fw]; omega)
        · exact pure (.seqX ch) (by simp only [cw, kw, fw]; omega)
      | loop b =>
        by_cases ch : h = .norm
        · subst ch; exact pure .loopN (by simp only [cw, kw, fw, sz]; omega)
        · by_cases cb : h = .brk
          · subst cb; exact pure .loopB (by simp only [cw, kw, fw]; omega)
          · exact pure (.loopX ch cb) (by simp only [cw, kw, fw]; omega)
      | fn =>
        by_cases ch : h = .ret
        · subst ch; exact pure .fnR (by simp only [cw, kw, fw]; omega)
        · exact pure (.fnX ch) (by simp only [cw, kw, fw]; omega)
      | rescue b =>
        by_cases ch : h = .err
        · subst ch; exact pure .catchE (by simp only [cw, kw, fw]; omega)
        · exact pure (.catchX ch) (by simp only [cw, kw, fw]; omega)
      | dfr j b xs c =>
        cases hr : runs b h xs (fun x => (e x).2) with
        | true => exact go (.beg ht hr) rfl (by simp only [tw, cw, kw, fw]; omega) (.inl rfl)
        | false => exact go (.off ht hr) rfl (by simp only [tw, cw, kw, fw]; omega) (.inl rfl)
      | cl j b h' =>
        by_cases ch : h = .norm
        · subst ch; exact go (.fin ht) rfl (by simp only [tw, cw, kw, fw]; omega) (.inl rfl)
        · exfalso
          have w := i.wk; have ty := i.ty.2 ch
          generalize F t = f at w ty
          cases w; cases ty
          obtain ⟨_, h, _⟩ := i.sees rfl
          simp [upOf, real] at h
      | nurs n fl =>
        have hv : real.waits = true → σ.over n := fun _ => over n (List.mem_cons_self ..)
        cases hf : (σ.nur n).failed with
        | true => exact go (.leaveE ht hv hf) rfl (by simp only [tw, cw, kw, fw]; omega) (.inl rfl)
        | false =>
          by_cases ch : h = .err
          · subst ch
            refine ⟨_, .tail (.tail .refl (.mark ht)) (.leaveE (n := n) ht hv (by simp [St.fails, upd_same])), ?_⟩
            exact left_one hl rfl (by rw [ht]; simp only [tw, cw, kw, fw]; omega) (.inl rfl)
          · exact go (.leave ht hv ch hf) rfl (by simp only [tw, cw, kw, fw]; omega) (.inl rfl)

/-- Nothing gets stuck: from every state that an accepted program can reach, some order of turns ends it. -/
theorem can_end {c σ} (ok : Accepted c) (st : Steps real (init c) σ) :
    ∃ τ, Steps real σ τ ∧ ∀ t, τ.task t = none := by
  have uq : Uq σ := by
    generalize h : init c = σ0 at st
    induction st with
    | refl => subst h; exact Uq.init c
    | tail _ s ih => exact ih.step s
  obtain ⟨F, Z, g⟩ := reach ok st
  generalize hw : σ.left = w
  clear st
  induction w using Nat.strongRecOn generalizing σ F Z with
  | ind w ih =>
  by_cases none : ∀ t, σ.task t = none
  · exact ⟨σ, .refl, none⟩
  · have last : ∀ n, (∀ t, σ.task t = .none) ∨ (∃ t T, σ.task t = some T ∧ ∀ v V, σ.task v = some V → v ≤ t) ∨
        ∃ v V, σ.task v = some V ∧ n ≤ v := by
      intro n
      induction n with
      | zero =>
        by_cases h : ∃ v V, σ.task v = some V
        · obtain ⟨v, V, h⟩ := h; exact .inr (.inr ⟨v, V, h, Nat.zero_le _⟩)
        · left; intro t; cases ht : σ.task t with
          | none => rfl
          | some T => exact absurd ⟨t, T, ht⟩ h
      | succ n ih =>
        rcases ih with h | h | ⟨v, V, h, l⟩
        · exact .inl h
        · exact .inr (.inl h)
        · by_cases c : ∃ v V, σ.task v = some V ∧ n + 1 ≤ v
          · exact .inr (.inr c)
          · right; left; refine ⟨v, V, h, fun v' V' h' => ?_⟩
            rcases Nat.lt_or_ge v v' with q | q
            · exact absurd ⟨v', V', h', by omega⟩ c
            · exact q
    rcases last σ.next with h | ⟨t, T, ht, top⟩ | ⟨v, V, h, l⟩
    · exact absurd h none
    · obtain ⟨τ, s1, lt⟩ := g.nearer uq ht top
      have more : ∃ F Z, G τ F Z := by
        clear lt
        induction s1 with
        | refl => exact ⟨F, Z, g⟩
        | tail _ s ih => obtain ⟨F, Z, g⟩ := ih; exact g.step s
      have uq' : Uq τ := by
        clear lt more
        induction s1 with
        | refl => exact uq
        | tail _ s ih => exact ih.step s
      obtain ⟨F', Z', g'⟩ := more
      obtain ⟨υ, s2, e⟩ := ih _ (hw ▸ lt) uq' F' Z' g' rfl
      exact ⟨υ, s1.trans s2, e⟩
    · have := g.lt _ _ h; omega

/-! ## The rules are not empty: programs that run

  `exec` takes one step that it is told, so that a run can be shown by computing it. -/

inductive Act where
  | go (t : Nat)                           -- task `t` takes its usual step
  | alt (t : Nat)                          -- or the other one: cancelled, another round, the second branch
  | time (n : Nat)                         -- the clock of nursery `n`; of 0, a cancel from outside

def over (σ : St) (n : Nat) : Bool :=
  (List.range σ.next).all fun t => match σ.task t with | some T => T.home != n | none => true

theorem over_ok {σ n} (h : over σ n = true) : σ.over n := by
  intro t ht T hT e
  have := List.all_eq_true.1 h t (List.mem_range.2 ht)
  rw [hT] at this; simp [e] at this

def sees (r : Rules) (nur : Nat → Nur) (home : Nat) (k : List Frame) : Bool :=
  match upOf r home k with | some u => seen 9 nur u | none => false

theorem sees_ok {r nur home k} (h : sees r nur home k = true) : Sees r nur home k := by
  simp only [sees] at h; split at h
  · rename_i u hu; exact ⟨u, hu, 9, h⟩
  · cases h

def pures (alt : Bool) : Ctl → List Frame → Option (Ctl × List Frame)
  | .new c, k => some (.run c, k)
  | .run .skip, k | .run .await, k => some (.out .norm, k)
  | .run .fail, k => some (.out .err, k)
  | .run .ret, k => some (.out .ret, k)
  | .run .brk, k => some (.out .brk, k)
  | .run (.seq a b), k => some (.run a, .seq b :: k)
  | .run (.ite a b), k => some (.run (if alt then b else a), k)
  | .run (.loop b), k => some (if alt then (.run b, .loop b :: k) else (.out .norm, k))
  | .run (.call c), k => some (.run c, .fn :: k)
  | .run (.rescue a b), k => some (.run a, .rescue b :: k)
  | .out h, .seq c :: k => some (if h = .norm then .run c else .out h, k)
  | .out h, .loop b :: k => some (if h = .norm then .run (.loop b) else if h = .brk then .out .norm else .out h, k)
  | .out h, .fn :: k => some (if h = .ret then .out .norm else .out h, k)
  | .out h, .rescue b :: k => some (if h = .err then .run b else .out h, k)
  | _, _ => none

theorem pures_ok {alt c k q} (h : pures alt c k = some q) : Pure c k q.1 q.2 := by
  unfold pures at h
  split at h <;> cases h <;> try constructor
  · cases alt <;> constructor
  · cases alt <;> constructor
  · split
    · rename_i e; subst e; constructor
    · rename_i e; exact .seqX e
  · split
    · rename_i e; subst e; constructor
    · split
      · rename_i e; subst e; constructor
      · rename_i e1 e2; exact .loopX e1 e2
  · split
    · rename_i e; subst e; constructor
    · rename_i e; exact .fnX e
  · split
    · rename_i e; subst e; constructor
    · rename_i e; exact .catchX e

def heaps (r : Rules) (σ : St) (t o : Nat) (e : Name → Nat × Bool) : Ctl → List Frame → Option St
  | .run (.acq x), k => some ((σ.new [.acq]).put t ⟨o, upd e x (σ.next, true), .out .norm, k⟩)
  | .run (.use x), k => some ((σ.log (e x).1 .use).put t ⟨o, e, .out .norm, k⟩)
  | .run (.con x), k => some ((σ.log (e x).1 .con).put t ⟨o, upd e x ((e x).1, false), .out .norm, k⟩)
  | .run (.defer b xs c d), k => some ((σ.new [.reg b]).put t ⟨o, e, .run d, .dfr σ.next b xs c :: k⟩)
  | .run (.shield c), k => some ((σ.new [.beg, .reg false]).put t ⟨o, e, .run c, .cl σ.next false .norm :: k⟩)
  | .run (.nursery fl dl b), k =>
      some (St.put { σ with nur := upd σ.nur σ.next ⟨false, fl, dl, upOf r o k⟩, next := σ.next + 1 }
        t ⟨o, e, .run b, .nurs σ.next fl :: k⟩)
  | .run (.spawn j mv rf c), k => (nth k j).map fun n =>
      St.put (St.put { σ with next := σ.next + 1 }
        t ⟨o, fun x => ((e x).1, (e x).2 && !mv.contains x), .out .norm, k⟩)
        σ.next ⟨n, fun x => ((e x).1, mv.contains x || rf.contains x), .new c, []⟩
  | .out h, .dfr i b xs c :: k => some (match runs b h xs (fun x => (e x).2) with
      | true => (σ.log i .beg).put t ⟨o, e, .run c, .cl i b h :: k⟩
      | false => (σ.log i .off).put t ⟨o, e, .out h, k⟩)
  | .out .norm, .cl i _ h :: k => some ((σ.log i .fin).put t ⟨o, e, .out h, k⟩)
  | .out .canc, .cl _ _ _ :: k => if r.shields = false then some (σ.put t ⟨o, e, .out .canc, k⟩) else none
  | .out h, .nurs n _ :: k =>
      if h = .err ∧ (σ.nur n).failed = false then some (σ.fails n)
      else if r.waits = false ∨ over σ n = true then
        some (σ.put t ⟨o, e, .out (if (σ.nur n).failed then .err else h), k⟩)
      else none
  | .out h, [] => some (if h = .err then { σ.fails o with task := upd σ.task t none }
      else { σ with task := upd σ.task t none })
  | _, _ => none

theorem heaps_ok {r σ t o e c k τ} (ht : σ.task t = some ⟨o, e, c, k⟩) (h : heaps r σ t o e c k = some τ) :
    Step r σ τ := by
  unfold heaps at h
  split at h
  · cases h; exact .acq ht
  · cases h; exact .use ht
  · cases h; exact .con ht
  · cases h; exact .defer ht
  · cases h; exact .shield ht
  · cases h; exact .opens ht
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨n, h1, rfl⟩ := h; exact .spawn ht h1
  · cases h; split
    · rename_i hr; exact .beg ht hr
    · rename_i hr; exact .off ht hr
  · cases h; exact .fin ht
  · split at h <;> cases h; rename_i c; exact .cut c ht
  · split at h
    · rename_i c; cases h; obtain ⟨rfl, _⟩ := c; exact .mark ht
    · rename_i c; split at h
      · rename_i w; cases h
        have hv : r.waits = true → σ.over _ := fun a => w.elim (fun b => by rw [a] at b; cases b) over_ok
        split
        · rename_i f; exact .leaveE ht hv f
        · rename_i f; have f := Bool.eq_false_iff.2 f; exact .leave ht hv (fun x => c ⟨x, f⟩) f
      · cases h
  · cases h; split
    · rename_i c; subst c; exact .doneE ht
    · rename_i c; exact .done ht c
  · cases h

/-- The other step, where there is one that only cancelling allows. -/
def notices (r : Rules) (σ : St) (t o : Nat) (e : Name → Nat × Bool) : Ctl → List Frame → Option St
  | .run .await, k => if sees r σ.nur o k then some (σ.put t ⟨o, e, .out .canc, k⟩) else none
  | .new _, _ =>
      if r.starts = false ∧ seen 9 σ.nur o = true then some { σ with task := upd σ.task t none } else none
  | .out _, .nurs n _ :: k =>
      if (r.waits = false ∨ over σ n = true) ∧ sees r σ.nur o k = true then
        some (σ.put t ⟨o, e, .out .canc, k⟩) else none
  | _, _ => none

theorem notices_ok {r σ t o e c k τ} (ht : σ.task t = some ⟨o, e, c, k⟩) (h : notices r σ t o e c k = some τ) :
    Step r σ τ := by
  unfold notices at h
  split at h
  · split at h <;> cases h; rename_i c; exact .cancel ht (sees_ok c)
  · split at h <;> cases h; rename_i c; exact .dropped c.1 ht ⟨_, c.2⟩
  · split at h <;> cases h; rename_i c
    exact .leaveC ht (fun a => c.1.elim (fun b => by rw [a] at b; cases b) over_ok) (sees_ok c.2)
  · cases h

def turn (r : Rules) (σ : St) (alt : Bool) (t : Nat) : Option St :=
  match σ.task t with
  | none => none
  | some ⟨o, e, c, k⟩ =>
    match (if alt then notices r σ t o e c k else none) with
    | some τ => some τ
    | none => match pures alt c k with
      | some q => some (σ.put t ⟨o, e, q.1, q.2⟩)
      | none => heaps r σ t o e c k

theorem turn_ok {r σ alt t τ} (h : turn r σ alt t = some τ) : Step r σ τ := by
  unfold turn at h
  split at h
  · cases h
  · rename_i o e c k ht
    split at h
    · rename_i h1; cases h; cases alt
      · cases h1
      · exact notices_ok ht h1
    · split at h
      · rename_i q h1; cases h; exact .pure ht (pures_ok h1)
      · exact heaps_ok ht h

def exec (r : Rules) (σ : St) : Act → Option St
  | .go t => turn r σ false t
  | .alt t => turn r σ true t
  | .time n => if (σ.nur n).dl then some (σ.fails n) else none

def execs (r : Rules) : St → List Act → Option St
  | σ, [] => some σ
  | σ, a :: as => (exec r σ a).bind (execs r · as)

theorem execs_ok {r τ} : ∀ {as σ ρ}, Steps r ρ σ → execs r σ as = some τ → Steps r ρ τ := by
  intro as
  induction as with
  | nil => intro σ ρ s h; cases h; exact s
  | cons a as ih =>
    intro σ ρ s h
    simp only [execs, Option.bind_eq_some_iff] at h
    obtain ⟨υ, h1, h2⟩ := h
    refine ih (.tail s ?_) h2
    cases a with
    | go t => exact turn_ok (by simpa only [exec] using h1)
    | alt t => exact turn_ok (by simpa only [exec] using h1)
    | time n =>
      simp only [exec] at h1; split at h1
      · rename_i d; cases h1; exact .timer d
      · cases h1

/-- Every history that is not empty, in the order in which they began. -/
def St.all (σ : St) : List (List Ev) := ((List.range σ.next).map σ.hp).filter (· ≠ [])

/-- Some run of `c` ends the outermost block and leaves these histories, latest event first. -/
def Ends (r : Rules) (c : Cmd) (hs : List (List Ev)) : Prop :=
  ∃ σ, Steps r (init c) σ ∧ σ.task 0 = none ∧ σ.all = hs

theorem ends {r c hs} (as : List Act)
    (h : (execs r (init c) as).map (fun σ => ((σ.task 0).isNone, σ.all)) = some (true, hs)) : Ends r c hs := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨σ, h1, h2, h3⟩ := h
  exact ⟨σ, execs_ok .refl h1, Option.isNone_iff_eq_none.1 h2, h3⟩

/-! An accepted program. `server` could be this in Wave:

    let log = try await open()                        // name 0
    errdefer await close(move log)
    try await nursery n within ms(500) {
        let c = …                                     // name 1
        spawn(n, fn[move c]() {
            defer {
                await nursery m within ms(50) { await goodbye(c) } catch e { }
                close(move c)
            }
            await read(c)
            write(log)
            if … { fail no }
        })
        spawn(n, fn() { await tick(); write(log) })
        await tick()
    }
    close(move log) -/

def goodbye : Cmd := .seq (.rescue (.nursery true true (.seq .await (.use 1))) .skip) (.con 1)
def session : Cmd := .defer false [1] goodbye (.seq .await (.seq (.use 1) (.seq (.use 0) (.ite .skip .fail))))
def ticker : Cmd := .seq .await (.use 0)
def server : Cmd :=
  .seq (.acq 0) (.defer true [0] (.shield (.seq .await (.con 0)))
    (.seq (.nursery true true
      (.seq (.acq 1) (.seq (.spawn 0 [1] [0] session) (.seq (.spawn 0 [] [0] ticker) .await))))
    (.con 0)))

theorem none_kid {rf} : (kid [] rf).none := by
  intro x; simp only [kid]; by_cases h : x ∈ rf <;> simp [h]

theorem goodbye_ok {f m} (h : m 1 = .own) : Ok (.cl :: f) ⟨m, []⟩ goodbye (S.set ⟨m, []⟩ 1 .dead) :=
  .seq (.rescue (t := ⟨m, []⟩)
      (.nursery (t := ⟨m, []⟩) (s' := ⟨m, []⟩) (fun _ => rfl)
        (.seq (.await (.nurs (by simp) (fun _ => S.le_refl _) (.rescue (by simp) .cl) (.rescue (by simp) .cl)))
          (.use (by simp [h])))
        (S.le_refl _) (.rescue (by simp) .cl) (fun _ => S.le_refl _) (fun _ => .rescue (by simp) .cl)
        (fun _ => .err (S.le_refl _)))
      .skip (S.le_refl _) (S.le_refl _))
    (.con ⟨h, by simp⟩)

theorem session_ends : S.none (S.set (kid [1] [0]) 1 .dead) := by
  intro x; simp only [S.set, upd, kid]
  by_cases h : x = 1 <;> by_cases h0 : x = 0 <;> simp [h, h0]

theorem session_ok : Ok [.root true] (kid [1] [0]) session (S.set (kid [1] [0]) 1 .dead) := by
  have out : ∀ h, h = .canc ∨ h = .err → Out [.dfr false [1] goodbye, .root true] h (kid [1] [0]) := by
    intro h c
    refine .run (by rcases c with rfl | rfl <;> simp) (by simp) (goodbye_ok (by simp)) (.root session_ends ?_ ?_ ?_) <;>
      rcases c with rfl | rfl <;> simp
  exact .defer (.seq (.await (out _ (.inl rfl))) (.seq (.use (by simp [kid])) (.seq (.use (by simp [kid]))
    (.ite .skip (.fail (out _ (.inr rfl))) (S.le_refl _) (S.le_refl _))))) (goodbye_ok (by simp))

theorem server_ok : Accepted server := by
  let s1 := (kid [] []).set 0 .own
  let s4 := gave (gave (s1.set 1 .own) 0 [1] [0]) 0 [] [0]
  let t := s4.rel 0
  have free : t.free 0 := by simp [t, s4, s1, S.free, S.rel, gave, S.set, upd, kid]
  have none : (t.set 0 .dead).none := by
    intro x; simp only [t, s4, s1, S.set, S.rel, gave, upd, kid]
    by_cases h : x = 0 <;> by_cases h1 : x = 1 <;> simp [h, h1]
  have out : ∀ h, h = .canc ∨ h = .err → Out [.dfr true [0] (.shield (.seq .await (.con 0))), .root true] h t := by
    intro h c
    refine .run (by rcases c with rfl | rfl <;> simp) (fun _ => ⟨c.symm, by simp [free.1]⟩)
      (.shield (.seq (.await .cl) (.con free))) (.root none ?_ ?_ ?_) <;>
      rcases c with rfl | rfl <;> simp
  refine ⟨_, .seq (.acq (by simp [kid])) (.errdefer (.seq (.nursery (t := t) (s' := t) (fun _ => rfl)
    (.seq (.acq (by simp [kid, S.set, upd])) (.seq
      (.spawn (fl := true) (l := 0) rfl (by simp [S.free, S.set, upd, kid]) (by simp [S.set, upd]) session_ok session_ends)
      (.seq (.spawn (fl := true) (l := 0) rfl (by simp) (by simp [gave, S.set, upd])
          (.seq (.await (.root none_kid (by simp) (by simp) (by simp))) (.use (by simp [kid])))
          none_kid)
        (.await (.nurs (by simp) (fun _ => S.le_refl _) (out _ (.inl rfl)) (out _ (.inl rfl)))))))
    (S.le_refl _) (out _ (.inl rfl)) (fun _ => S.le_refl _) (fun _ => out _ (.inl rfl)) (fun _ => out _ (.inr rfl)))
    (.con free))), none⟩

def gos (t n : Nat) : List Act := List.replicate n (.go t)

/-- All goes well: the ticker runs first, then the session. The `errdefer` of the log is not needed. -/
example : Ends real server [[.con, .use, .use, .acq], [.off, .reg true], [.con, .use, .use, .acq],
    [.fin, .beg, .reg false]] :=
  ends (gos 0 15 ++ gos 6 6 ++ gos 5 27 ++ gos 0 6) rfl
/-- Cancelled from outside while the session reads and before the ticker has begun. The session still
    says goodbye, and the ticker still starts. -/
example : Ends real server [[.con, .use, .acq], [.fin, .beg, .reg true], [.con, .use, .acq],
    [.fin, .beg, .reg false], [.fin, .beg, .reg false]] :=
  ends (gos 0 15 ++ gos 5 3 ++ [.time 0, .alt 0, .alt 5] ++ gos 5 15 ++ gos 6 6 ++ gos 0 11) rfl
/-- The session fails: the ticker and the block are cancelled, and the log is closed. -/
example : Ends real server [[.con, .use, .acq], [.fin, .beg, .reg true], [.con, .use, .use, .acq],
    [.fin, .beg, .reg false], [.fin, .beg, .reg false]] :=
  ends (gos 0 15 ++ gos 5 11 ++ [.alt 5] ++ gos 5 15 ++ gos 6 2 ++ [.alt 6] ++ gos 6 2 ++ [.alt 0] ++ gos 0 11) rfl
/-- The deadline of the server passes, and then that of the goodbye, which is inside the cleanup. -/
example : Ends real server [[.con, .acq], [.fin, .beg, .reg true], [.con, .acq],
    [.fin, .beg, .reg false], [.fin, .beg, .reg false]] :=
  ends (gos 0 15 ++ gos 5 3 ++ [.time 3] ++ gos 6 2 ++ [.alt 6] ++ gos 6 2 ++ [.alt 5] ++ gos 5 6 ++
    [.time 8, .alt 5] ++ gos 5 8 ++ gos 0 12) rfl

/-! ## Each rule is needed

  First three rules of how programs run. Each program is accepted, and goes wrong without the rule. -/

/-- "`defer` may await and is shielded." Without that, the value is lost: it has no `con`. -/
def polite : Cmd := .seq (.acq 0) (.defer false [0] (.seq .await (.con 0)) .await)
theorem polite_ok : Accepted polite := by
  have e : (((kid [] []).set 0 .own).set 0 .dead).none := by
    intro x; simp only [S.set, upd, kid]; by_cases h : x = 0 <;> simp [h]
  have c : ∀ f, Ok (.cl :: f) ((kid [] []).set 0 .own) (.seq .await (.con 0)) (((kid [] []).set 0 .own).set 0 .dead) :=
    fun f => .seq (.await .cl) (.con (by simp [S.free, S.set, upd, kid]))
  exact ⟨_, .seq (.acq (by simp [kid])) (.defer (.await (.run (by simp) (by simp) (c _)
    (.root e (by simp) (by simp) (by simp)))) (c _)), e⟩
example : Ends ⟨false, true, true⟩ polite [[.acq], [.beg, .reg false]] :=
  ends (gos 0 4 ++ [.time 0, .alt 0] ++ gos 0 2 ++ [.alt 0] ++ gos 0 3) rfl

/-- "Every spawned task starts, even under cancellation." Without that, what it took along is lost. -/
def gives : Cmd := .seq (.acq 0) (.nursery false false (.spawn 0 [0] [] (.con 0)))
theorem gives_ok : Accepted gives := by
  have k : (S.set (kid [0] []) 0 .dead).none := by
    intro x; simp only [S.set, upd, kid]; by_cases h : x = 0 <;> simp [h]
  have e : S.none (S.rel 0 (gave ((kid [] []).set 0 .own) 0 [0] [])) := by
    intro x; simp only [S.rel, gave, S.set, upd, kid]; by_cases h : x = 0 <;> simp [h]
  exact ⟨_, .seq (.acq (by simp [kid])) (.nursery (t := kid [] []) (by simp)
    (.spawn (fl := false) (l := 0) rfl (by simp [S.free, S.set, upd, kid]) (by simp) (.con (by simp [S.free, kid])) k)
    (S.le_refl _) (.root e (by simp) (by simp) (by simp)) (by simp) (by simp) (by simp)), e⟩
example : Ends real gives [[.con, .acq]] := ends (gos 0 5 ++ gos 3 3 ++ gos 0 2) rfl
example : Ends ⟨true, false, true⟩ gives [[.acq]] := ends (gos 0 5 ++ [.time 0, .alt 3] ++ gos 0 2) rfl

/-- "Leaving the block waits for the tasks." Without that, a task uses what is consumed. -/
def lends : Cmd :=
  .seq (.acq 0) (.defer true [0] (.con 0) (.seq (.nursery false false (.spawn 0 [] [0] (.use 0))) (.con 0)))
theorem lends_ok : Accepted lends := by
  let t := S.rel 0 (gave ((kid [] []).set 0 .own) 0 [] [0])
  have fr : t.free 0 := by simp [t, S.free, S.rel, gave, S.set, upd, kid]
  have e : (t.set 0 .dead).none := by
    intro x; simp only [t, S.rel, gave, S.set, upd, kid]; by_cases h : x = 0 <;> simp [h]
  exact ⟨_, .seq (.acq (by simp [kid])) (.errdefer (.seq (.nursery (t := t) (s' := t) (by simp)
    (.spawn (fl := false) (l := 0) rfl (by simp) (by simp [S.set, upd]) (.use (by simp [kid])) none_kid)
    (S.le_refl _) (.run (by simp) (fun _ => ⟨.inr rfl, fun x hx => by
        cases List.mem_singleton.1 hx; exact fun h => by cases fr.1.symm.trans h⟩) (.con fr) (.root e (by simp) (by simp) (by simp)))
    (by simp) (by simp) (by simp)) (.con fr))), e⟩
example : Ends ⟨true, true, false⟩ lends [[.use, .con, .acq], [.off, .reg true]] :=
  ends (gos 0 12 ++ gos 4 3) rfl

/-! Now the rules of the checker. Each program is refused, and really goes wrong. -/

/-- A value held across an `await` with no `defer` or `errdefer` is lost when it is cancelled. -/
def bare : Cmd := .seq (.acq 0) (.seq .await (.con 0))
example : ¬ Accepted bare := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a1 with | acq =>
  cases a with | seq a1 a => cases a1 with | await o =>
  cases o with | root n => exact n 0 (by simp [S.set, upd])
example : Ends real bare [[.acq]] := ends (gos 0 4 ++ [.time 0, .alt 0] ++ gos 0 2) rfl

/-- What a task refers to is held until the nursery ends, here against the block. -/
def early : Cmd := .seq (.acq 0) (.nursery false false (.seq (.spawn 0 [] [0] (.use 0)) (.con 0)))
example : ¬ Accepted early := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a with | nursery _ b =>
  cases b with | seq b1 b => cases b1 with | spawn =>
  cases b with | con f => exact f.2 _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
example : Ends real early [[.use, .con, .acq]] := ends (gos 0 8 ++ gos 3 3 ++ gos 0 2) rfl

/-- And against its `defer`s, which run before the wait. -/
def earlyDefer : Cmd :=
  .seq (.acq 0) (.nursery false false (.defer false [0] (.con 0) (.spawn 0 [] [0] (.use 0))))
example : ¬ Accepted earlyDefer := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a with | nursery _ b =>
  cases b with | defer b1 b => cases b1 with | spawn =>
  cases b with | con f => exact f.2 _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
example : Ends real earlyDefer [[.use, .con, .acq], [.fin, .beg, .reg false]] :=
  ends (gos 0 9 ++ gos 4 3 ++ gos 0 2) rfl

/-- Cleanup is shielded only from outside: a nursery in it is cancelled by its own deadline. -/
def inner : Cmd := .shield (.rescue (.nursery true true (.seq (.acq 0) (.seq .await (.con 0)))) .skip)
example : ¬ Accepted inner := by
  rintro ⟨s, a, n⟩
  cases a with | shield a => cases a with | rescue a a2 _ l2 =>
  cases a with | nursery _ b _ _ _ _ er =>
  cases a2
  cases b with | seq b1 b => cases b1 with | acq =>
  cases b with | seq b1 b => cases b1 with | await o =>
  cases o with | nurs _ l _ _ =>
  cases er rfl with
  | rescue h => exact h rfl
  | err l1 => exact n 0 (by rw [← l2.1, ← l1.1, ← (l rfl).1]; simp [S.rel, S.set, upd])
example : Ends real inner [[.fin, .beg, .reg false], [.acq]] :=
  ends (gos 0 7 ++ [.time 2, .alt 0] ++ gos 0 6) rfl

/-- A task that fails ends the nursery in failure, and the value that was to be closed after it is lost. -/
def late : Cmd := .seq (.acq 0) (.seq (.nursery true false (.spawn 0 [] [] .fail)) (.con 0))
example : ¬ Accepted late := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a1 with | acq =>
  cases a with | seq a1 a => cases a1 with | nursery _ b _ d =>
  cases b with | spawn => cases d with | root n => exact n 0 (by simp [S.rel, gave, S.set, upd])
example : Ends real late [[.acq]] := ends (gos 0 6 ++ gos 3 3 ++ gos 0 3) rfl

/-- "A value named in a `defer` cannot be moved." -/
def twice : Cmd := .seq (.acq 0) (.defer false [0] (.con 0) (.con 0))
example : ¬ Accepted twice := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a with | defer b1 b =>
  cases b1 with | con => cases b with | con f => exact absurd f.1 (by simp [S.set, upd])
example : Ends real twice [[.con, .con, .acq], [.fin, .beg, .reg false]] := ends (gos 0 9) rfl

/-- "A value's state may not change across a loop iteration." -/
def again : Cmd := .seq (.acq 0) (.loop (.con 0))
example : ¬ Accepted again := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a with | loop _ b l =>
  cases b with | con f =>
  have := congrFun l.1 0; rw [f.1] at this; simp [S.set, upd] at this
example : Ends real again [[.con, .con, .acq]] :=
  ends (gos 0 3 ++ [.alt 0] ++ gos 0 2 ++ [.alt 0] ++ gos 0 4) rfl

/-- "A plain value given away on one path is dropped at the end of the other." The program as written, and as it runs. -/
def oneWay : Cmd := .seq (.acq 0) (.ite (.con 0) .skip)
def oneWayRuns : Cmd := .seq (.acq 0) (.ite (.seq (.con 0) (letGo [])) (.seq .skip (letGo [0])))
example : ¬ Accepted oneWay := by
  rintro ⟨s, a, _⟩
  cases a with | seq a1 a => cases a with | ite x y l r =>
  cases a1 with | acq => cases x with | con => cases y with | skip =>
  have := congrFun (l.1.trans r.1.symm) 0; simp [S.set, upd] at this
example : Accepted oneWayRuns := by
  let s := (kid [] []).set 0 .own
  have a : Ok [.root true] s (.con 0) (s.set 0 .dead) := .con ⟨by simp [s, S.set, upd], by simp [s, S.set, kid]⟩
  have m := arms_meet (xs := []) (ys := [0]) a .skip (by simp) (by simp) (by simp)
    (by simp [s, S.free, S.set, upd, kid])
    (by intro x _ h; have : x ≠ 0 := by simpa using h
        simp [S.set, upd, this])
  refine ⟨_, .seq (.acq (by simp [kid])) m.1, fun x => ?_⟩
  show ((s.set 0 .dead).lets []).m x ≠ .own
  rw [m.2 x]; by_cases h : x = 0 <;> simp [h, s, S.set, upd, kid]

#print axioms arms_meet
#print axioms held_stays
#print axioms away_ok
#print axioms always
#print axioms nursery_over
#print axioms exactly_once
#print axioms can_end
end Cancel
