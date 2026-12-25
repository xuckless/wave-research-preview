/-
  Tasks.lean: A FUNCTION ANSWERS FOR THE TASKS THAT IT STARTS.

  Signs.lean shows for one thread that a call does nothing its clauses do not say. Here a function may
  open nurseries, and tasks take turns in any order. The theorem `honest` says of every step that an
  accepted program can take, in every interleaving and stopped at any moment:

  - an effect that happens anywhere under a call of `F`, also in a task of a nursery that `F` holds, in a
    task of that task, in what a `defer` does and in what is done after a cancel, stands in the `needs`
    of `F`, or was done by a function that `F` was given and that its `needs` names;
  - the same for a pause, where the clause has to say `suspend`, or `await f` for a given `f`;
  - a failure that leaves a call of `F`, also one of a task or of a `within`, stands in the `fails` of
    `F`, or came out of a given function that its `fails` names.

  `never_stuck` adds that such a program can always go on until it ends. So no value is used as one of
  another type, and no task is started where there is no nursery for it.

  The state is a tree: a nursery holds what is left of its block and its tasks. So no task can outlive its
  nursery here, which Cancel.lean proves for a pool of tasks. Any part of the tree may take the next
  step. Variables are shared between tasks, so what one reads depends on the order.

  The rules know nothing about the order of steps. So more may happen here than in Wave: every pause may
  notice a cancel, also a shielded one and one where nobody has failed, a `within` may end at any time,
  and any side of an `if` may be taken. What holds for all these runs holds for those of Wave.

  In the core: functions as values and as parameters, with and without `needs` in their type; closures;
  variables that tasks change; nested nurseries, and `spawn` into an outer one; `within`; `catch`;
  `return` from the block of a nursery; `defer` and `errdefer`, with nurseries inside.

  Left out, but in Signs.lean: type parameters, interfaces, `dyn`, boxes, errors that carry a value, `mut` parameters.
  Left out of both: channels, locks, `par for`, a nursery with a fixed number of slots, isolates, traps, contracts,
  loops, linear values and holds, and when a call that waits needs `alloc`. That a `defer` runs exactly once and that
  cleanup is shielded is in Cancel.lean.

  Written in another way: every function has two parameters, and a closure or a function value has none.
  Failures pass on by themselves, a missing `await` is no error, and a condition is not looked at.

  `tools/core.py --tasks` has random programs judged by `accepted {}` and by `wave check`. The checker refuses more:
  an `fnptr` where another is wanted that does less; a pattern for an error that cannot come, and a
  `catch` where nothing can fail; what the rules on holds refuse; and any function that does something, for
  a parameter that no clause names. Nothing is known that only the core refuses.
-/
namespace Tasks

/-! ## Clauses and types -/

/-- An effect in `needs`, or an error in `fails`. -/
abbrev Atom := Nat
/-- The effect `suspend`. -/
def pause : Atom := 0
/-- The error of a `within`. -/
def timedOut : Atom := 0

/-- What stands in a clause. -/
inductive Item where
  | one (a : Atom)
  | par (i : Nat) (w : Bool)               -- `f`, or `await f`: the `i`th parameter. In `fails` it is always `w`
  | use (u i : Nat) (w : Bool)             -- the same once the function runs, in the call with the number `u`
deriving DecidableEq

inductive Ty where
  | int
  | fn (r : Ty) (ns fs : List Item)        -- `fn() -> r fails fs needs ns`
  | cell (t : Ty)                          -- a variable that can change
  | never
deriving DecidableEq

/-! ## Programs -/

inductive E where
  | num | name (g : Nat) | clos (r : Ty) (b : E)
  | var (x : Nat)                          -- 0 is the variable declared last
  | act (a : Atom)                         -- something with this effect; `act pause` waits
  | bind (t : Option Ty) (e b : E)         -- `let x: t = e`, then `b`
  | new (t : Option Ty) (e b : E)          -- `var x: t = e`, then `b`
  | get (x : E) | set (x e : E)
  | ite (a b : E)                          -- either of them
  | call (g : Nat) (a b : E)
  | app (f : E)                            -- calls a function value
  | fail (n : Atom) (os : List (Nat × Nat))   -- `os`: the given functions that it came out of, none in a program
  | ret (e : E)
  | catch (e : E) (n : Atom) (a b : E)     -- `e catch x { match x { n => a, _ => b } }`
  | defer (err : Bool) (c b : E)           -- `defer c`, or `errdefer c`, then `b`
  | nurs (dl : Bool) (b : E)               -- `await nursery n { b }`, with `within` if `dl`
  | spawn (j : Nat) (c : E)                -- into the `j`th nursery from inside
  -- What only a run makes.
  | loc (l : Nat)
  | given (u i : Nat) (v : E)              -- the `i`th argument of the call `u`
  | canc                                   -- the end of what is called off
  | body (r : Ty) (e : E)                  -- a closure that runs
  | run (u g : Nat) (e : E)                -- the call `u`, of the function `g`
  | arg (u i : Nat) (e : E)                -- a call of `given u i`
  | then_ (c h : E)                        -- a `defer` that runs, before the end `h`
  | pool (dl : Bool) (w : Option (Atom × List (Nat × Nat))) (b ts : E)   -- `w`: the first failure
  | also (t ts : E)                        -- a task, and the others
deriving DecidableEq

/-- A parameter. `open_`: its type says no `needs`. -/
structure Param where
  ty : Ty := .int
  open_ : Bool := false
deriving DecidableEq
structure Fn where
  p : Param := {}
  q : Param := {}
  ret : Ty := .int
  fails : List Item := []
  needs : List Item := []
  body : E
deriving DecidableEq
abbrev Prog := List Fn

/-! ## Running -/

namespace E
def val : E → Bool
  | .num | .name _ | .clos _ _ | .loc _ | .given _ _ _ => true
  | _ => false
/-- A call has only variables and values as arguments. -/
def simple : E → Bool
  | .var _ => true | e => e.val
/-- The tasks of a nursery. -/
def crew : E → Bool
  | .num => true | .also _ ts => ts.crew | _ => false
def failed : E → Bool
  | .fail _ _ => true | _ => false
/-- An end without a value, which goes on outwards. -/
def exit : E → Bool
  | .fail _ _ | .canc => true | .ret v => v.val | _ => false
/-- Puts `v`, which names no variable, for the variable `k`. -/
def subst : E → Nat → E → E
  | .var x, k, v => if x < k then .var x else if x = k then v else .var (x - 1)
  | .clos r b, k, v => .clos r (b.subst k v)
  | .bind t e b, k, v => .bind t (e.subst k v) (b.subst (k + 1) v)
  | .new t e b, k, v => .new t (e.subst k v) (b.subst (k + 1) v)
  | .get x, k, v => .get (x.subst k v) | .set x e, k, v => .set (x.subst k v) (e.subst k v)
  | .ite a b, k, v => .ite (a.subst k v) (b.subst k v)
  | .call g a b, k, v => .call g (a.subst k v) (b.subst k v)
  | .app f, k, v => .app (f.subst k v)
  | .ret e, k, v => .ret (e.subst k v)
  | .catch e n a b, k, v => .catch (e.subst k v) n (a.subst k v) (b.subst k v)
  | .defer err c b, k, v => .defer err (c.subst k v) (b.subst k v)
  | .nurs dl b, k, v => .nurs dl (b.subst k v)
  | .spawn j c, k, v => .spawn j (c.subst k v)
  | e, _, _ => e
/-- The argument `v`, marked so that a run shows who gave what is called. -/
def mark (u i : Nat) : E → E
  | .num => .num | v => .given u i v
end E

/-- What is running around a step, the outermost first. -/
inductive Mark where
  | call (u g : Nat) | arg (u i : Nat)
deriving DecidableEq

inductive Lab where
  | quiet
  | eff (a : Atom) (ms : List Mark)        -- the effect `a`, under these calls
  | left (u g : Nat) (n : Atom) (os : List (Nat × Nat))   -- the error `n` left the call `u` of `g`
  | spawn (j : Nat) (c : E)                -- on its way to its nursery
  | lost (n : Atom) (os : List (Nat × Nat))   -- a task failed
deriving DecidableEq

namespace Lab
/-- Seen from outside the call. -/
def under (m : Mark) : Lab → Lab
  | .eff a ms => .eff a (m :: ms) | l => l
/-- It has nothing to do with a nursery outside. -/
def inside : Lab → Bool
  | .spawn _ _ | .lost _ _ => false | _ => true
end Lab

/-- The variables, and how many calls there were. -/
structure St where
  h : List E := []
  c : Nat := 0
deriving DecidableEq

inductive Step (P : Prog) : St → E → Lab → St → E → Prop where
  | act {s a} : Step P s (.act a) (.eff a []) s .num
  | off {s} : Step P s (.act pause) .quiet s .canc
  | bind {s e l s' e' t b} : Step P s e l s' e' → Step P s (.bind t e b) l s' (.bind t e' b)
  | bindV {s v t b} : v.val = true → Step P s (.bind t v b) .quiet s (b.subst 0 v)
  | bindX {s e t b} : e.exit = true → Step P s (.bind t e b) .quiet s e
  | new {s e l s' e' t b} : Step P s e l s' e' → Step P s (.new t e b) l s' (.new t e' b)
  | newV {s v t b} : v.val = true → Step P s (.new t v b) .quiet { s with h := s.h ++ [v] } (b.subst 0 (.loc s.h.length))
  | newX {s e t b} : e.exit = true → Step P s (.new t e b) .quiet s e
  | get {s l v} : s.h[l]? = some v → Step P s (.get (.loc l)) .quiet s v
  | set {s l v} : v.val = true → l < s.h.length → Step P s (.set (.loc l) v) .quiet { s with h := s.h.set l v } .num
  | iteL {s a b} : Step P s (.ite a b) .quiet s a
  | iteR {s a b} : Step P s (.ite a b) .quiet s b
  | call {s g a b G} : P[g]? = some G → a.val = true → b.val = true →
      Step P s (.call g a b) .quiet { s with c := s.c + 1 } (.run s.c g ((G.body.subst 0 (a.mark s.c 0)).subst 0 (b.mark s.c 1)))
  | appN {s g} : Step P s (.app (.name g)) .quiet s (.call g .num .num)
  | appC {s r b} : Step P s (.app (.clos r b)) .quiet s (.body r b)
  | appG {s u i v} : Step P s (.app (.given u i v)) .quiet s (.arg u i (.app v))
  | body {s e l s' e' r} : Step P s e l s' e' → l.inside = true → Step P s (.body r e) l s' (.body r e')
  | bodyV {s v r} : v.val = true → Step P s (.body r v) .quiet s v
  | bodyR {s v r} : v.val = true → Step P s (.body r (.ret v)) .quiet s v
  | bodyF {s r n os} : Step P s (.body r (.fail n os)) .quiet s (.fail n os)
  | bodyO {s r} : Step P s (.body r .canc) .quiet s .canc
  | run {s e l s' e' u g} : Step P s e l s' e' → l.inside = true → Step P s (.run u g e) (l.under (.call u g)) s' (.run u g e')
  | runV {s v u g} : v.val = true → Step P s (.run u g v) .quiet s v
  | runR {s v u g} : v.val = true → Step P s (.run u g (.ret v)) .quiet s v
  | runF {s u g n os} : Step P s (.run u g (.fail n os)) (.left u g n os) s (.fail n os)
  | runO {s u g} : Step P s (.run u g .canc) .quiet s .canc
  | arg {s e l s' e' u i} : Step P s e l s' e' → l.inside = true → Step P s (.arg u i e) (l.under (.arg u i)) s' (.arg u i e')
  | argV {s v u i} : v.val = true → Step P s (.arg u i v) .quiet s v
  | argF {s u i n os} : Step P s (.arg u i (.fail n os)) .quiet s (.fail n ((u, i) :: os))
  | argO {s u i} : Step P s (.arg u i .canc) .quiet s .canc
  | catch {s e l s' e' n a b} : Step P s e l s' e' → Step P s (.catch e n a b) l s' (.catch e' n a b)
  | catchV {s v n a b} : v.val = true → Step P s (.catch v n a b) .quiet s v
  | catchF {s m os n a b} : Step P s (.catch (.fail m os) n a b) .quiet s (if m = n then a else b)
  | catchX {s e n a b} : e.exit = true → e.failed = false → Step P s (.catch e n a b) .quiet s e
  | defer {s e l s' e' err c} : Step P s e l s' e' → Step P s (.defer err c e) l s' (.defer err c e')
  /-- On every exit, or with `errdefer` on a failure and a cancel. -/
  | deferE {s err c e} : (e.val || e.exit) = true → (!err || e.failed || e == .canc) = true → Step P s (.defer err c e) .quiet s (.then_ c e)
  | deferN {s c e} : (e.val || e.exit) = true → (e.failed || e == .canc) = false → Step P s (.defer true c e) .quiet s e
  | then_ {s c l s' c' h} : Step P s c l s' c' → l.inside = true → Step P s (.then_ c h) l s' (.then_ c' h)
  | thenE {s c h} : (c.val || c == .canc) = true → Step P s (.then_ c h) .quiet s h
  /-- Whoever holds a nursery waits for it. -/
  | nurs {s dl b} : Step P s (.nurs dl b) (.eff pause []) s (.pool dl none b .num)
  | spawn {s j c} : Step P s (.spawn j c) (.spawn j c) s .num
  | poolB {s b l s' b' dl w ts} : Step P s b l s' b' → l.inside = true → Step P s (.pool dl w b ts) l s' (.pool dl w b' ts)
  | poolS {s b c s' b' dl w ts} : Step P s b (.spawn 0 c) s' b' → Step P s (.pool dl w b ts) .quiet s' (.pool dl w b' (.also c ts))
  | poolU {s b j c s' b' dl w ts} : Step P s b (.spawn (j + 1) c) s' b' → Step P s (.pool dl w b ts) (.spawn j c) s' (.pool dl w b' ts)
  | poolT {s ts l s' ts' dl w b} : Step P s ts l s' ts' → l.inside = true → Step P s (.pool dl w b ts) l s' (.pool dl w b ts')
  | poolL {s ts n os s' ts' dl w b} : Step P s ts (.lost n os) s' ts' → Step P s (.pool dl w b ts) .quiet s' (.pool dl (w.or (some (n, os))) b ts')
  | poolF {s dl w n os ts} : Step P s (.pool dl w (.fail n os) ts) .quiet s (.pool dl (w.or (some (n, os))) .canc ts)
  | poolW {s w b ts} : Step P s (.pool true w b ts) .quiet s (.pool true (w.or (some (timedOut, []))) b ts)
  /-- The end of the block waits until no task is left. -/
  | poolE {s dl w b} : (b.val || b.exit) = true → b.failed = false →
      Step P s (.pool dl w b .num) .quiet s (match w with | some (n, os) => .fail n os | none => b)
  | also {s t l s' t' ts} : Step P s t l s' t' → l.inside = true → Step P s (.also t ts) l s' (.also t' ts)
  | alsoT {s ts l s' ts' t} : Step P s ts l s' ts' → Step P s (.also t ts) l s' (.also t ts')
  | alsoF {s n os ts} : Step P s (.also (.fail n os) ts) (.lost n os) s ts
  | alsoE {s t ts} : (t.val || t.exit) = true → t.failed = false → Step P s (.also t ts) .quiet s ts

/-- What an accepted program is run from. `main` is the function 0. -/
def start : E := .call 0 .num .num

/-- `Steps P s e s' e'`: any number of steps. -/
inductive Steps (P : Prog) : St → E → St → E → Prop where
  | refl {s e} : Steps P s e s e
  | more {s e l s' e' s'' e''} : Step P s e l s' e' → Steps P s' e' s'' e'' → Steps P s e s'' e''

/-! ## The claim -/

/-- The clause `ns` answers for `a`: it says so, or names a given function of the call `u` under which this was. -/
def Answers (ns : List Item) (u : Nat) (a : Atom) (ms : List Mark) : Prop :=
  .one a ∈ ns ∨ ∃ i w, .par i w ∈ ns ∧ (a = pause → w = true) ∧ .arg u i ∈ ms

/-- Every call around the step answers for it. -/
def Lab.honest (P : Prog) : Lab → Prop
  | .eff a ms => ∀ out u g inn, ms = out ++ .call u g :: inn → ∃ G, P[g]? = some G ∧ Answers G.needs u a inn
  | .left u g n os => ∃ G, P[g]? = some G ∧ Answers G.fails u n (os.map fun o => .arg o.1 o.2)
  | _ => True

/-! ## What the rules mean -/

/-- What every given function does: in the call `u`, its `i`th argument. In terms of whoever gave it. -/
abbrev Given := List (Nat → List Item × List Item)

def Item.waits : Item → Bool
  | .one a => a == pause | .par _ w => w | .use _ _ w => w
/-- A clause of a function, in its call `u`. -/
def Item.at (u : Nat) : Item → Item
  | .par i w => .use u i w | n => n
def Ty.at (u : Nat) : Ty → Ty
  | .fn r ns fs => .fn (r.at u) (ns.map (·.at u)) (fs.map (·.at u)) | .cell t => .cell (t.at u) | .int => .int | .never => .never
/-- It names no parameter, so it means the same everywhere. -/
def Item.known : Item → Bool
  | .one _ => true | _ => false
def Ty.known : Ty → Bool
  | .fn r ns fs => r.known && ns.all (·.known) && fs.all (·.known) | .int => true | .cell _ => false | .never => true
def fewer (a b : List Item) : Bool := a.all b.contains
/-- Whether a `t` can stand where a `u` is wanted. -/
def Ty.le : Ty → Ty → Bool
  | .never, _ => true
  | .int, .int => true
  | .fn r ns fs, .fn r' ns' fs' => r.le r' && fewer ns ns' && fewer fs fs'
  | .cell s, .cell t => s == t
  | _, _ => false

def Fn.par (F : Fn) : Nat → Param
  | 0 => F.p | _ => F.q
/-- How `fails` names the `i`th parameter, if it does. -/
def named (cl : List Item) (i : Nat) : List Item :=
  if cl.contains (.par i true) then [.par i true] else if cl.contains (.par i false) then [.par i false] else []
/-- Whether a function given as the `i`th parameter may wait. If no clause names it, the body cannot call it, and it may do anything. -/
def Fn.wait (F : Fn) (i : Nat) : Bool := F.needs.contains (.par i true) || !F.needs.contains (.par i false)
/-- What the body of `F` knows of its `i`th parameter. -/
def Fn.inside (F : Fn) (i : Nat) : Ty :=
  match (F.par i).ty with
  | .fn r ns fs => .fn r (if (F.par i).open_ then [.par i (F.wait i)] else ns) (named F.fails i ++ fs)
  | t => t
/-- A function that is used as a value: nothing in its clauses depends on who calls it. -/
def Fn.plain (F : Fn) : Bool := F.p.ty == .int && F.q.ty == .int && F.needs.all (·.known) && F.fails.all (·.known)

/-- What a value of the type does, and how it fails. -/
def Ty.does : Ty → List Item × List Item
  | .fn _ ns fs => (ns, fs) | _ => ([], [])
/-- What goes through the marked argument `i` of the call `u` is allowed, by itself or as what that argument does. -/
def Through (N : Item → Prop) (u i : Nat) (ns : List Item) : Prop :=
  ∀ n ∈ ns, N n ∨ ∃ w, N (.use u i w) ∧ (n.waits = true → w = true)
/-- Whether a function that does `ns` may be given as the argument `i`, where `own` stands in the type and `cl` in the clause. -/
def Fits (cl own : List Item) (i : Nat) (ns : List Item) : Prop :=
  ∀ n ∈ ns, n ∈ own ∨ ∃ w, .par i w ∈ cl ∧ (n.waits = true → w = true)
/-- An argument of type `t` for the `i`th parameter. -/
def Fn.Takes (F : Fn) (i : Nat) (t : Ty) : Prop :=
  match (F.par i).ty, t with
  | .int, .int => True
  | .fn r ns fs, .fn r' ns' fs' => r'.le r = true ∧ (∀ n ∈ ns', if (F.par i).open_ then n.waits = true → F.wait i = true else n ∈ ns) ∧ Fits F.fails fs i fs'
  | _, _ => False
/-- What a clause stands for, where the arguments do `g`. -/
def Allowed (N : Item → Prop) (g : Nat → List Item) (cl : List Item) : Prop :=
  ∀ n ∈ cl, match n with | .one a => N (.one a) | .par i _ => ∀ m ∈ g i, N m | .use _ _ _ => False

/-- The clause allows `a`, by itself or since a marked argument did it. -/
def Why (N : Item → Prop) (a : Atom) (ms : List Mark) : Prop :=
  N (.one a) ∨ ∃ u i w, N (.use u i w) ∧ (a = pause → w = true) ∧ .arg u i ∈ ms
/-- And each argument on the way answers for it too, by what `T` says that it does. -/
def Deep (T : Given) (pick : List Item × List Item → List Item) (a : Atom) : List Mark → Prop
  | [] => True
  | .arg u i :: ms => (∃ g, T[u]? = some g ∧ Why (· ∈ pick (g i)) a ms) ∧ Deep T pick a ms
  | .call _ _ :: ms => Deep T pick a ms
def args (os : List (Nat × Nat)) : List Mark := os.map fun o => .arg o.1 o.2

/-- `e` gives a `t`, needs what `N` allows and fails with what `F` allows. `D` says what a task may fail with in each open
nursery, the inner one first, and `R` is what a `return` gives; the tasks of a nursery have none. `S` has the types of the variables that can change. -/
inductive Has (P : Prog) (S : List Ty) (T : Given) :
    List Ty → (Item → Prop) → (Item → Prop) → List (Item → Prop) → Option Ty → E → Ty → Prop where
  | num {G N F D R t} : Ty.le .int t = true → Has P S T G N F D R .num t
  | var {G N F D R x s t} : G[x]? = some s → s.le t = true → Has P S T G N F D R (.var x) t
  | loc {G N F D R l s t} : S[l]? = some s → Ty.le (.cell s) t = true → Has P S T G N F D R (.loc l) t
  | name {G N F D R g H t} : P[g]? = some H → H.plain = true → Ty.le (.fn H.ret H.needs H.fails) t = true → Has P S T G N F D R (.name g) t
  | clos {G N F D R q r b ns fs t} : Has P S T G (· ∈ ns) (· ∈ fs) [] (some r) b r → Ty.le (.fn r ns fs) t = true → Has P S T G N F D R (.clos q b) t
  | given {G N F D R u i v g r r' ns fs} : T[u]? = some g → v.val = true → Has P S T [] (fun _ => False) (fun _ => False) [] none v (.fn r (g i).1 (g i).2) →
      r.le r' = true → Through (· ∈ ns) u i (g i).1 → Through (· ∈ fs) u i (g i).2 → Has P S T G N F D R (.given u i v) (.fn r' ns fs)
  | act {G N F D R a t} : N (.one a) → Ty.le .int t = true → Has P S T G N F D R (.act a) t
  | bind {G N F D R o e s b t} : Has P S T G N F D R e s → Has P S T (s :: G) N F D R b t → Has P S T G N F D R (.bind o e b) t
  | new {G N F D R o e s b t} : Has P S T G N F D R e s → Has P S T (.cell s :: G) N F D R b t → Has P S T G N F D R (.new o e b) t
  | get {G N F D R x s t} : x.simple = true → Has P S T G N F D R x (.cell s) → s.le t = true → Has P S T G N F D R (.get x) t
  | set {G N F D R x e s t} : x.simple = true → e.simple = true → Has P S T G N F D R x (.cell s) → Has P S T G N F D R e s → Ty.le .int t = true → Has P S T G N F D R (.set x e) t
  | ite {G N F D R a b t} : Has P S T G N F D R a t → Has P S T G N F D R b t → Has P S T G N F D R (.ite a b) t
  | call {G N F D R g H a b s s' t} : P[g]? = some H → a.simple = true → b.simple = true → Has P S T G N F D R a s → Has P S T G N F D R b s' → H.Takes 0 s → H.Takes 1 s' →
      Allowed N (fun i => (if i = 0 then s else s').does.1) H.needs → Allowed F (fun i => (if i = 0 then s else s').does.2) H.fails →
      H.ret.le t = true → Has P S T G N F D R (.call g a b) t
  | app {G N F D R f r ns fs t} : f.simple = true → Has P S T G N F D R f (.fn r ns fs) → (∀ n ∈ ns, N n) → (∀ n ∈ fs, F n) → r.le t = true → Has P S T G N F D R (.app f) t
  | fail {G N F D R n os t} : Why F n (args os) → Deep T (·.2) n (args os) → Has P S T G N F D R (.fail n os) t
  | ret {G N F D R e t} : e.simple = true → Has P S T G N F D (some R) e R → Has P S T G N F D (some R) (.ret e) t
  | canc {G N F D R t} : Has P S T G N F D R .canc t
  | catch {G N F F' D R e n a b t} : Has P S T G N F' D (some R) e t → Has P S T G N F D (some R) a t → Has P S T G N F D (some R) b t → Has P S T G N F D (some R) (.catch e n a b) t
  | defer {G N F D R err c s b t} : Has P S T G N (fun _ => False) [] (some .never) c s → Has P S T G N F D R b t → Has P S T G N F D R (.defer err c b) t
  | nurs {G N F F' D R dl b t} : N (.one pause) → (∀ n, F' n → F n) → (dl = true → F' (.one timedOut)) → Has P S T G N F' (F' :: D) (some R) b t →
      Has P S T G N F D (some R) (.nurs dl b) t
  | spawn {G N F F' D R j c R' s t} : D[j]? = some F' → Has P S T G N F' [] (some R') c s → Ty.le .int t = true → Has P S T G N F D R (.spawn j c) t
  | body {G N F D R q r e t} : Has P S T [] N F [] (some r) e r → r.le t = true → Has P S T G N F D R (.body q e) t
  | run {G N F D R u g H f e t} : P[g]? = some H → T[u]? = some f → Has P S T [] (· ∈ H.needs.map (·.at u)) (· ∈ H.fails.map (·.at u)) [] (some H.ret) e H.ret →
      Allowed N (fun i => (f i).1) H.needs → Allowed F (fun i => (f i).2) H.fails → H.ret.le t = true → Has P S T G N F D R (.run u g e) t
  | arg {G N F D R u i g e t} : T[u]? = some g → Has P S T [] (· ∈ (g i).1) (· ∈ (g i).2) [] (some .never) e t →
      Through N u i (g i).1 → Through F u i (g i).2 → Has P S T G N F D R (.arg u i e) t
  | then_ {G N F D R c s h t} : Has P S T [] N (fun _ => False) [] (some .never) c s → (h.val || h.exit) = true → Has P S T [] N F D R h t → Has P S T G N F D R (.then_ c h) t
  | pool {G N F F' D R dl w b ts s t} : N (.one pause) → (∀ n, F' n → F n) → (dl = true → F' (.one timedOut)) →
      (∀ n os, w = some (n, os) → Why F' n (args os) ∧ Deep T (·.2) n (args os)) →
      Has P S T [] N F' (F' :: D) (some R) b t → ts.crew = true → Has P S T [] N F' [] none ts s → Has P S T G N F D (some R) (.pool dl w b ts) t
  | also {G N F D R' t ts s s'} : ts.crew = true → Has P S T [] N F [] (some R') t s → Has P S T [] N F D none ts s' → Has P S T G N F D none (.also t ts) s'

/-- What the theorem takes for granted of a function. `Fn.ok` below computes it. -/
structure Fn.Good (P : Prog) (H : Fn) : Prop where
  ret : H.ret.known = true
  p : H.p.ty.known = true
  q : H.q.ty.known = true
  body : Has P [] [] [H.inside 0, H.inside 1] (· ∈ H.needs) (· ∈ H.fails) [] (some H.ret) H.body H.ret

/-! ## Lemmas on types and clauses -/

theorem fewer_iff {a b : List Item} : fewer a b = true ↔ ∀ n ∈ a, n ∈ b := by simp [fewer, List.all_eq_true]
theorem Ty.le_refl : ∀ t : Ty, t.le t = true
  | .int => rfl | .never => rfl | .cell _ => by simp [Ty.le]
  | .fn r _ _ => by simp [Ty.le, r.le_refl, fewer_iff]
theorem Ty.le_trans : ∀ {a b c : Ty}, a.le b = true → b.le c = true → a.le c = true
  | .never, _, _, _, _ => by simp [Ty.le]
  | .int, b, c, h, k => by cases b <;> cases c <;> simp_all [Ty.le]
  | .cell _, b, c, h, k => by cases b <;> cases c <;> simp_all [Ty.le]
  | .fn r ns fs, b, c, h, k => by
    cases b <;> cases c <;> simp_all [Ty.le, fewer_iff]
    exact Ty.le_trans h.1.1 k.1.1
theorem Item.at_known {n : Item} (h : n.known = true) (u : Nat) : n.at u = n := by cases n <;> simp_all [Item.known, Item.at]
theorem Item.at_waits (n : Item) (u : Nat) : (n.at u).waits = n.waits := by cases n <;> rfl
theorem map_known {ns : List Item} (h : ∀ n ∈ ns, n.known = true) (u : Nat) : ns.map (·.at u) = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp_all [Item.at_known]
theorem Ty.at_known : ∀ {t : Ty}, t.known = true → ∀ u, t.at u = t
  | .int, _, _ => rfl | .never, _, _ => rfl | .cell _, h, _ => by simp [Ty.known] at h
  | .fn r ns fs, h, u => by
    simp [Ty.known, List.all_eq_true] at h
    simp [Ty.at, Ty.at_known h.1.1, map_known h.1.2, map_known h.2]
theorem Ty.at_le (u : Nat) : ∀ {a b : Ty}, a.le b = true → (a.at u).le (b.at u) = true
  | .never, _, _ => rfl
  | .int, b, h => by cases b <;> simp_all [Ty.le, Ty.at]
  | .cell _, b, h => by cases b <;> simp_all [Ty.le, Ty.at]
  | .fn r ns fs, b, h => by
    cases b <;> simp_all [Ty.le, Ty.at, fewer_iff]
    refine ⟨⟨Ty.at_le u h.1.1, ?_⟩, ?_⟩
    · intro n hn; exact ⟨n, h.1.2 n hn, rfl⟩
    · intro n hn; exact ⟨n, h.2 n hn, rfl⟩

theorem Why.mono {N N' : Item → Prop} (h : ∀ n, N n → N' n) {a ms} : Why N a ms → Why N' a ms
  | .inl k => .inl (h _ k) | .inr ⟨u, i, w, k, r⟩ => .inr ⟨u, i, w, h _ k, r⟩
theorem Deep.more {T T' : Given} {pick a} : ∀ {ms}, Deep T pick a ms → Deep (T ++ T') pick a ms
  | [], _ => trivial
  | .arg u i :: ms, ⟨⟨g, k, w⟩, d⟩ => ⟨⟨g, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1]; exact k, w⟩, d.more⟩
  | .call _ _ :: ms, d => Deep.more (ms := ms) d
theorem get_more {α} {l l' : List α} {i : Nat} {x} (h : l[i]? = some x) : (l ++ l')[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem Allowed.mono {N N' : Item → Prop} (h : ∀ n, N n → N' n) {g cl} (a : Allowed N g cl) : Allowed N' g cl := fun n hn => by
  have := a n hn
  cases n <;> simp_all
theorem Through.mono {N N' : Item → Prop} (h : ∀ n, N n → N' n) {u i ns} (a : Through N u i ns) : Through N' u i ns := fun n hn =>
  (a n hn).imp (h n) fun ⟨w, k, r⟩ => ⟨w, h _ k, r⟩

/-- What tasks may fail with, in more nurseries or with more. -/
def Wider (D D' : List (Item → Prop)) : Prop := ∀ (j : Nat) (F : Item → Prop), D[j]? = some F → ∃ F', D'[j]? = some F' ∧ ∀ n, F n → F' n
theorem Wider.refl {D} : Wider D D := fun _ F h => ⟨F, h, fun _ h => h⟩
theorem Wider.nil {D} : Wider [] D := fun _ _ h => by simp at h
theorem Wider.cons {D D'} {F F' : Item → Prop} (h : ∀ n, F n → F' n) (w : Wider D D') : Wider (F :: D) (F' :: D')
  | 0, _, e => by simp at e; exact ⟨F', by simp, e ▸ h⟩
  | j + 1, G, e => by simpa using w j G (by simpa using e)

variable {P : Prog} {S : List Ty} {T : Given}

/-- What is right stays right with more variables, more calls, and where more is allowed. -/
theorem Has.more {S' T'} {G G' N N' F F' D D' R e t t'} (H : Has P S T G N F D R e t) (hN : ∀ n, N n → N' n) (hF : ∀ n, F n → F' n)
    (hD : Wider D D') (ht : t.le t' = true) : Has P (S ++ S') (T ++ T') (G ++ G') N' F' D' R e t' := by
  induction H generalizing G' N' F' D' t' with
  | num h => exact .num (Ty.le_trans h ht)
  | var h k => exact .var (get_more h) (Ty.le_trans k ht)
  | loc h k => exact .loc (get_more h) (Ty.le_trans k ht)
  | name h p k => exact .name h p (Ty.le_trans k ht)
  | clos _ k ih => exact .clos (ih (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)) (Ty.le_trans k ht)
  | given h v _ k a b ih =>
    cases t' <;> simp only [Ty.le, Bool.and_eq_true, fewer_iff, Bool.false_eq_true] at ht
    exact .given (get_more h) v (ih (G' := []) (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)) (Ty.le_trans k ht.1.1) (a.mono ht.1.2) (b.mono ht.2)
  | act h k => exact .act (hN _ h) (Ty.le_trans k ht)
  | bind _ _ a b => exact .bind (a hN hF hD (Ty.le_refl _)) (b hN hF hD ht)
  | new _ _ a b => exact .new (a hN hF hD (Ty.le_refl _)) (b hN hF hD ht)
  | get q _ k a => exact .get q (a hN hF hD (Ty.le_refl _)) (Ty.le_trans k ht)
  | set q q' _ _ k a b => exact .set q q' (a hN hF hD (Ty.le_refl _)) (b hN hF hD (Ty.le_refl _)) (Ty.le_trans k ht)
  | ite _ _ a b => exact .ite (a hN hF hD ht) (b hN hF hD ht)
  | call h x y _ _ p q m n k a b =>
    exact .call h x y (a hN hF hD (Ty.le_refl _)) (b hN hF hD (Ty.le_refl _)) p q (m.mono hN) (n.mono hF) (Ty.le_trans k ht)
  | app q _ m n k a => exact .app q (a hN hF hD (Ty.le_refl _)) (fun x h => hN _ (m x h)) (fun x h => hF _ (n x h)) (Ty.le_trans k ht)
  | fail w d => exact .fail (w.mono hF) d.more
  | ret q _ a => exact .ret q (a hN hF hD (Ty.le_refl _))
  | canc => exact .canc
  | «catch» _ _ _ a b c => exact .catch (a hN (fun _ h => h) hD ht) (b hN hF hD ht) (c hN hF hD ht)
  | defer _ _ a b => exact .defer (a hN (fun _ h => h) .refl (Ty.le_refl _)) (b hN hF hD ht)
  | nurs p f d _ a => exact .nurs (hN _ p) (fun n h => hF _ (f n h)) d (a hN (fun _ h => h) (hD.cons fun _ h => h) ht)
  | spawn h _ k a =>
    obtain ⟨F2, h2, f2⟩ := hD _ _ h
    exact .spawn h2 (a hN f2 .refl (Ty.le_refl _)) (Ty.le_trans k ht)
  | body _ k a => exact .body (a (G' := []) hN hF .refl (Ty.le_refl _)) (Ty.le_trans k ht)
  | run h k _ m n q a => exact .run h (get_more k) (a (G' := []) (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)) (m.mono hN) (n.mono hF) (Ty.le_trans q ht)
  | arg h _ m n a => exact .arg (get_more h) (a (G' := []) (fun _ h => h) (fun _ h => h) .refl ht) (m.mono hN) (n.mono hF)
  | then_ _ v _ a b => exact .then_ (a (G' := []) hN (fun _ h => h) .refl (Ty.le_refl _)) v (b (G' := []) hN hF hD ht)
  | pool p f d w _ v _ a b =>
    exact .pool (hN _ p) (fun n h => hF _ (f n h)) d (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩)
      (a (G' := []) hN (fun _ h => h) (hD.cons fun _ h => h) ht) v (b (G' := []) hN (fun _ h => h) .refl (Ty.le_refl _))
  | also v _ _ a b => exact .also v (a (G' := []) hN hF .refl (Ty.le_refl _)) (b (G' := []) hN hF hD ht)

theorem Has.wider {N N' F F' D D' R e t t'} {G : List Ty} (H : Has P S T G N F D R e t) (hN : ∀ n, N n → N' n) (hF : ∀ n, F n → F' n)
    (hD : Wider D D') (ht : t.le t' = true) : Has P S T G N' F' D' R e t' := by
  have := H.more (S' := []) (T' := []) (G' := []) hN hF hD ht
  simpa using this

/-- What a value is depends neither on what is allowed nor on what surrounds it. -/
theorem Has.value {G N F D R v t} (h : Has P S T G N F D R v t) (hv : v.val = true) {N' F' D' R'} : Has P S T G N' F' D' R' v t := by
  cases h <;> simp only [E.val, Bool.false_eq_true] at hv
  case num h => exact .num h
  case loc h k => exact .loc h k
  case name h p k => exact .name h p k
  case clos h k => exact .clos h k
  case given a b c d e f => exact .given a b c d e f

/-- The end of a piece of code that is no value. -/
theorem Has.exits {G N F D R e t} (h : Has P S T G N F D R e t) (he : e.exit = true) {t'} : Has P S T G N F D R e t' := by
  cases h <;> simp only [E.exit, Bool.false_eq_true] at he
  case fail d w => exact .fail w d
  case ret q a => exact .ret q a
  case canc => exact .canc

/-- A value for a variable. -/
theorem val_simple {e : E} (h : e.val = true) : e.simple = true := by cases e <;> simp_all [E.simple, E.val]
theorem simple_subst {e v : E} {k} (h : e.simple = true) (hv : v.val = true) : (e.subst k v).simple = true := by
  cases e <;> simp only [E.simple, E.val, Bool.false_eq_true] at h
  case var x =>
    simp only [E.subst]
    split
    · rfl
    · split
      · exact val_simple hv
      · rfl
  all_goals rfl

theorem Has.subst {G1 G2 N F D R e t v s} (H : Has P S T (G1 ++ s :: G2) N F D R e t) (hv : v.val = true)
    (V : ∀ {N F D R}, Has P S T [] N F D R v s) : Has P S T (G1 ++ G2) N F D R (e.subst G1.length v) t := by
  generalize hG : G1 ++ s :: G2 = G at H
  induction H generalizing G1 with
  | num h => exact .num h
  | @var _ _ _ _ _ x s' t h k =>
    subst hG
    simp only [E.subst]
    split
    · rename_i l
      rw [List.getElem?_append_left l] at h
      exact .var (by rw [List.getElem?_append_left l]; exact h) k
    · split
      · rename_i l e
        subst e
        simp at h; subst h
        have := (V (N := fun _ => False) (F := fun _ => False) (D := []) (R := none)).more (S' := []) (T' := []) (G' := G1 ++ G2) (fun _ h => h) (fun _ h => h) .refl k
        simp at this
        exact this.value hv
      · rename_i l e
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        refine .var ?_ k
        rw [List.getElem?_append_right (by omega)] at h
        rw [show y + 1 - G1.length = (y - G1.length) + 1 by omega, List.getElem?_cons_succ] at h
        rw [Nat.add_sub_cancel, List.getElem?_append_right (by omega)]; exact h
  | loc h k => exact .loc h k
  | name h p k => exact .name h p k
  | clos _ k a => exact .clos (a hG) k
  | given a b c d e f _ => exact .given a b c d e f
  | act h k => exact .act h k
  | bind _ _ a b => exact .bind (a hG) (b (G1 := _ :: G1) (by rw [← hG]; rfl))
  | new _ _ a b => exact .new (a hG) (b (G1 := _ :: G1) (by rw [← hG]; rfl))
  | get q _ k a => exact .get (simple_subst q hv) (a hG) k
  | set q q' _ _ k a b => exact .set (simple_subst q hv) (simple_subst q' hv) (a hG) (b hG) k
  | ite _ _ a b => exact .ite (a hG) (b hG)
  | call h x y _ _ p q m n k a b => exact .call h (simple_subst x hv) (simple_subst y hv) (a hG) (b hG) p q m n k
  | app q _ m n k a => exact .app (simple_subst q hv) (a hG) m n k
  | fail w d => exact .fail w d
  | ret q _ a => exact .ret (simple_subst q hv) (a hG)
  | canc => exact .canc
  | «catch» _ _ _ a b c => exact .catch (a hG) (b hG) (c hG)
  | defer _ _ a b => exact .defer (a hG) (b hG)
  | nurs p f d _ a => exact .nurs p f d (a hG)
  | spawn h _ k a => exact .spawn h (a hG) k
  | body h k _ => exact .body h k
  | run a b c d e f _ => exact .run a b c d e f
  | arg a b c d _ => exact .arg a b c d
  | then_ a b c _ _ => exact .then_ a b c
  | pool a b c d e f g _ _ => exact .pool a b c d e f g
  | also v a b _ _ => exact .also v a b

/-- The types that every function writes name no parameter. -/
def Known (P : Prog) : Prop := ∀ (g : Nat) (H : Fn), P[g]? = some H → H.ret.known = true ∧ H.p.ty.known = true ∧ H.q.ty.known = true
theorem Known.par (hP : Known P) {g : Nat} {H : Fn} (h : P[g]? = some H) (i : Nat) : (H.par i).ty.known = true := by
  cases i
  · exact (hP g H h).2.1
  · exact (hP g H h).2.2

theorem Ty.does_at (t : Ty) (u : Nat) : (t.at u).does = (t.does.1.map (·.at u), t.does.2.map (·.at u)) := by cases t <;> rfl
theorem Fits.at {cl own i ns} (h : Fits cl own i ns) (ho : ∀ n ∈ own, n.known = true) (u : Nat) : Fits cl own i (ns.map (·.at u)) := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
  rcases h n hn with k | ⟨w, k, l⟩
  · exact .inl ((n.at_known (ho n k) u).symm ▸ k)
  · exact .inr ⟨w, k, by rwa [Item.at_waits]⟩
theorem Fn.Takes.at {H : Fn} {i t} (h : H.Takes i t) (hk : (H.par i).ty.known = true) (u : Nat) : H.Takes i (t.at u) := by
  simp only [Fn.Takes] at h ⊢
  cases e : (H.par i).ty <;> cases t <;> simp only [e] at h ⊢ <;> try exact h.elim
  case int => trivial
  case fn r ns fs r' ns' fs' =>
    simp only [e, Ty.known, Bool.and_eq_true, List.all_eq_true] at hk
    refine ⟨?_, fun m hm => ?_, h.2.2.at hk.2 u⟩
    · have := Ty.at_le u h.1; rwa [Ty.at_known hk.1.1] at this
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      have := h.2.1 n hn
      split at this <;> rename_i o <;> simp only [o, ite_true, Bool.false_eq_true, ite_false]
      · rwa [Item.at_waits]
      · exact (n.at_known (hk.1.2 n this) u).symm ▸ this
theorem Allowed.at {N N' : Item → Prop} {u : Nat} (h : ∀ n, N n → N' (n.at u)) {g g' : Nat → List Item} {cl} (hg : ∀ i, g' i = (g i).map (·.at u))
    (a : Allowed N g cl) : Allowed N' g' cl := by
  intro n hn
  have := a n hn
  cases n with
  | one a => exact h _ this
  | par i w => intro m hm; rw [hg] at hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm; exact h _ (this k hk)
  | use => exact this
theorem Why.at {N N' : Item → Prop} {u : Nat} (h : ∀ n, N n → N' (n.at u)) {a ms} : Why N a ms → Why N' a ms
  | .inl k => .inl (h _ k) | .inr ⟨v, i, w, k, r⟩ => .inr ⟨v, i, w, h _ k, r⟩
theorem mem_at {ns : List Item} {u : Nat} : ∀ n, n ∈ ns → n.at u ∈ ns.map (·.at u) := fun _ h => List.mem_map_of_mem h

/-- The same code in the call `u`. -/
theorem Has.at (hP : Known P) (u : Nat) {G N F D R e t} (H : Has P [] [] G N F D R e t) {N' F' : Item → Prop} {D' : List (Item → Prop)}
    (hN : ∀ n, N n → N' (n.at u)) (hF : ∀ n, F n → F' (n.at u))
    (hD : ∀ (j : Nat) (F : Item → Prop), D[j]? = some F → ∃ F', D'[j]? = some F' ∧ ∀ n, F n → F' (n.at u)) :
    Has P [] [] (G.map (·.at u)) N' F' D' (R.map (·.at u)) e (t.at u) := by
  have nil : ∀ (j : Nat) (F : Item → Prop), ([] : List (Item → Prop))[j]? = some F → ∃ F', ([] : List (Item → Prop))[j]? = some F' ∧ ∀ n, F n → F' (n.at u) :=
    fun _ _ h => by simp at h
  have cons : ∀ {D D' : List (Item → Prop)}, (∀ (j : Nat) (F : Item → Prop), D[j]? = some F → ∃ F', D'[j]? = some F' ∧ ∀ n, F n → F' (n.at u)) →
      ∀ Q : Item → Prop, ∀ (j : Nat) (F : Item → Prop), (Q :: D)[j]? = some F → ∃ F', ((fun m => ∃ n, Q n ∧ m = n.at u) :: D')[j]? = some F' ∧ ∀ n, F n → F' (n.at u) := by
    intro D D' h Q j F e
    cases j with
    | zero => simp at e; subst e; exact ⟨_, rfl, fun n q => ⟨n, q, rfl⟩⟩
    | succ j => simpa using h j F (by simpa using e)
  induction H generalizing N' F' D' with
  | num h => exact .num (Ty.at_le u h)
  | var h k => exact .var (by simp [h]) (Ty.at_le u k)
  | loc h k => simp at h
  | @name _ _ _ _ _ g H t h p k =>
    refine .name h p ?_
    have := Ty.at_le u k
    simp only [Fn.plain, Bool.and_eq_true, List.all_eq_true] at p
    rwa [Ty.at, Ty.at_known (hP _ _ h).1, map_known p.1.2, map_known p.2] at this
  | clos _ k ih => exact .clos (ih mem_at mem_at nil) (Ty.at_le u k)
  | given h => simp at h
  | act h k => exact .act (hN _ h) (Ty.at_le u k)
  | bind _ _ a b => exact .bind (a hN hF hD) (b hN hF hD)
  | new _ _ a b => exact .new (a hN hF hD) (b hN hF hD)
  | get q _ k a => exact .get q (a hN hF hD) (Ty.at_le u k)
  | set q q' _ _ k a b => exact .set q q' (a hN hF hD) (b hN hF hD) (Ty.at_le u k)
  | ite _ _ a b => exact .ite (a hN hF hD) (b hN hF hD)
  | call h x y _ _ p q m n k a b =>
    refine .call h x y (a hN hF hD) (b hN hF hD) (p.at (hP.par h 0) u) (q.at (hP.par h 1) u) (m.at hN fun i => ?_) (n.at hF fun i => ?_) ?_
    · split <;> rw [Ty.does_at]
    · split <;> rw [Ty.does_at]
    · have := Ty.at_le u k; rwa [Ty.at_known (hP _ _ h).1] at this
  | app q _ m n k a =>
    refine .app q (a hN hF hD) (fun x h => ?_) (fun x h => ?_) (Ty.at_le u k)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hN _ (m y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact hF _ (n y hy)
  | fail w d => exact .fail (w.at hF) d
  | ret q _ a => exact .ret q (a hN hF hD)
  | canc => exact .canc
  | @«catch» _ _ _ Q _ _ _ _ _ _ _ _ _ _ a b c => exact .catch (a (F' := fun m => ∃ n, Q n ∧ m = n.at u) hN (fun n h => ⟨n, h, rfl⟩) hD) (b hN hF hD) (c hN hF hD)
  | defer _ _ a b => exact .defer (a hN (fun _ h => h.elim) nil) (b hN hF hD)
  | nurs p f d _ a =>
    exact .nurs (hN _ p) (fun n ⟨m, h, e⟩ => e ▸ hF _ (f m h)) (fun h => ⟨_, d h, rfl⟩) (a hN (fun n h => ⟨n, h, rfl⟩) (cons hD _))
  | spawn h _ k a =>
    obtain ⟨F2, h2, f2⟩ := hD _ _ h
    exact .spawn h2 (a hN f2 nil) (Ty.at_le u k)
  | body _ k a => exact .body (a hN hF nil) (Ty.at_le u k)
  | run _ h => simp at h
  | arg h => simp at h
  | then_ _ v _ a b => exact .then_ (a hN (fun _ h => h.elim) nil) v (b hN hF hD)
  | pool p f d w _ v _ a b =>
    refine .pool (hN _ p) (fun n ⟨m, h, e⟩ => e ▸ hF _ (f m h)) (fun h => ⟨_, d h, rfl⟩) (fun n os e => ⟨(w n os e).1.at fun n h => ⟨n, h, rfl⟩, (w n os e).2⟩)
      (a hN (fun n h => ⟨n, h, rfl⟩) (cons hD _)) v (b hN (fun n h => ⟨n, h, rfl⟩) nil)
  | also v _ _ a b => exact .also v (a hN hF nil) (b hN hF hD)

/-! ## A step keeps everything right -/

/-- Each variable holds what its type says. -/
structure Heap (P : Prog) (S : List Ty) (T : Given) (h : List E) : Prop where
  len : h.length = S.length
  has : ∀ (l : Nat) v s, h[l]? = some v → S[l]? = some s → v.val = true ∧ Has P S T [] (fun _ => False) (fun _ => False) [] none v s

theorem Heap.more {S' T' h} (hh : Heap P S T h) (e : S' = []) : Heap P (S ++ S') (T ++ T') h := by
  subst e
  refine ⟨by simp [hh.len], fun l v s a b => ?_⟩
  obtain ⟨x, y⟩ := hh.has l v s a (by simpa using b)
  exact ⟨x, by simpa using y.more (S' := []) (T' := T') (G' := []) (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)⟩

/-- What a step may tell those outside, where they allow `N`, `F` and `D`. -/
def Lab.fine (P : Prog) (S : List Ty) (T : Given) (N F : Item → Prop) (D : List (Item → Prop)) (R : Option Ty) : Lab → Prop
  | .quiet => True
  | .eff a ms => Why N a ms ∧ Deep T (·.1) a ms
  | .left _ _ _ _ => True
  | .spawn j c => ∃ F' R t, D[j]? = some F' ∧ Has P S T [] N F' [] (some R) c t
  | .lost n os => R = none ∧ Why F n (args os) ∧ Deep T (·.2) n (args os)

theorem named_through {cl : List Item} {i u w} {n : Item} (h : .par i w ∈ cl) (l : n.waits = true → w = true) :
    ∃ w, .use u i w ∈ (named cl i).map (·.at u) ∧ (n.waits = true → w = true) := by
  simp only [named, List.contains_iff_mem]
  by_cases q : Item.par i true ∈ cl
  · exact ⟨true, by simp [q, Item.at], fun _ => rfl⟩
  · cases w
    · exact ⟨false, by simp [q, h, Item.at], l⟩
    · exact absurd h q

/-- An argument of a call, marked. -/
theorem marked {H : Fn} {G N F D R a s u i g} (h : H.Takes i s) (ha : Has P S T G N F D R a s) (hv : a.val = true) (hc : Has P S T [] N F D R a s)
    (hu : T[u]? = some g) (hg : g i = s.does) (hk : (H.par i).ty.known = true) {N' F' D' R'} :
    Has P S T [] N' F' D' R' (a.mark u i) ((H.inside i).at u) := by
  simp only [Fn.Takes] at h
  cases e : (H.par i).ty <;> cases s <;> simp only [e] at h <;> try exact h.elim
  case int.int =>
    have : a = .num := by cases ha <;> simp_all [E.val, Ty.le]
    subst this
    simp only [Fn.inside, e]; exact .num rfl
  case fn.fn r ns fs r' ns' fs' =>
    have hm : a.mark u i = .given u i a := by cases ha <;> simp_all [E.mark, Ty.le]
    simp only [e, Ty.known, Bool.and_eq_true, List.all_eq_true] at hk
    obtain ⟨hr, hn, hf⟩ := h
    rw [hm]
    simp only [Fn.inside, e, Ty.at, Ty.at_known hk.1.1]
    simp only [Ty.does] at hg
    refine .given hu hv (hg ▸ hc.value hv) hr ?_ ?_ <;> rw [hg] <;> intro n h
    · have k := hn n h
      split at k <;> rename_i o <;> simp only [o, ite_true, Bool.false_eq_true, ite_false]
      · exact .inr ⟨H.wait i, List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, rfl⟩, k⟩
      · exact .inl (List.mem_map.2 ⟨n, k, n.at_known (hk.1.2 n k) u⟩)
    · rcases hf n h with k | ⟨w, k, l⟩
      · exact .inl (List.mem_map.2 ⟨n, List.mem_append_right _ k, n.at_known (hk.2 n k) u⟩)
      · obtain ⟨w, a, b⟩ := named_through (u := u) k l
        exact .inr ⟨w, by rw [List.map_append]; exact List.mem_append_left _ a, b⟩

/-- Every call around an effect answers for it. -/
theorem honest_under {m a ms} (h : (Lab.eff a ms).honest P)
    (hm : ∀ u g, m = .call u g → ∃ G, P[g]? = some G ∧ Answers G.needs u a ms) : (Lab.eff a (m :: ms)).honest P := by
  intro out u g inn e
  cases out with
  | nil => simp at e; obtain ⟨rfl, rfl⟩ := e; exact hm u g rfl
  | cons x out => simp at e; exact h out u g inn e.2

variable {s s' : St} {e e' : E}

theorem Has.later {S' T' G N F D R e t} (h : Has P S T G N F D R e t) : Has P (S ++ S') (T ++ T') G N F D R e t := by
  have := h.more (S' := S') (T' := T') (G' := []) (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)
  simpa using this

/-- What a step leaves behind. -/
def Kept (P : Prog) (S : List Ty) (T : Given) (N F : Item → Prop) (D : List (Item → Prop)) (R : Option Ty) (l : Lab) (s' : St) (e' : E) (t : Ty) : Prop :=
  ∃ S' T', Heap P (S ++ S') (T ++ T') s'.h ∧ (T ++ T').length = s'.c ∧ Has P (S ++ S') (T ++ T') [] N F D R e' t ∧
    l.fine P (S ++ S') (T ++ T') N F D R ∧ l.honest P

/-- Nothing but the code changed. -/
theorem Kept.same {N F D R l e' t} (hh : Heap P S T s.h) (ht : T.length = s.c) (h : Has P S T [] N F D R e' t)
    (f : l.fine P S T N F D R := by trivial) (o : l.honest P := by trivial) : Kept P S T N F D R l s e' t :=
  ⟨[], [], by simpa using hh, by simpa using ht, by simpa using h, by simpa using f, o⟩

/-- The rest around a step stays right, and what it tells goes on outwards. -/
theorem Kept.map {N F D R N2 F2 D2 R2 l l2 e' e2 t t2} (k : Kept P S T N F D R l s' e' t)
    (h : ∀ S' T', Has P (S ++ S') (T ++ T') [] N F D R e' t → l.fine P (S ++ S') (T ++ T') N F D R → l.honest P →
      Has P (S ++ S') (T ++ T') [] N2 F2 D2 R2 e2 t2 ∧ l2.fine P (S ++ S') (T ++ T') N2 F2 D2 R2 ∧ l2.honest P) : Kept P S T N2 F2 D2 R2 l2 s' e2 t2 := by
  obtain ⟨S', T', a, b, c, d, e⟩ := k
  exact ⟨S', T', a, b, h S' T' c d e⟩

theorem fine_inside {N N2 F F2 : Item → Prop} {D D2 : List (Item → Prop)} {l : Lab} (hl : l.inside = true) {R R2 : Option Ty} (h : l.fine P S T N F D R) (hN : ∀ n, N n → N2 n) :
    l.fine P S T N2 F2 D2 R2 := by
  cases l <;> simp_all [Lab.fine, Lab.inside]
  exact h.1.mono hN

theorem fine_caught {N F F2 : Item → Prop} {D : List (Item → Prop)} {r} {l : Lab} (h : l.fine P S T N F D (some r)) :
    l.fine P S T N F2 D (some r) := by
  cases l <;> simp_all [Lab.fine]

theorem why_known {ns : List Item} {u a ms} (h : Why (· ∈ ns.map (·.at u)) a ms) (hs : ∀ n ∈ ns, ∀ v i w, n ≠ .use v i w) : Answers ns u a ms := by
  rcases h with h | ⟨v, i, w, h, p, m⟩
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 h
    cases n <;> simp [Item.at] at e
    exact .inl (e ▸ hn)
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 h
    cases n <;> simp [Item.at] at e
    · obtain ⟨rfl, rfl, rfl⟩ := e; exact .inr ⟨_, _, hn, p, m⟩
    · exact absurd rfl (hs _ hn _ _ _)
theorem Allowed.static {N : Item → Prop} {g cl} (h : Allowed N g cl) : ∀ n ∈ cl, ∀ v i w, n ≠ .use v i w := by
  rintro _ hn v i w rfl; exact h _ hn

/-- Seen from outside the call, the arguments answer for what they did. -/
theorem why_run {pick : List Item × List Item → List Item} {N : Item → Prop} {cl : List Item} {u : Nat} {f a ms}
    (hu : T[u]? = some f) (hN : Allowed N (fun i => pick (f i)) cl) (h : Why (· ∈ cl.map (·.at u)) a ms) (d : Deep T pick a ms) : Why N a ms := by
  rcases why_known h hN.static with k | ⟨i, w, k, p, m⟩
  · exact .inl (hN _ k)
  · have hN := hN _ k
    clear k h
    revert m d
    induction ms with
    | nil => intro _ m; cases m
    | cons x ms ih =>
      intro d m
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨⟨g, hg, k⟩, _⟩ := d
        obtain rfl := Option.some.inj (hu.symm.trans hg)
        rcases k with k | ⟨u', i', w', k, q, m⟩
        · exact .inl (hN _ k)
        · exact .inr ⟨u', i', w', hN _ k, q, List.mem_cons_of_mem _ m⟩
      · have d : Deep T pick a ms := by cases x; exact d; exact d.2
        have tl : ∀ {x : Mark}, Why N a ms → Why N a (x :: ms) := fun h => h.imp id fun ⟨u, i, w, h, p, m⟩ => ⟨u, i, w, h, p, List.mem_cons_of_mem _ m⟩
        exact tl (ih d m)
theorem Why.under {N : Item → Prop} {a ms} {m : Mark} : Why N a ms → Why N a (m :: ms)
  | .inl h => .inl h | .inr ⟨u, i, w, h, p, k⟩ => .inr ⟨u, i, w, h, p, List.mem_cons_of_mem _ k⟩
theorem why_arg {N : Item → Prop} {ns : List Item} {u i a ms} (h : Through N u i ns) (k : Why (· ∈ ns) a ms) : Why N a (.arg u i :: ms) := by
  rcases k with k | ⟨u', i', w', k, q, m⟩
  · rcases h _ k with h | ⟨w, h, l⟩
    · exact .inl h
    · exact .inr ⟨u, i, w, h, fun e => l (by simp [Item.waits, e]), by simp⟩
  · rcases h _ k with h | ⟨w, h, l⟩
    · exact .inr ⟨u', i', w', h, q, List.mem_cons_of_mem _ m⟩
    · exact .inr ⟨u, i, w, h, fun e => l (q e), by simp⟩

/-- The first failure of a nursery is one that it may have. -/
theorem first_ok {F : Item → Prop} {w : Option (Atom × List (Nat × Nat))} {n os n' os'}
    (h : ∀ n os, w = some (n, os) → Why F n (args os) ∧ Deep T (·.2) n (args os)) (k : Why F n (args os) ∧ Deep T (·.2) n (args os))
    (e : w.or (some (n, os)) = some (n', os')) : Why F n' (args os') ∧ Deep T (·.2) n' (args os') := by
  cases w with
  | none => simp at e; obtain ⟨rfl, rfl⟩ := e; exact k
  | some x => simp at e; exact h _ _ (e ▸ rfl)

theorem crew_step {l} (st : Step P s e l s' e') : e.crew = true → e'.crew = true := by
  induction st <;> simp_all [E.crew]

/-- Every step that a right program takes leaves it right, and is honest. -/
theorem step_ok (good : ∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) {l} (st : Step P s e l s' e') : ∀ {S T N F D R t},
    Heap P S T s.h → T.length = s.c → Has P S T [] N F D R e t → Kept P S T N F D R l s' e' t := by
  have hP : Known P := fun g H h => ⟨(good g H h).ret, (good g H h).p, (good g H h).q⟩
  induction st with
  | act => intro S T N F D R t hh ht h; cases h with | act h k => exact .same hh ht (.num k) ⟨.inl h, trivial⟩ (fun out u g inn e => by simp at e)
  | off => intro S T N F D R t hh ht h; exact .same hh ht .canc
  | bind _ ih =>
    intro S T N F D R t hh ht h
    cases h with | bind a b => exact (ih hh ht a).map fun S' T' x y z => ⟨.bind x b.later, y, z⟩
  | bindV hv =>
    intro S T N F D R t hh ht h
    cases h with | bind a b => exact .same hh ht (b.subst (G1 := []) hv (a.value hv))
  | bindX hx => intro S T N F D R t hh ht h; cases h with | bind a b => exact .same hh ht (a.exits hx)
  | new _ ih =>
    intro S T N F D R t hh ht h
    cases h with | new a b => exact (ih hh ht a).map fun S' T' x y z => ⟨.new x b.later, y, z⟩
  | @newV v o b hv =>
    intro S T N F D R t hh ht h
    cases h with | @new _ _ _ _ _ _ _ x _ _ a b =>
    refine ⟨[x], [], ⟨by simp [hh.len], fun l w y p q => ?_⟩, by simpa using ht, ?_, trivial, trivial⟩
    · by_cases e : l < S.length
      · rw [List.getElem?_append_left (by rw [hh.len]; exact e)] at p
        rw [List.getElem?_append_left e] at q
        exact ⟨(hh.has l w y p q).1, (hh.has l w y p q).2.later⟩
      · have := (List.getElem?_eq_some_iff.1 q).1
        simp at this
        obtain rfl : l = S.length := by omega
        simp at q; subst q
        rw [← hh.len] at p; simp at p; subst p
        exact ⟨hv, (a.value hv).later⟩
    · have hl : ∀ {N F D R}, Has P (S ++ [x]) (T ++ []) [] N F D R (.loc s.h.length) (.cell x) := .loc (by simp [hh.len]) (Ty.le_refl _)
      exact (b.later (S' := [x]) (T' := [])).subst (G1 := []) rfl hl
  | newX hx => intro S T N F D R t hh ht h; cases h with | new a b => exact .same hh ht (a.exits hx)
  | get hv =>
    intro S T N F D R t hh ht h
    cases h with | get _ a k => cases a with | loc p q =>
    simp [Ty.le] at q; subst q
    obtain ⟨v, x⟩ := hh.has _ _ _ hv p
    exact .same hh ht ((x.wider (fun _ h => h) (fun _ h => h) .refl k).value v)
  | @set l v hv hl =>
    intro S T N F D R t hh ht h
    cases h with | set _ _ a b k => cases a with | loc p q =>
    simp [Ty.le] at q; subst q
    refine .same (s := { h := _, c := _ }) ⟨by simp [hh.len], fun m w y e f => ?_⟩ ht (.num k)
    by_cases g : m = l
    · subst g
      simp only [List.getElem?_set_self hl, Option.some.injEq] at e
      obtain rfl := Option.some.inj (p.symm.trans f)
      exact e ▸ ⟨hv, b.value hv⟩
    · rw [List.getElem?_set_ne (Ne.symm g)] at e
      exact hh.has m w y e f
  | iteL => intro S T N F D R t hh ht h; cases h with | ite a b => exact .same hh ht a
  | iteR => intro S T N F D R t hh ht h; cases h with | ite a b => exact .same hh ht b
  | @call g a b G hg ha hb =>
    intro S T N F D R t hh ht h
    cases h with | @call _ _ _ _ _ _ _ _ _ x y _ hg' _ _ p' q' p q u v k =>
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    have gd := good _ _ hg
    let f : Nat → List Item × List Item := fun i => (if i = 0 then x else y).does
    have hu : (T ++ [f])[s.c]? = some f := by simp [← ht]
    have B := (gd.body.at hP s.c (N' := (· ∈ G.needs.map (·.at s.c))) (F' := (· ∈ G.fails.map (·.at s.c))) (D' := []) mem_at mem_at
      (fun _ _ h => by simp at h)).more (S' := S) (T' := T ++ [f]) (G' := []) (fun _ h => h) (fun _ h => h) .refl (Ty.le_refl _)
    simp only [List.nil_append, List.append_nil, List.map_cons, List.map_nil, Option.map_some, Ty.at_known gd.ret] at B
    have A : ∀ {N' F' D' R'}, Has P S (T ++ [f]) [] N' F' D' R' (a.mark s.c 0) ((G.inside 0).at s.c) :=
      marked p (by simpa using p'.later (S' := []) (T' := [f])) ha (by simpa using p'.later (S' := []) (T' := [f])) hu rfl gd.p
    have A' : ∀ {N' F' D' R'}, Has P S (T ++ [f]) [] N' F' D' R' (b.mark s.c 1) ((G.inside 1).at s.c) :=
      marked q (by simpa using q'.later (S' := []) (T' := [f])) hb (by simpa using q'.later (S' := []) (T' := [f])) hu rfl gd.q
    have va : (a.mark s.c 0).val = true := by cases a <;> simp_all [E.mark, E.val]
    have vb : (b.mark s.c 1).val = true := by cases b <;> simp_all [E.mark, E.val]
    refine ⟨[], [f], by simpa using hh.more (S' := []) (T' := [f]) rfl, by simp [ht], ?_, trivial, trivial⟩
    simp only [List.append_nil]
    exact .run hg hu ((B.subst (G1 := []) va A).subst (G1 := []) vb A') u v k
  | appN =>
    intro S T N F D R t hh ht h
    cases h with | app _ a m n k => cases a with | @name _ _ _ _ _ _ H _ h p q =>
    simp only [Ty.le, Bool.and_eq_true, fewer_iff] at q
    simp only [Fn.plain, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at p
    have al : ∀ {N : Item → Prop} {g} {cl : List Item}, (∀ n ∈ cl, n.known = true) → (∀ n ∈ cl, N n) → Allowed N g cl := fun a b n hn => by
      have := a n hn; have := b n hn; cases n <;> simp_all [Item.known]
    exact .same hh ht (.call h rfl rfl (.num (Ty.le_refl .int)) (.num (Ty.le_refl .int)) (by simp [Fn.Takes, Fn.par, p.1.1.1]) (by simp [Fn.Takes, Fn.par, p.1.1.2])
      (al p.1.2 fun n h => m n (q.1.2 n h)) (al p.2 fun e h => n e (q.2 e h)) (Ty.le_trans q.1.1 k))
  | appC =>
    intro S T N F D R t hh ht h
    cases h with | app _ a m n k => cases a with | clos b q =>
    simp only [Ty.le, Bool.and_eq_true, fewer_iff] at q
    exact .same hh ht (.body (b.wider (fun x h => m x (q.1.2 x h)) (fun x h => n x (q.2 x h)) .refl (Ty.le_refl _)) (Ty.le_trans q.1.1 k))
  | appG =>
    intro S T N F D R t hh ht h
    cases h with | app _ a m n k => cases a with | given a v b c d e =>
    exact .same hh ht (.arg a (.app (val_simple v) (b.value v) (fun _ h => h) (fun _ h => h) (Ty.le_trans c k)) (d.mono m) (e.mono n))
  | body _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | body a k => exact (ih hh ht a).map fun S' T' x y z => ⟨.body x k, fine_inside hl y fun _ h => h, z⟩
  | bodyV hv => intro S T N F D R t hh ht h; cases h with | body a k => exact .same hh ht ((a.wider (fun _ h => h) (fun _ h => h) .refl k).value hv)
  | bodyR hv =>
    intro S T N F D R t hh ht h
    cases h with | body a k => cases a with | ret _ a => exact .same hh ht ((a.wider (fun _ h => h) (fun _ h => h) .refl k).value hv)
  | bodyF => intro S T N F D R t hh ht h; cases h with | body a k => cases a with | fail w d => exact .same hh ht (.fail w d)
  | bodyO => intro S T N F D R t hh ht h; exact .same hh ht .canc
  | @run _ l _ _ u g _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | run a b c d e k =>
    refine (ih hh ht c).map fun S' T' x y z => ⟨.run a (get_more b) x d e k, ?_, ?_⟩ <;> cases l <;> simp only [Lab.inside, Bool.false_eq_true] at hl <;> try trivial
    · exact ⟨(why_run (pick := (·.1)) (get_more b) d y.1 y.2).under, y.2⟩
    · refine honest_under z fun u' g' e => ?_
      cases e; exact ⟨_, a, why_known y.1 d.static⟩
  | runV hv => intro S T N F D R t hh ht h; cases h with | run a b c d e k => exact .same hh ht ((c.wider (fun _ h => h) (fun _ h => h) .refl k).value hv)
  | runR hv =>
    intro S T N F D R t hh ht h
    cases h with | run a b c d e k => cases c with | ret _ c => exact .same hh ht ((c.wider (fun _ h => h) (fun _ h => h) .refl k).value hv)
  | runF =>
    intro S T N F D R t hh ht h
    cases h with | run a b c d e k => cases c with | fail w x => exact .same hh ht (.fail (why_run (pick := (·.2)) b e w x) x) trivial ⟨_, a, why_known w e.static⟩
  | runO => intro S T N F D R t hh ht h; exact .same hh ht .canc
  | @arg _ l _ _ u i _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | arg a b c d =>
    refine (ih hh ht b).map fun S' T' x y z => ⟨.arg (get_more a) x c d, ?_, ?_⟩ <;> cases l <;> simp only [Lab.inside, Bool.false_eq_true] at hl <;> try trivial
    · exact ⟨why_arg c y.1, ⟨_, get_more a, y.1⟩, y.2⟩
    · exact honest_under z fun u' g' e => by cases e
  | argV hv => intro S T N F D R t hh ht h; cases h with | arg a b c d => exact .same hh ht (b.value hv)
  | argF => intro S T N F D R t hh ht h; cases h with | arg a b c d => cases b with | fail w x => exact .same hh ht (.fail (why_arg d w) ⟨⟨_, a, w⟩, x⟩)
  | argO => intro S T N F D R t hh ht h; exact .same hh ht .canc
  | «catch» _ ih =>
    intro S T N F D R t hh ht h
    cases h with | «catch» a b c =>
    exact (ih hh ht a).map fun S' T' x y z => ⟨.catch x b.later c.later, fine_caught y, z⟩
  | catchV hv => intro S T N F D R t hh ht h; cases h with | «catch» a b c => exact .same hh ht (a.value hv)
  | catchF =>
    intro S T N F D R t hh ht h
    cases h with | «catch» a b c =>
    refine .same hh ht ?_
    split
    · exact b
    · exact c
  | catchX hx hf =>
    intro S T N F D R t hh ht h
    cases h with | «catch» a b c =>
    cases a <;> simp only [E.exit, E.failed, Bool.false_eq_true, reduceCtorEq] at hx hf
    case ret q a => exact .same hh ht (.ret q (a.value hx))
    case canc => exact .same hh ht .canc
  | defer _ ih =>
    intro S T N F D R t hh ht h
    cases h with | defer a b => exact (ih hh ht b).map fun S' T' x y z => ⟨.defer a.later x, y, z⟩
  | deferE hv _ => intro S T N F D R t hh ht h; cases h with | defer a b => exact .same hh ht (.then_ a hv b)
  | deferN hv _ => intro S T N F D R t hh ht h; cases h with | defer a b => exact .same hh ht b
  | then_ _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | then_ a v b => exact (ih hh ht a).map fun S' T' x y z => ⟨.then_ x v b.later, fine_inside hl y fun _ h => h, z⟩
  | thenE _ => intro S T N F D R t hh ht h; cases h with | then_ a v b => exact .same hh ht b
  | nurs =>
    intro S T N F D R t hh ht h
    cases h with | nurs p f d a => exact .same hh ht (.pool p f d (fun _ _ e => by cases e) a rfl (.num (Ty.le_refl _))) ⟨.inl p, trivial⟩ (fun out u g inn e => by simp at e)
  | spawn =>
    intro S T N F D R t hh ht h
    cases h with | spawn a b k => exact .same hh ht (.num k) ⟨_, _, _, a, b⟩
  | poolB _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b =>
    exact (ih hh ht a).map fun S' T' x y z => ⟨.pool p f d (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩) x cr b.later, fine_inside hl y fun _ h => h, z⟩
  | poolS _ ih =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b =>
    refine (ih hh ht a).map fun S' T' x y z => ⟨?_, trivial, trivial⟩
    obtain ⟨F', R', t', e, y⟩ := y
    simp at e; subst e
    exact .pool p f d (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩) x cr (.also cr y b.later)
  | poolU _ ih =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b =>
    refine (ih hh ht a).map fun S' T' x y z => ⟨.pool p f d (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩) x cr b.later, ?_, trivial⟩
    obtain ⟨F', R', t', e, y⟩ := y
    exact ⟨F', R', t', by simpa using e, y⟩
  | poolT st hl ih =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b =>
    exact (ih hh ht b).map fun S' T' x y z => ⟨.pool p f d (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩) a.later (crew_step st cr) x, fine_inside hl y fun _ h => h, z⟩
  | poolL st ih =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b =>
    refine (ih hh ht b).map fun S' T' x y z => ⟨.pool p f d (fun n os e => ?_) a.later (crew_step st cr) x, trivial, trivial⟩
    exact first_ok (fun n os e => ⟨(w n os e).1, (w n os e).2.more⟩) y.2 e
  | poolF =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b => cases a with | fail x y => exact .same hh ht (.pool p f d (fun n os e => first_ok w ⟨x, y⟩ e) .canc cr b)
  | poolW =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d w a cr b => exact .same hh ht (.pool p f d (fun n os e => first_ok w (os := []) ⟨.inl (d rfl), trivial⟩ e) a cr b)
  | @poolE dl w b hv hf =>
    intro S T N F D R t hh ht h
    cases h with | pool p f d x a cr z =>
    refine .same hh ht ?_
    split
    · exact .fail ((x _ _ rfl).1.mono f) (x _ _ rfl).2
    · by_cases v : b.val = true
      · exact a.value v
      · cases a <;> simp_all [E.val, E.exit, E.failed]
        case ret q a => exact .ret q (a.value hv)
        case canc => exact .canc
  | also _ hl ih =>
    intro S T N F D R t hh ht h
    cases h with | also cr a b => exact (ih hh ht a).map fun S' T' x y z => ⟨.also cr x b.later, fine_inside hl y fun _ h => h, z⟩
  | alsoT st ih =>
    intro S T N F D R t hh ht h
    cases h with | also cr a b =>
    exact (ih hh ht b).map fun S' T' x y z => ⟨.also (crew_step st cr) a.later x, y, z⟩
  | alsoF => intro S T N F D R t hh ht h; cases h with | also cr a b => cases a with | fail x y => exact .same hh ht b ⟨rfl, x, y⟩
  | alsoE _ _ => intro S T N F D R t hh ht h; cases h with | also _ a b => exact .same hh ht b

/-- A label from code that has a `return` and no nursery outside. -/
theorem fine_in {N F l r} (h : Lab.fine P S T N F [] (some r) l) : l.inside = true := by
  cases l <;> simp_all [Lab.fine, Lab.inside]

theorem no_value {G N F D R v} (h : Has P S T G N F D R v .never) (hv : v.val = true) : False := by
  cases h <;> simp_all [E.val, Ty.le]

/-- A right piece of code has ended or can go on. -/
theorem can_go (good : ∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) {G N F D R e t} (h : Has P S T G N F D R e t) :
    G = [] → ∀ {s : St}, Heap P S T s.h → T.length = s.c → (e.val || e.exit) = true ∨ ∃ l s' e', Step P s e l s' e' := by
  have value : ∀ {G N F D R e t}, Has P S T G N F D R e t → G = [] → e.simple = true → e.val = true := by
    intro G N F D R e t h g q
    cases h <;> simp_all [E.simple, E.val]
  induction h with
  | num | loc | name | clos | given | fail | canc => intro _ s _ _; exact .inl (by simp [E.val, E.exit])
  | var h => intro g; subst g; simp at h
  | act => intro _ s _ _; exact .inr ⟨_, _, _, .act⟩
  | bind _ _ a _ =>
    intro g s hh ht
    rcases a g hh ht with h | ⟨l, s', e', h⟩
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact .inr ⟨_, _, _, .bindV h⟩
      · exact .inr ⟨_, _, _, .bindX h⟩
    · exact .inr ⟨_, _, _, .bind h⟩
  | new _ _ a _ =>
    intro g s hh ht
    rcases a g hh ht with h | ⟨l, s', e', h⟩
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact .inr ⟨_, _, _, .newV h⟩
      · exact .inr ⟨_, _, _, .newX h⟩
    · exact .inr ⟨_, _, _, .new h⟩
  | get q a _ _ =>
    intro g s hh ht
    have v := value a g q
    cases a with
    | loc a _ => exact .inr ⟨_, _, _, .get (List.getElem?_eq_getElem (by rw [hh.len]; exact (List.getElem?_eq_some_iff.1 a).1))⟩
    | num k | name _ _ k | clos _ k => simp [Ty.le] at k
    | _ => simp [E.val] at v
  | set q q' a b _ _ _ =>
    intro g s hh ht
    have v := value a g q
    have w := value b g q'
    cases a with
    | loc a _ => exact .inr ⟨_, _, _, .set w (by rw [hh.len]; exact (List.getElem?_eq_some_iff.1 a).1)⟩
    | num k | name _ _ k | clos _ k => simp [Ty.le] at k
    | _ => simp [E.val] at v
  | ite => intro _ s _ _; exact .inr ⟨_, _, _, .iteL⟩
  | call h q q' a b => intro g s _ _; exact .inr ⟨_, _, _, .call h (value a g q) (value b g q')⟩
  | app q a _ _ _ _ =>
    intro g s hh ht
    have v := value a g q
    cases a with
    | num k | loc _ k => simp [Ty.le] at k
    | name => exact .inr ⟨_, _, _, .appN⟩
    | clos => exact .inr ⟨_, _, _, .appC⟩
    | given => exact .inr ⟨_, _, _, .appG⟩
    | _ => simp [E.val] at v
  | ret q a _ =>
    intro g s _ _
    have v := value a g q
    exact .inl (by simp [E.exit, v])
  | @«catch» _ _ _ _ _ _ e _ _ _ _ _ _ _ a _ _ =>
    intro g s hh ht
    rcases a g hh ht with h | ⟨l, s', e', h⟩
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact .inr ⟨_, _, _, .catchV h⟩
      · cases f : e.failed
        · exact .inr ⟨_, _, _, .catchX h f⟩
        · cases e <;> simp [E.failed] at f
          exact .inr ⟨_, _, _, .catchF⟩
    · exact .inr ⟨_, _, _, .catch h⟩
  | @defer _ _ _ _ _ err _ _ b _ _ _ _ a =>
    intro g s hh ht
    rcases a g hh ht with h | ⟨l, s', e', h⟩
    · cases f : (b.failed || b == .canc)
      · cases err
        · exact .inr ⟨_, _, _, .deferE h (by simp)⟩
        · exact .inr ⟨_, _, _, .deferN h f⟩
      · exact .inr ⟨_, _, _, .deferE h (by simpa [or_assoc] using .inr (by simpa using f))⟩
    · exact .inr ⟨_, _, _, .defer h⟩
  | nurs => intro _ s _ _; exact .inr ⟨_, _, _, .nurs⟩
  | spawn => intro _ s _ _; exact .inr ⟨_, _, _, .spawn⟩
  | @body _ _ _ _ _ _ _ e _ a _ ih =>
    intro _ s hh ht
    rcases ih rfl hh ht with h | ⟨l, s', e', h⟩
    · cases e <;> simp only [E.val, E.exit, Bool.or_false, Bool.false_or, Bool.or_self, Bool.false_eq_true] at h
      case fail => exact .inr ⟨_, _, _, .bodyF⟩
      case canc => exact .inr ⟨_, _, _, .bodyO⟩
      case ret => exact .inr ⟨_, _, _, .bodyR h⟩
      all_goals exact .inr ⟨_, _, _, .bodyV rfl⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      exact .inr ⟨_, _, _, .body h (fine_in f)⟩
  | @run _ _ _ _ _ _ _ _ _ e _ _ _ a _ _ _ ih =>
    intro _ s hh ht
    rcases ih rfl hh ht with h | ⟨l, s', e', h⟩
    · cases e <;> simp only [E.val, E.exit, Bool.or_false, Bool.false_or, Bool.or_self, Bool.false_eq_true] at h
      case fail => exact .inr ⟨_, _, _, .runF⟩
      case canc => exact .inr ⟨_, _, _, .runO⟩
      case ret => exact .inr ⟨_, _, _, .runR h⟩
      all_goals exact .inr ⟨_, _, _, .runV rfl⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      exact .inr ⟨_, _, _, .run h (fine_in f)⟩
  | @arg _ _ _ _ _ _ _ _ e _ _ a _ _ ih =>
    intro _ s hh ht
    rcases ih rfl hh ht with h | ⟨l, s', e', h⟩
    · cases e <;> simp only [E.val, E.exit, Bool.or_false, Bool.false_or, Bool.or_self, Bool.false_eq_true] at h
      case fail => exact .inr ⟨_, _, _, .argF⟩
      case canc => exact .inr ⟨_, _, _, .argO⟩
      case ret => cases a with | ret _ a => exact (no_value a h).elim
      all_goals exact .inr ⟨_, _, _, .argV rfl⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      exact .inr ⟨_, _, _, .arg h (fine_in f)⟩
  | @then_ _ _ _ _ _ c _ _ _ a _ _ ih _ =>
    intro _ s hh ht
    rcases ih rfl hh ht with h | ⟨l, s', e', h⟩
    · cases c <;> simp only [E.val, E.exit, Bool.or_false, Bool.false_or, Bool.or_self, Bool.false_eq_true] at h
      case fail => cases a with | fail w _ => rcases w with w | ⟨_, _, _, w, _⟩ <;> exact w.elim
      case ret => cases a with | ret _ a => exact (no_value a h).elim
      all_goals exact .inr ⟨_, _, _, .thenE rfl⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      exact .inr ⟨_, _, _, .then_ h (fine_in f)⟩
  | @pool _ _ _ _ _ _ _ _ b ts _ _ _ _ _ _ a cr c iha ihc =>
    intro _ s hh ht
    rcases iha rfl hh ht with h | ⟨l, s', e', h⟩
    · cases f : b.failed
      · rcases ihc rfl hh ht with k | ⟨l, s', e', k⟩
        · cases ts <;> simp [E.val, E.exit, E.crew] at k cr
          exact .inr ⟨_, _, _, .poolE h f⟩
        · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good k hh ht c
          cases l with
          | lost => exact .inr ⟨_, _, _, .poolL k⟩
          | spawn => obtain ⟨_, _, _, h, _⟩ := f; simp at h
          | quiet | eff | left => exact .inr ⟨_, _, _, .poolT k rfl⟩
      · cases b <;> simp [E.failed] at f
        exact .inr ⟨_, _, _, .poolF⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      cases l with
      | lost => exact absurd f.1 (by simp)
      | spawn j => cases j; exact .inr ⟨_, _, _, .poolS h⟩; exact .inr ⟨_, _, _, .poolU h⟩
      | quiet | eff | left => exact .inr ⟨_, _, _, .poolB h rfl⟩
  | @also _ _ _ _ _ t _ _ _ _ a _ ih _ =>
    intro _ s hh ht
    rcases ih rfl hh ht with h | ⟨l, s', e', h⟩
    · cases f : t.failed
      · exact .inr ⟨_, _, _, .alsoE h f⟩
      · cases t <;> simp [E.failed] at f
        exact .inr ⟨_, _, _, .alsoF⟩
    · obtain ⟨_, _, _, _, _, f, _⟩ := step_ok good h hh ht a
      exact .inr ⟨_, _, _, .also h (fine_in f)⟩

/-- What holds all through a run. -/
theorem all_along (good : ∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) {N F D R t} (run : Steps P s e s' e') : ∀ {S T}, Heap P S T s.h → T.length = s.c →
    Has P S T [] N F D R e t → ∃ S T, Heap P S T s'.h ∧ T.length = s'.c ∧ Has P S T [] N F D R e' t := by
  induction run with
  | refl => intro S T a b c; exact ⟨S, T, a, b, c⟩
  | more st _ ih => intro S T a b c; obtain ⟨S', T', a, b, c, _⟩ := step_ok good st a b c; exact ih a b c

theorem started {H : Fn} (h0 : P[0]? = some H) (hp : H.plain = true) :
    Has P [] [] [] (· ∈ H.needs) (· ∈ H.fails) [] none start H.ret := by
  simp only [Fn.plain, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
  have al : ∀ {g} {cl : List Item}, (∀ n ∈ cl, n.known = true) → Allowed (· ∈ cl) g cl := fun a n hn => by
    have := a n hn; cases n <;> simp_all [Item.known]
  exact .call h0 rfl rfl (.num (Ty.le_refl .int)) (.num (Ty.le_refl .int)) (by simp [Fn.Takes, Fn.par, hp.1.1.1]) (by simp [Fn.Takes, Fn.par, hp.1.1.2])
    (al hp.1.2) (al hp.2) (Ty.le_refl _)

/-- Whatever happens in a run of an accepted program, in any order of its tasks: every call around an effect names that
effect or a given function that it came through, and every error that leaves a call is one that the call names. -/
theorem honest_of_good (good : ∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) {H : Fn} (h0 : P[0]? = some H) (hp : H.plain = true)
    (run : Steps P {} start s e) {l} (st : Step P s e l s' e') : l.honest P := by
  obtain ⟨S, T, a, b, c⟩ := all_along good run (S := []) (T := []) ⟨rfl, fun l v s h => by simp at h⟩ rfl (started h0 hp)
  obtain ⟨_, _, _, _, _, _, o⟩ := step_ok good st a b c
  exact o

/-- And it stops only at its end. -/
theorem goes_on (good : ∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) {H : Fn} (h0 : P[0]? = some H) (hp : H.plain = true)
    (run : Steps P {} start s e) : (e.val || e.exit) = true ∨ ∃ l s' e', Step P s e l s' e' := by
  obtain ⟨S, T, a, b, c⟩ := all_along good run (S := []) (T := []) ⟨rfl, fun l v s h => by simp at h⟩ rfl (started h0 hp)
  exact can_go good c rfl a b

/-! ## The checker -/

/-- The rules, each with a switch, to show below what goes wrong without it. -/
structure Rules where
  tasks : Bool := true     -- a function answers for the effects of what it spawns
  fails : Bool := true     -- a nursery fails with what its tasks fail with
  named : Bool := true     -- a failure goes to the nursery that the `spawn` names
  timeout : Bool := true   -- a nursery with a time limit may fail with `timed_out`
  holds : Bool := true     -- whoever holds a nursery may pause
  block : Bool := true     -- a nursery fails with what its block fails with
  cleanup : Bool := true   -- a `defer` does not fail
  deferred : Bool := true  -- the effects of a `defer` count
  sets : Bool := true      -- what is set into a variable does no more than its type says
  waits : Bool := true     -- a given function that may pause needs `await f`
  hands : Bool := true     -- a function that is handed on does no more than the parameter's type says
  outside : Bool := true   -- a closure or a `defer` spawns into no nursery outside it
  returns : Bool := true   -- a `return` in a nursery's block gives what the function returns

/-- What a piece of code does: its needs, its failures, and the failures of its tasks with the nursery of each. -/
structure Did where
  ns : List Item := []
  fs : List Item := []
  js : List (Nat × Item) := []
def Did.and (a b : Did) : Did := ⟨a.ns ++ b.ns, a.fs ++ b.fs, a.js ++ b.js⟩

def join (a b : Ty) : Option Ty := if a.le b then some b else if b.le a then some a else none
/-- The type that is written, or else the one that was found. -/
def as (o : Option Ty) (t : Ty) : Option Ty := match o with | none => some t | some u => if t.le u then some u else none
def fits (cl own : List Item) (i : Nat) (ns : List Item) : Bool :=
  ns.all fun n => own.contains n || cl.contains (.par i true) || (cl.contains (.par i false) && !n.waits)
def Fn.takes (r : Rules) (F : Fn) (i : Nat) (t : Ty) : Bool :=
  match (F.par i).ty, t with
  | .int, .int => true
  | .fn q ns fs, .fn q' ns' fs' => q'.le q && fits F.fails fs i fs' &&
      if (F.par i).open_ then !r.waits || ns'.all (fun n => !n.waits || F.wait i) else !r.hands || fewer ns' ns
  | _, _ => false
/-- What a clause of the called function stands for here. -/
def allow (g : Nat → List Item) (cl : List Item) : List Item :=
  cl.flatMap fun | .one a => [.one a] | .par i _ => g i | .use _ _ _ => []
def Item.written : Item → Bool
  | .use _ _ _ => false | _ => true

/-- The type of `e` and what it does, inside `d` nurseries. -/
def infer (r : Rules) (P : Prog) : E → Nat → List Ty → Ty → Option (Ty × Did)
  | .num, _, _, _ => some (.int, {})
  | .name g, _, _, _ => do
    let H ← P[g]?
    guard H.plain
    some (.fn H.ret H.needs H.fails, {})
  | .clos q b, d, G, _ => do
    let (t, x) ← infer r P b (if r.outside then 0 else d) G q
    guard (t.le q)
    some (.fn q x.ns x.fs, {})
  | .var x, _, G, _ => do some (← G[x]?, {})
  | .act a, _, _, _ => some (.int, { ns := [.one a] })
  | .bind o e b, d, G, R => do
    let (s, x) ← infer r P e d G R
    let s ← as o s
    let (t, y) ← infer r P b d (s :: G) R
    some (t, x.and y)
  | .new o e b, d, G, R => do
    let (s, x) ← infer r P e d G R
    let s ← as o s
    let (t, y) ← infer r P b d (.cell s :: G) R
    some (t, x.and y)
  | .get x, d, G, R => do
    guard x.simple
    match ← infer r P x d G R with
    | (.cell s, z) => some (s, z)
    | _ => none
  | .set x e, d, G, R => do
    guard (x.simple && e.simple)
    match ← infer r P x d G R, ← infer r P e d G R with
    | (.cell s, y), (t, z) => do
      guard (!r.sets || t.le s)
      some (.int, y.and z)
    | _, _ => none
  | .ite a b, d, G, R => do
    let (s, x) ← infer r P a d G R
    let (t, y) ← infer r P b d G R
    some (← join s t, x.and y)
  | .call g a b, d, G, R => do
    let H ← P[g]?
    guard (a.simple && b.simple)
    let (s, x) ← infer r P a d G R
    let (t, y) ← infer r P b d G R
    guard (H.takes r 0 s && H.takes r 1 t && H.needs.all (·.written) && H.fails.all (·.written))
    some (H.ret, (x.and y).and { ns := allow (fun i => (if i = 0 then s else t).does.1) H.needs, fs := allow (fun i => (if i = 0 then s else t).does.2) H.fails })
  | .app f, d, G, R => do
    guard f.simple
    match ← infer r P f d G R with
    | (.fn q ns fs, x) => some (q, x.and { ns, fs })
    | _ => none
  | .fail n [], _, _, _ => some (.never, { fs := [.one n] })
  | .ret e, d, G, R => do
    guard e.simple
    let (t, x) ← infer r P e d G R
    guard (t.le R || (!r.returns && decide (0 < d)))
    some (.never, x)
  | .catch e _ a b, d, G, R => do
    let (s, x) ← infer r P e d G R
    let (t, y) ← infer r P a d G R
    let (u, z) ← infer r P b d G R
    some (← join (← join s t) u, ({ x with fs := [] } : Did).and (y.and z))
  | .defer _ c b, d, G, R => do
    let (_, x) ← infer r P c (if r.outside then 0 else d) G .never
    guard (!r.cleanup || x.fs.isEmpty)
    let (t, y) ← infer r P b d G R
    some (t, ({ ns := if r.deferred then x.ns else [] } : Did).and y)
  | .nurs dl b, d, G, R => do
    let (t, x) ← infer r P b (d + 1) G R
    let mine := x.js.filterMap fun (j, n) => if j = 0 then some n else none
    let rest := x.js.filterMap fun (j, n) => if j = 0 then none else some (j - 1, n)
    some (t, { ns := (if r.holds then [.one pause] else []) ++ x.ns,
               fs := (if dl && r.timeout then [.one timedOut] else []) ++ ((if r.block then x.fs else []) ++ mine), js := rest })
  | .spawn j c, d, G, _ => do
    guard (decide (j < d))
    let (_, x) ← infer r P c 0 G .int
    some (.int, { ns := if r.tasks then x.ns else [], js := if r.fails then x.fs.map fun n => (if r.named then j else 0, n) else [] })
  | _, _, _, _ => none

def Fn.ok (r : Rules) (P : Prog) (H : Fn) : Bool :=
  H.ret.known && H.p.ty.known && H.q.ty.known &&
  match infer r P H.body 0 [H.inside 0, H.inside 1] H.ret with
  | some (t, x) => t.le H.ret && fewer x.ns H.needs && fewer x.fs H.fails
  | none => false
/-- Whether the program is accepted. The function 0 is its `main`. -/
def accepted (r : Rules) (P : Prog) : Bool := P.all (·.ok r P) && match P[0]? with | some H => H.plain | none => false

/-! ## The checker accepts only what is right -/

theorem allowed_of {N : Item → Prop} {g cl} (h : cl.all (·.written) = true) (k : ∀ n ∈ allow g cl, N n) : Allowed N g cl := by
  intro n hn
  have w := List.all_eq_true.1 h n hn
  cases n with
  | one a => exact k _ (List.mem_flatMap.2 ⟨_, hn, by simp⟩)
  | par i w => exact fun m hm => k _ (List.mem_flatMap.2 ⟨_, hn, hm⟩)
  | use => simp [Item.written] at w
theorem fits_ok {cl own i ns} (h : fits cl own i ns = true) : Fits cl own i ns := by
  intro n hn
  have := List.all_eq_true.1 h n hn
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
  rcases this with (h | h) | ⟨h, k⟩
  · exact .inl h
  · exact .inr ⟨true, h, fun _ => rfl⟩
  · exact .inr ⟨false, h, fun e => by simp [k] at e⟩
theorem takes_ok {H : Fn} {i t} (h : H.takes {} i t = true) : H.Takes i t := by
  simp only [Fn.takes, Fn.Takes] at h ⊢
  cases e : (H.par i).ty <;> cases t <;> simp only [e, Bool.false_eq_true] at h ⊢
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  refine ⟨h.1.1, fun n hn => ?_, fits_ok h.1.2⟩
  have k := h.2
  split at k <;> rename_i o <;> simp only [o, ite_true, Bool.false_eq_true, ite_false]
  · intro w; simpa [w] using List.all_eq_true.1 k n hn
  · exact fewer_iff.1 k n hn
theorem join_ok {a b c} (h : join a b = some c) : a.le c = true ∧ b.le c = true := by
  simp only [join] at h
  split at h
  · cases h; exact ⟨‹_›, Ty.le_refl _⟩
  · split at h
    · cases h; exact ⟨Ty.le_refl _, ‹_›⟩
    · cases h
theorem as_ok {o t u} (h : as o t = some u) : t.le u = true := by
  cases o with
  | none => cases h; exact Ty.le_refl _
  | some => simp only [as] at h; split at h <;> cases h; assumption

/-- Whether what was found is allowed. -/
structure Did.In (x : Did) (d : Nat) (N F : Item → Prop) (D : List (Item → Prop)) : Prop where
  ns : ∀ n ∈ x.ns, N n
  fs : ∀ n ∈ x.fs, F n
  js : ∀ p ∈ x.js, ∀ F, D[p.1]? = some F → F p.2
  d : D.length = d
theorem Did.In.both {x y : Did} {d N F D} (h : (x.and y).In d N F D) : x.In d N F D ∧ y.In d N F D := by
  obtain ⟨a, b, c, e⟩ := h
  simp only [Did.and, List.mem_append] at a b c
  exact ⟨⟨fun n h => a n (.inl h), fun n h => b n (.inl h), fun n h => c n (.inl h), e⟩, ⟨fun n h => a n (.inr h), fun n h => b n (.inr h), fun n h => c n (.inr h), e⟩⟩

theorem Has.up {G N F D R e t t'} (h : Has P S T G N F D R e t) (k : t.le t' = true) : Has P S T G N F D R e t' :=
  h.wider (fun _ h => h) (fun _ h => h) .refl k

theorem guarded {c : Prop} [Decidable c] {u : Unit} : (guard c : Option Unit) = some u ↔ c := by
  by_cases h : c <;> simp [guard, h, failure, pure]

theorem infer_ok : ∀ {e : E} {d G R t x N F D}, infer {} P e d G R = some (t, x) → x.In d N F D → Has P [] [] G N F D (some R) e t := by
  intro e
  induction e <;> intro d G R t x N F D h i
  case fail n os => cases os <;> simp only [infer, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .fail (.inl (i.fs _ (by simp))) trivial
  case loc | given | canc | body | run | arg | then_ | pool | also => simp [infer] at h
  all_goals simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, guarded, Prod.exists, Option.some.injEq, Prod.mk.injEq, ite_true,
    Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h
  case num => obtain ⟨rfl, _⟩ := h; exact .num (Ty.le_refl _)
  case name => obtain ⟨H, h, _, p, rfl, _⟩ := h; exact .name h p (Ty.le_refl _)
  case clos ih =>
    obtain ⟨s, y, h, _, k, rfl, _⟩ := h
    exact .clos ((ih h ⟨fun _ h => h, fun _ h => h, fun _ _ _ e => by simp at e, rfl⟩).up k) (Ty.le_refl _)
  case var => obtain ⟨s, h, rfl, _⟩ := h; exact .var h (Ty.le_refl _)
  case act => obtain ⟨rfl, rfl⟩ := h; exact .act (i.ns _ (by simp)) (Ty.le_refl _)
  case bind a b =>
    obtain ⟨s, y, h, u, k, t, z, h', rfl, rfl⟩ := h
    exact .bind ((a h i.both.1).up (as_ok k)) (b h' i.both.2)
  case new a b =>
    obtain ⟨s, y, h, u, k, t, z, h', rfl, rfl⟩ := h
    exact .new ((a h i.both.1).up (as_ok k)) (b h' i.both.2)
  case get a =>
    obtain ⟨_, q, s, y, h, k⟩ := h
    cases s <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨rfl, rfl⟩ := k; exact .get q (a h i) (Ty.le_refl _)
  case set a b =>
    obtain ⟨_, ⟨q, q'⟩, s, y, h, u, z, h', k⟩ := h
    cases s <;> simp only [reduceCtorEq, Option.bind_eq_some_iff, guarded, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨_, k, rfl, rfl⟩ := k; exact .set q q' (a h i.both.1) ((b h' i.both.2).up k) (Ty.le_refl _)
  case ite a b =>
    obtain ⟨s, y, h, u, z, h', t, k, rfl, rfl⟩ := h
    exact .ite ((a h i.both.1).up (join_ok k).1) ((b h' i.both.2).up (join_ok k).2)
  case call a b =>
    obtain ⟨H, g, _, ⟨q, q'⟩, s, y, h, u, z, h', _, ⟨⟨⟨k, k'⟩, w⟩, w'⟩, rfl, rfl⟩ := h
    have j := i.both.1
    exact .call g q q' (a h j.both.1) (b h' j.both.2) (takes_ok k) (takes_ok k') (allowed_of w i.both.2.ns) (allowed_of w' i.both.2.fs) (Ty.le_refl _)
  case app a =>
    obtain ⟨_, q, s, y, h, k⟩ := h
    cases s <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨rfl, rfl⟩ := k; exact .app q (a h i.both.1) i.both.2.ns i.both.2.fs (Ty.le_refl _)
  case ret a => obtain ⟨_, q, s, y, h, _, k, rfl, rfl⟩ := h; exact .ret q ((a h i).up k)
  case «catch» a b c =>
    obtain ⟨s, y, h, u, z, h', v, w, h'', t, k, t', k', rfl, rfl⟩ := h
    have j := i.both.1
    refine .catch (F' := (· ∈ y.fs)) ((a h ⟨j.ns, fun _ h => h, j.js, j.d⟩).up (Ty.le_trans (join_ok k).1 (join_ok k').1))
      ((b h' i.both.2.both.1).up (Ty.le_trans (join_ok k).2 (join_ok k').1)) ((c h'' i.both.2.both.2).up (join_ok k').2)
  case defer a b =>
    obtain ⟨s, y, h, _, k, t, z, h', rfl, rfl⟩ := h
    exact .defer (a h ⟨i.both.1.ns, fun n h => by simp_all, fun _ _ _ e => by simp at e, rfl⟩) (b h' i.both.2)
  case nurs dl b a =>
    obtain ⟨s, y, h, rfl, rfl⟩ := h
    refine .nurs (F' := fun n => n ∈ (if dl then [.one timedOut] else []) ++ (y.fs ++ y.js.filterMap fun (j, n) => if j = 0 then some n else none))
      (i.ns _ (by simp)) (fun n h => i.fs n (by simpa using h)) (fun e => by simp [e]) (a h ⟨fun n h => i.ns n (by simp [h]), fun n h => by simp [h], ?_, by simp [i.d]⟩)
    rintro ⟨j, n⟩ hp Q e
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hp, rfl⟩))
    | succ j => exact i.js (j, n) (List.mem_filterMap.2 ⟨_, hp, by simp⟩) Q (by simpa using e)
  case spawn j c a =>
    obtain ⟨_, k, s, y, h, rfl, rfl⟩ := h
    have : j < D.length := by rw [i.d]; exact k
    exact .spawn (List.getElem?_eq_getElem this) (a h ⟨i.ns, fun n h => i.js (j, n) (List.mem_map_of_mem h) _ (List.getElem?_eq_getElem this), fun _ _ _ e => by simp at e, rfl⟩) (Ty.le_refl _)

theorem accepted_good (h : accepted {} P = true) : (∀ (g : Nat) (H : Fn), P[g]? = some H → H.Good P) ∧ ∃ H, P[0]? = some H ∧ H.plain = true := by
  simp only [accepted, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun g H hg => ?_, ?_⟩
  · have := h.1 H (List.mem_of_getElem? hg)
    simp only [Fn.ok, Bool.and_eq_true] at this
    obtain ⟨⟨⟨a, b⟩, c⟩, k⟩ := this
    split at k
    · rename_i t x e
      simp only [Bool.and_eq_true, fewer_iff] at k
      exact ⟨a, b, c, (infer_ok e ⟨k.1.2, k.2, fun _ _ _ e => by simp at e, rfl⟩).up k.1.1⟩
    · cases k
  · split at h
    · exact ⟨_, ‹_›, h.2⟩
    · exact absurd h.2 (by simp)

/-- **The theorem.** In every run of an accepted program, in whatever order its tasks go on and whichever of them are called
off: when something has an effect, every call that it happens in, also in a task that the call only started, names that
effect or the given function that it came through; and an error leaves a call only if the call names it, so too when it
came from a task. -/
theorem honest (h : accepted {} P = true) (run : Steps P {} start s e) {l} (st : Step P s e l s' e') : l.honest P := by
  obtain ⟨good, H, h0, hp⟩ := accepted_good h
  exact honest_of_good good h0 hp run st

/-- And no accepted program gets stuck: it ends or can go on. -/
theorem never_stuck (h : accepted {} P = true) (run : Steps P {} start s e) : (e.val || e.exit) = true ∨ ∃ l s' e', Step P s e l s' e' := by
  obtain ⟨good, H, h0, hp⟩ := accepted_good h
  exact goes_on good h0 hp run

/-! ## Running it on paper

`next` gives every step that there is; an example follows a path through it. -/

def E.over (e : E) : Bool := e.val || e.exit
/-- Every step from here. -/
def next (P : Prog) (s : St) : E → List (Lab × St × E)
  | .act a => (.eff a [], s, .num) :: if a = pause then [(.quiet, s, .canc)] else []
  | .bind t e b => (next P s e).map (fun x => (x.1, x.2.1, .bind t x.2.2 b)) ++
      (if e.val then [(.quiet, s, b.subst 0 e)] else []) ++ (if e.exit then [(.quiet, s, e)] else [])
  | .new t e b => (next P s e).map (fun x => (x.1, x.2.1, .new t x.2.2 b)) ++
      (if e.val then [(.quiet, { s with h := s.h ++ [e] }, b.subst 0 (.loc s.h.length))] else []) ++ (if e.exit then [(.quiet, s, e)] else [])
  | .get (.loc l) => match s.h[l]? with | some v => [(.quiet, s, v)] | none => []
  | .set (.loc l) v => if v.val && decide (l < s.h.length) then [(.quiet, { s with h := s.h.set l v }, .num)] else []
  | .ite a b => [(.quiet, s, a), (.quiet, s, b)]
  | .call g a b => match P[g]? with
    | some G => if a.val && b.val then [(.quiet, { s with c := s.c + 1 }, .run s.c g ((G.body.subst 0 (a.mark s.c 0)).subst 0 (b.mark s.c 1)))] else []
    | none => []
  | .app (.name g) => [(.quiet, s, .call g .num .num)]
  | .app (.clos r b) => [(.quiet, s, .body r b)]
  | .app (.given u i v) => [(.quiet, s, .arg u i (.app v))]
  | .body r e => ((next P s e).filter (·.1.inside)).map (fun x => (x.1, x.2.1, .body r x.2.2)) ++
      (if e.val then [(.quiet, s, e)] else []) ++ (match e with
        | .ret v => if v.val then [(.quiet, s, v)] else [] | .fail _ _ | .canc => [(.quiet, s, e)] | _ => [])
  | .run u g e => ((next P s e).filter (·.1.inside)).map (fun x => (x.1.under (.call u g), x.2.1, .run u g x.2.2)) ++
      (if e.val then [(.quiet, s, e)] else []) ++ (match e with
        | .ret v => if v.val then [(.quiet, s, v)] else [] | .fail n os => [(.left u g n os, s, e)] | .canc => [(.quiet, s, e)] | _ => [])
  | .arg u i e => ((next P s e).filter (·.1.inside)).map (fun x => (x.1.under (.arg u i), x.2.1, .arg u i x.2.2)) ++
      (if e.val then [(.quiet, s, e)] else []) ++ (match e with
        | .fail n os => [(.quiet, s, .fail n ((u, i) :: os))] | .canc => [(.quiet, s, e)] | _ => [])
  | .catch e n a b => (next P s e).map (fun x => (x.1, x.2.1, .catch x.2.2 n a b)) ++
      (if e.val then [(.quiet, s, e)] else []) ++ (if e.exit && !e.failed then [(.quiet, s, e)] else []) ++ (match e with
        | .fail m _ => [(.quiet, s, if m = n then a else b)] | _ => [])
  | .defer err c e => (next P s e).map (fun x => (x.1, x.2.1, .defer err c x.2.2)) ++
      (if e.over then [(.quiet, s, if !err || e.failed || e == .canc then .then_ c e else e)] else [])
  | .then_ c h => ((next P s c).filter (·.1.inside)).map (fun x => (x.1, x.2.1, .then_ x.2.2 h)) ++ (if c.val || c == .canc then [(.quiet, s, h)] else [])
  | .nurs dl b => [(.eff pause [], s, .pool dl none b .num)]
  | .spawn j c => [(.spawn j c, s, .num)]
  | .pool dl w b ts =>
      (next P s b).filterMap (fun x => match x.1 with
        | .spawn 0 c => some (.quiet, x.2.1, .pool dl w x.2.2 (.also c ts))
        | .spawn (j + 1) c => some (.spawn j c, x.2.1, .pool dl w x.2.2 ts)
        | .lost _ _ => none
        | l => some (l, x.2.1, .pool dl w x.2.2 ts)) ++
      (next P s ts).filterMap (fun x => match x.1 with
        | .lost n os => some (.quiet, x.2.1, .pool dl (w.or (some (n, os))) b x.2.2)
        | .spawn _ _ => none
        | l => some (l, x.2.1, .pool dl w b x.2.2)) ++
      (match b with | .fail n os => [(.quiet, s, .pool dl (w.or (some (n, os))) .canc ts)] | _ => []) ++
      (if dl then [(.quiet, s, .pool true (w.or (some (timedOut, []))) b ts)] else []) ++
      (if b.over && !b.failed && ts == .num then [(.quiet, s, match w with | some (n, os) => .fail n os | none => b)] else [])
  | .also t ts => ((next P s t).filter (·.1.inside)).map (fun x => (x.1, x.2.1, .also x.2.2 ts)) ++
      (next P s ts).map (fun x => (x.1, x.2.1, .also t x.2.2)) ++
      (match t with | .fail n os => [(.lost n os, s, ts)] | _ => []) ++ (if t.over && !t.failed then [(.quiet, s, ts)] else [])
  | _ => []

/-- `next` invents no step. -/
theorem next_step : ∀ {e : E} {s l s' e'}, (l, s', e') ∈ next P s e → Step P s e l s' e' := by
  intro e
  induction e <;> intro s l s' e' h
  case num | name | clos | var | loc | given | canc | fail | ret => simp [next] at h
  case act a =>
    simp only [next, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact .act
    · split at h <;> simp at h
      subst_vars; obtain ⟨rfl, rfl, rfl⟩ := h; exact .off
  case bind a b =>
    simp only [next, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with (⟨_, _, _, h, rfl, rfl, rfl⟩ | h) | h
    · exact .bind (a h)
    all_goals split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    · exact .bindV ‹_›
    · exact .bindX ‹_›
  case new a b =>
    simp only [next, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with (⟨_, _, _, h, rfl, rfl, rfl⟩ | h) | h
    · exact .new (a h)
    all_goals split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    · exact .newV ‹_›
    · exact .newX ‹_›
  case get x _ =>
    cases x <;> simp only [next, List.not_mem_nil] at h
    split at h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .get ‹_›
  case set x e _ _ =>
    cases x <;> simp only [next, List.not_mem_nil] at h
    split at h <;> simp at h
    rename_i k; simp at k
    obtain ⟨rfl, rfl, rfl⟩ := h; exact .set k.1 k.2
  case ite =>
    simp [next] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .iteL
    · exact .iteR
  case call =>
    simp only [next] at h
    split at h
    · split at h <;> simp at h
      rename_i k; simp at k
      obtain ⟨rfl, rfl, rfl⟩ := h; exact .call ‹_› k.1 k.2
    · simp at h
  case app f _ =>
    cases f <;> simp [next] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · exact .appN
    · exact .appC
    · exact .appG
  case nurs => simp [next] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .nurs
  case spawn => simp [next] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .spawn
  case body r e a =>
    simp only [next, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists] at h
    rcases h with (⟨_, _, _, ⟨h, k⟩, rfl, rfl, rfl⟩ | h) | h
    · exact .body (a h) k
    · split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .bodyV ‹_›
    · cases e <;> simp only [List.not_mem_nil] at h
      case ret => split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .bodyR ‹_›
      all_goals simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      · exact .bodyF
      · exact .bodyO
  case run u g e a =>
    simp only [next, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists] at h
    rcases h with (⟨_, _, _, ⟨h, k⟩, rfl, rfl, rfl⟩ | h) | h
    · exact .run (a h) k
    · split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .runV ‹_›
    · cases e <;> simp only [List.not_mem_nil] at h
      case ret => split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .runR ‹_›
      all_goals simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      · exact .runF
      · exact .runO
  case arg u i e a =>
    simp only [next, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists] at h
    rcases h with (⟨_, _, _, ⟨h, k⟩, rfl, rfl, rfl⟩ | h) | h
    · exact .arg (a h) k
    · split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .argV ‹_›
    · cases e <;> simp only [List.not_mem_nil] at h
      all_goals simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      · exact .argF
      · exact .argO
  case «catch» e n b c a _ _ =>
    simp only [next, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with ((⟨_, _, _, h, rfl, rfl, rfl⟩ | h) | h) | h
    · exact .catch (a h)
    · split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .catchV ‹_›
    · split at h <;> simp at h; rename_i k; simp at k; obtain ⟨rfl, rfl, rfl⟩ := h; exact .catchX k.1 k.2
    · cases e <;> simp only [List.not_mem_nil] at h
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .catchF
  case defer err c e _ a =>
    simp only [next, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨_, _, _, h, rfl, rfl, rfl⟩ | h
    · exact .defer (a h)
    · split at h <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      split
      · exact .deferE ‹_› ‹_›
      · rename_i k
        cases err
        · simp at k
        · exact .deferN ‹_› (by simpa using k)
  case then_ c h' a _ =>
    simp only [next, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨_, _, _, ⟨h, k⟩, rfl, rfl, rfl⟩ | h
    · exact .then_ (a h) k
    · split at h <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .thenE ‹_›
  case pool dl w b ts a c =>
    simp only [next, List.mem_append, List.mem_filterMap, Prod.exists] at h
    rcases h with (((⟨l, _, _, h, k⟩ | ⟨l, _, _, h, k⟩) | h) | h) | h
    · split at k <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at k <;> rename_i e <;> try (simp only at e; subst e)
      · obtain ⟨rfl, rfl, rfl⟩ := k; exact .poolS (a h)
      · obtain ⟨rfl, rfl, rfl⟩ := k; exact .poolU (a h)
      · obtain ⟨rfl, rfl, rfl⟩ := k
        refine .poolB (a h) ?_
        cases l with
        | spawn j => cases j <;> simp_all
        | lost => simp_all
        | _ => rfl
    · split at k <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at k <;> obtain ⟨rfl, rfl, rfl⟩ := k
      · exact .poolL (c h)
      · refine .poolT (c h) ?_
        cases l <;> simp_all [Lab.inside]
    · cases b <;> simp only [List.not_mem_nil] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .poolF
    · split at h <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at h
      subst_vars; obtain ⟨rfl, rfl, rfl⟩ := h; exact .poolW
    · split at h <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at h
      rename_i k; simp only [E.over, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at k
      obtain ⟨⟨k, f⟩, rfl⟩ := k
      obtain ⟨rfl, rfl, rfl⟩ := h; exact .poolE k f
  case also t ts a b =>
    simp only [next, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists] at h
    rcases h with ((⟨_, _, _, ⟨h, k⟩, rfl, rfl, rfl⟩ | ⟨_, _, _, h, rfl, rfl, rfl⟩) | h) | h
    · exact .also (a h) k
    · exact .alsoT (b h)
    · cases t <;> simp only [List.not_mem_nil] at h
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .alsoF
    · split at h <;> simp at h; rename_i k; simp at k; obtain ⟨rfl, rfl, rfl⟩ := h; exact .alsoE k.1 k.2

/-- And it leaves none out. -/
theorem step_next {l} (st : Step P s e l s' e') : (l, s', e') ∈ next P s e := by
  induction st with
  | appN | appC | appG | iteL | iteR | act | off | nurs | spawn => simp [next]
  | get h => simp [next, h]
  | set h k => simp [next, h, k]
  | call h a b => simp [next, h, a, b]
  | poolE h k => simp only [next, E.over]; simp [h, k]
  | poolB _ h ih =>
    simp only [next, List.mem_append, List.mem_filterMap]
    refine .inl (.inl (.inl (.inl ⟨_, ih, ?_⟩)))
    split <;> simp_all [Lab.inside]
  | poolT _ h ih =>
    simp only [next, List.mem_append, List.mem_filterMap]
    refine .inl (.inl (.inl (.inr ⟨_, ih, ?_⟩)))
    split <;> simp_all [Lab.inside]
  | poolS _ ih | poolU _ ih =>
    simp only [next, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inl (.inl ⟨_, ih, rfl⟩)))
  | poolL _ ih =>
    simp only [next, List.mem_append, List.mem_filterMap]
    exact .inl (.inl (.inl (.inr ⟨_, ih, rfl⟩)))
  | bind _ ih | new _ ih =>
    simp only [next, List.mem_append]; exact .inl (.inl (List.mem_map.2 ⟨_, ih, rfl⟩))
  | «catch» _ ih => simp only [next, List.mem_append]; exact .inl (.inl (.inl (List.mem_map.2 ⟨_, ih, rfl⟩)))
  | defer _ ih => simp only [next, List.mem_append]; exact .inl (List.mem_map.2 ⟨_, ih, rfl⟩)
  | then_ _ h ih => simp only [next, List.mem_append]; exact .inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ih, h⟩, rfl⟩)
  | body _ h ih | run _ h ih | arg _ h ih =>
    simp only [next, List.mem_append]; exact .inl (.inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ih, h⟩, rfl⟩))
  | also _ h ih => simp only [next, List.mem_append]; exact .inl (.inl (.inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ih, h⟩, rfl⟩)))
  | alsoT _ ih => simp only [next, List.mem_append]; exact .inl (.inl (.inr (List.mem_map.2 ⟨_, ih, rfl⟩)))
  | alsoE h k => simp [next, E.over, h, k]
  | deferE h k => simp only [next, E.over, h, k]; simp
  | deferN h k => simp only [next, E.over, h]; simp [k]
  | bodyV h | bodyR h | runV h | runR h | argV h | catchV h | bindV h | newV h | bindX h | newX h | thenE h => simp [next, h]
  | catchX h k => simp [next, h, k]
  | bodyF | bodyO | runF | runO | argF | argO | catchF | poolF | poolW | alsoF => simp [next]

/-- Whether a step breaks the claim. -/
def answers (ns : List Item) (u : Nat) (a : Atom) (ms : List Mark) : Bool :=
  ns.contains (.one a) || ns.any fun | .par i w => (a != pause || w) && ms.contains (.arg u i) | _ => false
def lies (P : Prog) : Lab → Bool
  | .eff a ms => go a ms
  | .left u g n os => match P[g]? with | some G => !answers G.fails u n (os.map fun o => .arg o.1 o.2) | none => true
  | _ => false
where go (a : Atom) : List Mark → Bool
  | [] => false
  | .call u g :: ms => (match P[g]? with | some G => !answers G.needs u a ms | none => true) || go a ms
  | .arg _ _ :: ms => go a ms

theorem answers_iff {ns u a ms} : answers ns u a ms = true ↔ Answers ns u a ms := by
  simp only [answers, Answers, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨n, hn, h⟩
    split at h
    · rename_i i w
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem] at h
      exact ⟨i, w, hn, fun e => h.1.resolve_left (fun k => k e), h.2⟩
    · cases h
  · rintro ⟨i, w, hn, h, m⟩
    refine ⟨_, hn, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]
    exact ⟨(Classical.em (a = pause)).symm.imp id h, m⟩

theorem lies_ok {l} (h : lies P l = true) : ¬ l.honest P := by
  intro k
  cases l with
  | quiet | spawn | lost => simp [lies] at h
  | left u g n os =>
    obtain ⟨G, hg, k⟩ := k
    simp [lies, hg, answers_iff.2 k] at h
  | eff a ms =>
    simp only [lies] at h
    induction ms with
    | nil => simp [lies.go] at h
    | cons m ms ih =>
      have tl : (Lab.eff a ms).honest P := fun out u g inn e => k (m :: out) u g inn (by rw [e]; rfl)
      cases m with
      | arg => exact ih h tl
      | call u g =>
        simp only [lies.go, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨G, hg, k⟩ := k [] u g ms rfl
          simp [hg, answers_iff.2 k] at h
        · exact ih h tl

/-- Takes the step of each number in turn. -/
def follow (P : Prog) : List Nat → St → E → Option (St × E)
  | [], s, e => some (s, e)
  | n :: ns, s, e => match (next P s e)[n]? with | some x => follow P ns x.2.1 x.2.2 | none => none
theorem follow_ok : ∀ {ns s e s' e'}, follow P ns s e = some (s', e') → Steps P s e s' e'
  | [], _, _, _, _, h => by cases h; exact .refl
  | n :: ns, s, e, _, _, h => by
    simp only [follow] at h
    split at h
    · rename_i x hx; exact .more (next_step (List.mem_of_getElem? hx)) (follow_ok h)
    · cases h

/-- What the theorems rule out. -/
def Wrong (P : Prog) : Prop := ∃ s e, Steps P {} start s e ∧
  ((∃ l s' e', Step P s e l s' e' ∧ ¬ l.honest P) ∨ (e.over = false ∧ ¬ ∃ l s' e', Step P s e l s' e'))
/-- The same, at the end of a path. -/
def wrong (P : Prog) (path : List Nat) : Bool := match follow P path {} start with
  | some (s, e) => (next P s e).any (lies P ·.1) || (!e.over && (next P s e).isEmpty)
  | none => false
theorem wrong_ok {ns} (h : wrong P ns = true) : Wrong P := by
  simp only [wrong] at h
  split at h
  · rename_i s e hf
    refine ⟨s, e, follow_ok hf, ?_⟩
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    rcases h with ⟨x, hx, h⟩ | ⟨a, h⟩
    · exact .inl ⟨_, _, _, next_step hx, lies_ok h⟩
    · exact .inr ⟨a, fun ⟨_, _, _, st⟩ => by have := step_next st; simp [h] at this⟩
  · cases h

/-- Without the rule, the checker accepts a program that breaks a promise; with it, not. -/
def Needed (r : Rules) (P : Prog) : Prop := accepted r P = true ∧ accepted {} P = false ∧ Wrong P
theorem needed {r ns} (h : (accepted r P && !accepted {} P && wrong P ns) = true) : Needed r P := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, wrong_ok h.2⟩

/-! ## Each rule is needed

For each a program that is wrong without it, and the same put right. -/

/-- The effects of a task are those of the function that holds the nursery. -/
theorem tasks_needed : Needed { tasks := false }
  [{ needs := [.one 0], body := .nurs false (.spawn 0 (.act 1)) }] :=
  needed (ns := [0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0, .one 1], body := .nurs false (.spawn 0 (.act 1)) }] = true := by decide

/-- The failure of a task comes out of the nursery. -/
theorem fails_needed : Needed { fails := false }
  [{ needs := [.one 0], body := .nurs false (.spawn 0 (.fail 1 [])) }] :=
  needed (ns := [0, 0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], fails := [.one 1], body := .nurs false (.spawn 0 (.fail 1 [])) }] = true := by decide

/-- It comes out of the nursery that the `spawn` names, here the outer one, and a `catch` around the inner one does not see it. -/
theorem named_needed : Needed { named := false }
  [{ needs := [.one 0], body := .nurs false (.catch (.nurs false (.spawn 1 (.fail 1 []))) 1 .num .num) }] :=
  needed (ns := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .nurs false (.catch (.nurs false (.spawn 0 (.fail 1 []))) 1 .num .num) }] = true := by decide

/-- `within` adds `timed_out`. -/
theorem timeout_needed : Needed { timeout := false }
  [{ needs := [.one 0], body := .nurs true .num }] :=
  needed (ns := [0, 0, 0, 1]) (by decide)
example : accepted {}
  [{ needs := [.one 0], fails := [.one timedOut], body := .nurs true .num }] = true := by decide

/-- A nursery waits, though it has no task. -/
theorem holds_needed : Needed { holds := false }
  [{ body := .nurs false .num }] :=
  needed (ns := [0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .nurs false .num }] = true := by decide

/-- The block of a nursery fails like a task. -/
theorem block_needed : Needed { block := false }
  [{ needs := [.one 0], body := .nurs false (.fail 1 []) }] :=
  needed (ns := [0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .catch (.nurs false (.fail 1 [])) 1 .num .num }] = true := by decide

/-- A `defer` has nobody to fail to. -/
theorem cleanup_needed : Needed { cleanup := false }
  [{ body := .defer false (.fail 1 []) .num }] :=
  needed (ns := [0, 0]) (by decide)
example : accepted {}
  [{ body := .defer false (.catch (.fail 1 []) 1 .num .num) .num }] = true := by decide

/-- The effects of a `defer` count. -/
theorem deferred_needed : Needed { deferred := false }
  [{ body := .defer false (.act 1) .num }] :=
  needed (ns := [0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 1], body := .defer false (.act 1) .num }] = true := by decide

/-- A task sets a variable to a function that does more than the type of the variable says. -/
theorem sets_needed : Needed { sets := false }
  [{ needs := [.one 0], body := (.new (some (.fn .int [] [])) (.clos .int .num)
    (.bind none (.nurs false (.spawn 0 (.set (.var 0) (.clos .int (.act 1))))) (.bind none (.get (.var 1)) (.app (.var 0))))) }] :=
  needed (ns := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0, .one 1], body := (.new (some (.fn .int [.one 1] [])) (.clos .int .num)
    (.bind none (.nurs false (.spawn 0 (.set (.var 0) (.clos .int (.act 1))))) (.bind none (.get (.var 1)) (.app (.var 0))))) }] = true := by decide

/-- `f` waits in the function that it was given to, which says `needs f` and not `await f`. -/
theorem waits_needed : Needed { waits := false }
  [{ needs := [.one 0], body := .call 1 (.clos .int (.act 0)) .num },
    { p := { ty := .fn .int [] [], open_ := true }, needs := [.par 0 false], body := .app (.var 0) }] :=
  needed (ns := [0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .call 1 (.clos .int (.act 0)) .num },
    { p := { ty := .fn .int [] [], open_ := true }, needs := [.par 0 true], body := .app (.var 0) }] = true := by decide

/-- The parameter's type says that the function does nothing, and a task of the callee calls it. -/
theorem hands_needed : Needed { hands := false }
  [{ needs := [.one 0, .one 1], body := .call 1 (.clos .int (.act 1)) .num },
    { p := { ty := .fn .int [] [] }, needs := [.one 0], body := .nurs false (.spawn 0 (.app (.var 0))) }] :=
  needed (ns := [0, 0, 0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0, .one 1], body := .call 1 (.clos .int (.act 1)) .num },
    { p := { ty := .fn .int [] [], open_ := true }, needs := [.one 0, .par 0 false], body := .nurs false (.spawn 0 (.app (.var 0))) }] = true := by decide

/-- A closure may run where the nursery is no longer, so it cannot spawn into it. -/
theorem outside_needed : Needed { outside := false }
  [{ needs := [.one 0], body := .nurs false (.bind none (.clos .int (.spawn 0 .num)) (.app (.var 0))) }] :=
  needed (ns := [0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .nurs false (.bind none (.clos .int (.nurs false (.spawn 0 .num))) (.app (.var 0))) }] = true := by decide

/-- A `return` in the block of a nursery returns from the function. -/
theorem returns_needed : Needed { returns := false }
  [{ needs := [.one 0], body := .bind none (.call 1 .num .num) (.app (.var 0)) },
    { ret := .fn .int [] [], needs := [.one 0], body := .nurs false (.ret .num) }] :=
  needed (ns := [0, 0, 0, 0, 0, 0]) (by decide)
example : accepted {}
  [{ needs := [.one 0], body := .bind none (.call 1 .num .num) (.app (.var 0)) },
    { ret := .fn .int [] [], needs := [.one 0], body := .nurs false (.bind none (.clos .int .num) (.ret (.var 0))) }] = true := by decide

#print axioms honest
#print axioms never_stuck
end Tasks
