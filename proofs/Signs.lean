/-
  Signs.lean: A FUNCTION NEVER DOES MORE THAN ITS SIGNATURE SAYS.

  `needs` and `fails` are clauses that callers trust. They may name a parameter (`needs { f }`,
  `fails f`) or a method of a type parameter (`needs { s.draw }`), and then stand for what that does
  in the call at hand. Here programs run and leave a trace: every effect, and every call with what
  happened while it was active. The theorem `honest` says of the whole trace of an accepted program,
  finished or not, that every call of a function kept to its clauses, filled in with what that call
  was given.

  `eval` runs a program and `infer` is the checker, and both compute. So every hole that this
  language can say is an example below: the rules refuse the program, they accept it with the one rule
  switched off, and then its run breaks the claim or stops at a value of the wrong type.

  In the core: functions as parameters, with and without `needs` in their type; closures that hold
  variables and places, handed on, chosen by an `if`, named by a `let`, and called; functions by name
  in pairs, boxes, variables, results and errors; `mut` parameters; types that say more where a value
  moves; type parameters for values, errors and functions; interfaces, two bounds with one method
  name, errors that a call decides, and `dyn`; `fail`, `catch` with and without `_`, unions, also of
  two parameters for one error; early `return` in functions and closures; recursion; `suspend` as
  an effect, with `await f` and `await s.get`; and a parameter with a limit that a clause names, which
  costs a caller what it gives, handed on under `f` and `await f`, directly and in a closure.

  Written in another way: every function has two parameters, and a method has `self` and one more.
  Failures pass on by themselves, so there is no `try`, and a missing `await` is no error. An effect is a
  number: that `io` covers `io.term` is left out. Type arguments are written, not inferred. Functions,
  interfaces and `impl`s are found by number, so the order of declarations plays no part.

  Left out: contracts, traps, tasks (see Tasks.lean), foreign calls, loops, `defer`, linear values and holds, `iter fn`
  and `access fn`, constants, the rule on frames that makes a call need `alloc`, a parameter that is
  named like an effect, a named parameter that is assigned to or lent as `mut`, `needs { s }`, and patterns that are not written with their enum. A function
  value that is looked at counts as one of any function type.

  `tools/core.py` has random programs judged by `Prog.ok real` and by `wave check`. These differences are known.
  The checker refuses, and the core does not:
  - a `fnptr` where another `fnptr` type is wanted, also when the value does less;
  - a struct with two interfaces that both have a method of the name that is called;
  - `bad[i64]` and `bad[string]` in one union, also when no pattern names `bad`;
  - the call of a function that is still in a `box`, and a type parameter that nobody declared.
  The core refuses, and the checker does not:
  - a `var` that holds a named parameter with a limit, then called: the checker counts it as the parameter, and the core
    the whole limit, as it does for one that is put into a box, a pair or an enum;
  - a clause that names a `mut` parameter, which adds nothing to what its type says;
  - `fails q` in an `impl` whose interface does not say it, since nobody then gives it a `q` that fails;
  - a pattern of an enum without type parameters beside an error `e` that is a type parameter;
  - a `fnptr` as a parameter that leaves its `needs` open. The checker takes one, and refuses to store it;
  - a struct or a number as an error. `core.py` hands it to the core as an enum that no pattern names;
  - what the two sides of an `if` do, where it is written in another order or twice.
-/
namespace Signs

/-! ## Types and clauses -/

abbrev Atom := Nat
/-- The effect `suspend`. Every other number is one more effect, such as `alloc` or `io.term`. -/
def pause : Atom := 0

/-- What stands in `needs`. A name means something inside the function that has it, and in its closures. -/
inductive Need where
  | atom (a : Atom)
  | par (p : Nat) (w : Bool)               -- `f`, or `await f`: what the `p`th parameter does
  | meth (s m : Nat) (w : Bool)            -- `s.get`, or `await s.get`
  /-- What the `p`th parameter does, inside its function, where its type has the limit `l` and the clause names it. No
  clause says it: `f` covers it, and so do the effects of `l`. -/
  | lim (p : Nat) (w : Bool) (l : List Atom)
deriving DecidableEq

def Need.waits : Need → Bool
  | .atom a => a == pause | .par _ w => w | .meth _ _ w => w | .lim _ w l => w && l.contains pause
def Need.isAtom : Need → Bool
  | .atom _ => true | .par _ _ => false | .meth _ _ _ => false | .lim _ _ _ => false
/-- `await f` allows all that `f` does. -/
def Need.covers : Need → Need → Bool
  | .atom a, .atom b => a == b
  | .par p w, .par q v => p == q && (w || !v)
  | .meth s m w, .meth t n v => s == t && m == n && (w || !v)
  | .par p w, .lim q v _ => p == q && (w || !v)
  | .lim p w l, .lim q v k => p == q && (w || !v) && l == k
  | _, _ => false
/-- What no name covers is measured by its limit, as `beyond` in src/check.rs does it. -/
def Need.under (ms : List Need) : Need → Bool
  | .lim _ _ l => l.all fun a => ms.any fun m => m.covers (.atom a)
  | .atom _ => false | .par _ _ => false | .meth _ _ _ => false
def within (ns ms : List Need) : Bool := ns.all fun n => (ms.any fun m => m.covers n) || n.under ms
def atoms : List Need → List Atom :=
  List.filterMap fun | .atom a => some a | .par _ _ => none | .meth _ _ _ => none | .lim _ _ _ => none

inductive Ty where
  | int
  | data (n : Nat)                         -- a struct with methods
  | dyn (i : Nat)
  | tag (n : Nat) (t : Ty)                 -- `bad[t]`, an enum that may be an error
  | tv (s : Nat)
  | pair (a b : Ty)
  | box (a : Ty)
  /-- `fn(p, q) -> r fails fs needs ns`, or `fnptr`, which holds no closure and may be stored. -/
  | fn (ptr : Bool) (p q r : Ty) (fs : Ty) (ns : List Need)
  | never | or (a b : Ty)                  -- none, and a union of errors
  | lk (p : Nat)                           -- `fails f`
  | lm (s m : Nat)                         -- `fails s.get`
deriving DecidableEq

namespace Ty
def sub (d : List Ty) : Ty → Ty
  | .tv s => (d[s]?).getD .never
  | .tag n t => .tag n (t.sub d)
  | .pair a b => .pair (a.sub d) (b.sub d)
  | .box a => .box (a.sub d)
  | .fn k p q r fs ns => .fn k (p.sub d) (q.sub d) (r.sub d) (fs.sub d) ns
  | .or a b => .or (a.sub d) (b.sub d)
  | .int => .int | .data n => .data n | .dyn i => .dyn i | .never => .never | .lk p => .lk p | .lm s m => .lm s m
/-- The errors of a union. -/
def errs : Ty → List Ty
  | .never => [] | .or a b => a.errs ++ b.errs | t => [t]
def all : List Ty → Ty
  | [] => .never | t :: l => .or t (all l)
/-- It names no parameter, so it means the same everywhere. -/
def known : Ty → Bool
  | .tag _ t => t.known | .pair a b => a.known && b.known | .box a => a.known | .or a b => a.known && b.known
  | .fn _ p q r fs ns => p.known && q.known && r.known && fs.known && ns.all Need.isAtom
  | .lk _ => false | .lm _ _ => false | _ => true
/-- Its values may be put into others, given back, and stand for a type parameter. -/
def stored : Ty → Bool
  | .tag _ t => t.stored | .pair a b => a.stored && b.stored | .box a => a.stored | .or a b => a.stored && b.stored
  | .fn k p q r fs ns => k && p.known && q.known && r.known && fs.known && ns.all Need.isAtom
  | .lk _ => false | .lm _ _ => false | _ => true
/-- It holds no type parameter. -/
def closed : Ty → Bool
  | .tv _ => false
  | .tag _ t => t.closed | .pair a b => a.closed && b.closed | .box a => a.closed | .or a b => a.closed && b.closed
  | .fn _ p q r fs _ => p.closed && q.closed && r.closed && fs.closed
  | _ => true
def peel : Ty → Ty
  | .box a => a.peel | t => t
/-- A value that is put away no longer stands under the name of a parameter, only under its limit. -/
def forget : Ty → Ty
  | .fn k p q r fs ns => .fn k p q r fs (ns.flatMap fun
      | .lim _ _ l => l.map .atom | .atom a => [.atom a] | .par p w => [.par p w] | .meth s m w => [.meth s m w])
  | t => t
end Ty
def fewer (a b : List Ty) : Bool := a.all b.contains

/-! ## Programs -/

inductive E where
  | num (k : Nat) | var (x : Nat)          -- 0 is the variable declared last
  | data (n : Nat)
  | act (a : Atom)                         -- something with this effect: `term.print("x")`, or a wait
  | tag (n : Nat) (e : E)
  | pair (a b : E) | fst (e : E) | snd (e : E) | box (e : E)
  | bind (t : Option Ty) (e b : E)         -- `let x: t = e`, then `b`
  | new (t : Option Ty) (e b : E)          -- `var x: t = e`, then `b`
  | set (x : Nat) (e : E)
  | ite (c a b : E)
  | name (f : Nat)                         -- a function by its name
  | clos (p q : Ty) (r : Option Ty) (b : E)   -- `fn(x: p, y: q) { b }`; without `r` the first `return` decides, or else the end
  | call (f : Nat) (ts : List Ty) (a b : E)   -- `f[ts](a, b)`
  | app (f a b : E)                        -- calls a function value
  | dyn (i : Nat) (e : E)
  | meth (i : Nat) (ts : List Ty) (a b : E)   -- `get[ts](a, b)`, the method of interface `i`
  | fail (e : E) | ret (e : E)
  | catch (e : E) (n : Nat) (a b : E)      -- `e catch x { match x { n(v) => a, _ => b } }`
  | only (e : E) (n : Nat) (a : E)         -- the same without `_`

structure Param where
  lent : Bool := false
  ty : Ty := .int
  /-- A function type without `needs`. -/
  open_ : Bool := false
deriving DecidableEq

/-- `fn f[s: bounds](p, q) -> ret fails fails needs needs { body }`. -/
structure Fn where
  bounds : List (List Nat) := []
  p : Param := {}
  q : Param := {}
  ret : Ty := .int
  fails : List Ty := []
  needs : List Need := []
  body : E

/-- One method. `name` is what it is called, and the first parameter is `self`. -/
structure Iface where
  name : Nat
  tvs : Nat := 0
  q : Param := {}
  ret : Ty := .int
  fails : List Ty := []
  needs : List Need := []

inductive Key where
  | data (n : Nat) | dyn (i : Nat)
deriving DecidableEq

structure Prog where
  fns : List Fn
  ifs : List Iface := []
  impls : List ((Key × Nat) × Nat) := []   -- a type, an interface and the function that does it

def Prog.impl (P : Prog) (k : Key) (i : Nat) : Option Nat := (P.impls.find? fun x => x.1 == (k, i)).map (·.2)
def Prog.named (P : Prog) (i m : Nat) : Bool := (P.ifs[i]?).any fun I => I.name == m
def Fn.par (F : Fn) (p : Nat) : Param := if p = 0 then F.p else F.q
/-- The limit of the `p`th parameter: what its type says at most, where it says it. -/
def Fn.limit (F : Fn) (p : Nat) : Option (List Atom) :=
  if (F.par p).open_ then none else match (F.par p).ty with
    | .fn _ _ _ _ _ ns => some (atoms ns) | _ => none
def Fn.bound (F : Fn) (s : Nat) : List Nat := (F.bounds[s]?).getD []

/-- What a method does and fails with by itself, whatever it is given and whatever the call decides. -/
def ownNs (ns : List Need) : List Need := ns.filter Need.isAtom
def ownFs (fs : List Ty) : List Ty := fs.filter fun t => t.stored && t.closed

/-! ## Running

  A run says what happened. A call that has not ended yet has the result `more`. -/

mutual
inductive Val where
  | num (k : Nat) | data (n : Nat) | dyn (i n : Nat) | tag (n : Nat) (v : Val) | pair (a b : Val)
  | name (f : Nat)
  /-- A closure, with the call of `f` in which it was written: its type arguments and arguments. -/
  | clos (f : Nat) (d : List Ty) (a b : Val) (env : Env) (p q : Ty) (r : Option Ty) (body : E)
inductive Env where
  | nil | val (v : Val) (env : Env) | loc (l : Nat) (env : Env)
end
inductive Slot where
  | val (v : Val) | loc (l : Nat)
def Env.get : Env → Nat → Option Slot
  | .nil, _ => none
  | .val v _, 0 => some (.val v) | .loc l _, 0 => some (.loc l)
  | .val _ e, x + 1 => e.get x | .loc _ e, x + 1 => e.get x
def Env.put : Slot → Env → Env
  | .val v, e => .val v e | .loc l, e => .loc l e

inductive Out where
  | ok (v : Val) | err (v : Val) | ret (v : Val)
  | stuck                                  -- a value is not what its type says
  | more                                   -- the run was watched up to here

/-- A call: the function it is made in, and what that was given. -/
structure Ctx where
  f : Nat
  d : List Ty := []
  a : Val := .num 0
  b : Val := .num 0
def Ctx.arg (c : Ctx) (p : Nat) : Val := if p = 0 then c.a else c.b

inductive Who where
  | fn (c : Ctx)                           -- a function with a signature
  | val (v : Val)                          -- a function value
  | meth (i : Nat) (v : Val) (g : Nat)     -- the method of `i` for `v`, which is the function `g`
/-- What happened, in order. A call holds what happened while it was active. -/
inductive Tr where
  | nil
  | act (a : Atom) (rest : Tr)
  | call (w : Who) (out : Out) (inside rest : Tr)
def Tr.app : Tr → Tr → Tr
  | .nil, u => u | .act a t, u => .act a (t.app u) | .call w o i t, u => .call w o i (t.app u)

structure Res where
  tr : Tr := .nil
  out : Out
  heap : List Val
def Res.andThen (r : Res) (k : Val → List Val → Res) : Res :=
  match r.out with
  | .ok v => let s := k v r.heap; ⟨r.tr.app s.tr, s.out, s.heap⟩
  | o => ⟨r.tr, o, r.heap⟩
/-- A call around `r`, which `return` leaves. -/
def Out.leave : Out → Out
  | .ret v => .ok v | o => o
def Res.in (r : Res) (w : Who) : Res := ⟨.call w r.out.leave r.tr .nil, r.out.leave, r.heap⟩

/-- The function that does `i` for `v`. -/
def Prog.find (P : Prog) (i : Nat) : Val → Option Nat
  | .data n => P.impl (.data n) i
  | .dyn j n => if i = j then P.impl (.data n) i else P.impl (.dyn j) i
  | _ => none

/-- What such a function gets: what is inside a `dyn` has its own type again. -/
def Val.self (i : Nat) : Val → Val
  | .dyn j n => if i = j then .data n else .dyn j n
  | v => v

/-- A place that is lent. -/
def place (lent : Bool) (env : Env) : E → Option Slot
  | .var x => if lent then env.get x else none
  | _ => none

/-- What evaluates an expression, for one step less. -/
abbrev Run := Ctx → Env → List Val → E → Res
/-- An argument. A place that is lent gives no value. -/
def given (run : Run) (c : Ctx) (env : Env) (h : List Val) (lent : Bool) (e : E) : Res :=
  if lent then (match place lent env e with | some (.loc _) => ⟨.nil, .ok (.num 0), h⟩ | _ => ⟨.nil, .stuck, h⟩) else run c env h e
def enter (P : Prog) (run : Run) (c : Ctx) (s t : Slot) (h : List Val) : Res :=
  match P.fns[c.f]? with
  | some F => (run c (.put s (.put t .nil)) h F.body).in (.fn c)
  | none => ⟨.nil, .stuck, h⟩
def apply (P : Prog) (run : Run) (u v w : Val) (h : List Val) : Res :=
  match u with
  | .name f => (enter P run ⟨f, [], v, w⟩ (.val v) (.val w) h).in (.val u)
  | .clos f d a b env _ _ _ e => (run ⟨f, d, a, b⟩ (.val v (.val w env)) h e).in (.val u)
  | _ => ⟨.nil, .stuck, h⟩

def eval (P : Prog) : Nat → Ctx → Env → List Val → E → Res
  | 0, _, _, h, _ => ⟨.nil, .more, h⟩
  | n + 1, c, env, h, e =>
    let ok := fun v h => (⟨.nil, .ok v, h⟩ : Res)
    let stuck := (⟨.nil, .stuck, h⟩ : Res)
    match e with
    | .num k => ok (.num k) h
    | .data k => ok (.data k) h
    | .name f => ok (.name f) h
    | .clos p q r b => ok (.clos c.f c.d c.a c.b env p q r b) h
    | .act a => ⟨.act a .nil, .ok (.num 0), h⟩
    | .var x => match env.get x with
      | some (.val v) => ok v h
      | some (.loc l) => match h[l]? with | some v => ok v h | none => stuck
      | none => stuck
    | .tag k e => (eval P n c env h e).andThen fun v h => ok (.tag k v) h
    | .box e => eval P n c env h e
    | .pair a b => (eval P n c env h a).andThen fun v h => (eval P n c env h b).andThen fun w h => ok (.pair v w) h
    | .fst e => (eval P n c env h e).andThen fun v h => match v with | .pair a _ => ok a h | _ => ⟨.nil, .stuck, h⟩
    | .snd e => (eval P n c env h e).andThen fun v h => match v with | .pair _ b => ok b h | _ => ⟨.nil, .stuck, h⟩
    | .bind _ e b => (eval P n c env h e).andThen fun v h => eval P n c (.val v env) h b
    | .new _ e b => (eval P n c env h e).andThen fun v h => eval P n c (.loc h.length env) (h ++ [v]) b
    | .set x e => (eval P n c env h e).andThen fun v h => match env.get x with
      | some (.loc l) => ok (.num 0) (h.set l v)
      | _ => ⟨.nil, .stuck, h⟩
    | .ite q a b => (eval P n c env h q).andThen fun v h => match v with
      | .num k => if k = 0 then eval P n c env h b else eval P n c env h a
      | _ => ⟨.nil, .stuck, h⟩
    | .call f ts a b => match P.fns[f]? with
      | none => stuck
      | some F => (given (eval P n) c env h F.p.lent a).andThen fun v h => (given (eval P n) c env h F.q.lent b).andThen fun w h =>
          enter P (eval P n) ⟨f, ts.map (·.sub c.d), v, w⟩ (((place F.p.lent env a).getD (.val v))) ((place F.q.lent env b).getD (.val w)) h
    | .app f a b => (eval P n c env h f).andThen fun u h => (eval P n c env h a).andThen fun v h =>
        (eval P n c env h b).andThen fun w h => apply P (eval P n) u v w h
    | .dyn i e => (eval P n c env h e).andThen fun v h => match v with
      | .data k => ok (.dyn i k) h
      | _ => ⟨.nil, .stuck, h⟩
    | .meth i ts a b => (eval P n c env h a).andThen fun v h => (eval P n c env h b).andThen fun w h => match P.find i v with
      | some g => (enter P (eval P n) ⟨g, ts.map (·.sub c.d), v.self i, w⟩ (.val (v.self i)) (.val w) h).in (.meth i v g)
      | none => ⟨.nil, .stuck, h⟩
    | .fail e => (eval P n c env h e).andThen fun v h => ⟨.nil, .err v, h⟩
    | .ret e => (eval P n c env h e).andThen fun v h => ⟨.nil, .ret v, h⟩
    | .catch e k a b =>
      let r := eval P n c env h e
      match r.out with
      | .err v =>
        let s := match v with
          | .tag m w => if m = k then eval P n c (.val w env) r.heap a else eval P n c env r.heap b
          | _ => eval P n c env r.heap b
        ⟨r.tr.app s.tr, s.out, s.heap⟩
      | _ => r
    | .only e k a =>
      let r := eval P n c env h e
      match r.out with
      | .err v =>
        let s := match v with
          | .tag m w => if m = k then eval P n c (.val w env) r.heap a else ⟨.nil, .stuck, r.heap⟩
          | _ => ⟨.nil, .stuck, r.heap⟩
        ⟨r.tr.app s.tr, s.out, s.heap⟩
      | _ => r

/-! ## The rules: those of src/check.rs

  Each may be switched off, to see that a program goes wrong without it. -/

structure Rules where
  handed : Bool := true      -- a function handed on does no more than the parameter's type says
  written : Bool := true     -- also where the clause names a parameter whose type has `needs`
  boxed : Bool := true       -- also a function in a box
  moved : Bool := true       -- also where a `return`, a `let` or an assignment takes it
  branch : Bool := true      -- what an `if` gives does what either side does
  exact : Bool := true       -- a place that is lent as `mut` has exactly the parameter's type
  early : Bool := true       -- each `return` of a closure gives what its first one gives
  handedM : Bool := true     -- what a method is given counts by itself
  oneName : Bool := true     -- no clause names a method that two interfaces of the type have
  decided : Bool := true     -- an error that the call of a method decides counts by itself
  noDyn : Bool := true       -- a `dyn` has no `impl`
  oneTag : Bool := true      -- a pattern stands for one type
  openTag : Bool := true     -- and for none that a type parameter may stand for
  allTags : Bool := true     -- a match without `_` covers every error
  asked : Bool := true       -- an implementation says that what it is given may pause or fail, as the interface does
  kept : Bool := true        -- of what a named parameter is given, `f` leaves out `suspend` alone, so `await g` stays
def real : Rules := {}

/-- Whether a `t` can stand where a `u` is wanted. `full := false` forgets what a function does. -/
def Ty.le (full : Bool) : Ty → Ty → Bool
  | .never, _ => true
  | .fn k p q r fs ns, .fn k' p' q' r' fs' ns' => (k || !k') && p == p' && q == q' && r == r' && (!full || (fewer fs.errs fs'.errs && within ns ns'))
  | .box a, u => .box a == u || a.le full u
  | t, u => t == u

/-- What a piece of code fails with, needs, and gives by `return`, the first one first. -/
structure Did where
  fs : List Ty := []
  ns : List Need := []
  rets : List Ty := []
def Did.with (a b : Did) : Did := ⟨a.fs ++ b.fs, a.ns ++ b.ns, a.rets ++ b.rets⟩

/-- A variable: whether it is a place that can change, and its type. -/
abbrev Var := Bool × Ty

/-- What the clause `f` passes on of what `f` is given, and with `w` what `await f` does: all of it. Whether it pauses is
in the clause beside, where `suspend` stands if the limit has it. -/
def charge (r : Rules) (w : Bool) (ns : List Need) : List Need :=
  ns.filter fun n => w || if r.kept then n != .atom pause else !n.waits
/-- What a parameter with a limit does inside, where the clause names it: it pauses as the limit does, and all else is
under its name, so a caller pays only for what it gives. -/
def limited (F : Fn) (p : Nat) (ns : List Need) : List Need :=
  if F.needs.contains (.par p false) || F.needs.contains (.par p true) then
    (if (atoms ns).contains pause then [.atom pause] else [])
      ++ [.lim p (F.needs.contains (.par p true) && (atoms ns).contains pause) (atoms ns)]
  else ns

/-- What the body of `F` knows of its `p`th parameter. -/
def Fn.inside (F : Fn) (p : Nat) : Var :=
  let a := F.par p
  (a.lent, match a.ty with
    | .fn k t u r fs ns => .fn k t u r (if F.fails.contains (.lk p) then .or fs (.lk p) else fs) (if a.open_ then [.par p (F.needs.contains (.par p true))]
        else limited F p ns)
    | t => t)

/-- What the argument for the `p`th parameter may be, where a clause with `fails` and `needs` names it or not. -/
def Param.takes (r : Rules) (a : Param) (p : Nat) (fails : List Ty) (needs : List Need) (ts : List Ty) (got : Ty) : Ty :=
  match a.ty.sub ts, got.peel with
  | .fn k t u v fs ns, .fn _ _ _ _ fs' ns' =>
    let named := needs.any fun n => n.covers (.par p false)
    .fn k t u v (if fails.contains (.lk p) then .or fs fs' else fs)
      (if named && (a.open_ || !r.written) then ns'.filter (fun n => needs.contains (.par p true) || !n.waits) else ns)
  | t, _ => t

def Ty.isBox : Ty → Bool
  | .box _ => true | _ => false
/-- Whether an argument of type `got` may be handed over, and what it does counts for the caller. -/
def passes (r : Rules) (a : Param) (p : Nat) (fails : List Ty) (needs : List Need) (ts : List Ty) (got : Ty) : Bool :=
  got.le (r.handed && (r.boxed || !got.isBox)) (a.takes r p fails needs ts got)
def Ty.does (t : Ty) : List Need × List Ty :=
  match t.peel with
  | .fn _ _ _ _ fs ns => (ns, fs.errs) | _ => ([], [])

/-- The interfaces of a type parameter that have a method `m`. -/
def Prog.having (P : Prog) (bound : List Nat) (m : Nat) : List Nat := bound.filter (P.named · m)
def Prog.methWaits (P : Prog) (bound : List Nat) (m : Nat) : Bool :=
  (P.having bound m).any fun i => (P.ifs[i]?).any fun I => (ownNs I.needs).any Need.waits

/-- What `s.m` in the clauses of a function stands for in a call from `C`, where `t` stands for `s`. -/
def behind (P : Prog) (C : Fn) (bound : List Nat) (t : Ty) (m : Nat) : List Need × List Ty :=
  match t with
  | .tv s => ([.meth s m (P.methWaits (C.bound s) m)], [.lm s m])
  | .data n => match (P.having bound m).head? with
    | some i => match (P.impl (.data n) i).bind (P.fns[·]?) with
      | some F => (ownNs F.needs, ownFs F.fails)
      | none => ([], [])
    | none => ([], [])
  | .dyn j => match P.ifs[j]? with
    | some I => if I.name = m then (ownNs I.needs, ownFs I.fails) else ([], [])
    | none => ([], [])
  | _ => ([], [])

/-- What a call needs, and fails with. `a` and `b` are the types of what is given. -/
def needsOf (r : Rules) (P : Prog) (C F : Fn) (ts : List Ty) (a b : Ty) : List Need :=
  F.needs.flatMap fun
    | .atom x => [.atom x]
    | .par p w => charge r w (if p = 0 then a else b).does.1
    | .meth s m _ => (behind P C (F.bound s) ((Ty.tv s).sub ts) m).1
    | .lim _ _ _ => []
def failsOf (P : Prog) (C F : Fn) (ts : List Ty) (a b : Ty) : List Ty :=
  F.fails.flatMap fun
    | .lk p => (if p = 0 then a else b).does.2
    | .lm s m => (behind P C (F.bound s) ((Ty.tv s).sub ts) m).2
    | t => (t.sub ts).errs

def meets (r : Rules) (P : Prog) (C : Fn) (t : Ty) (i : Nat) : Bool :=
  match t with
  | .tv s => (C.bound s).contains i
  | .data n => (P.impl (.data n) i).isSome
  | .dyn j => i == j || !r.noDyn && (P.impl (.dyn j) i).isSome
  | _ => false
def typesOk (r : Rules) (P : Prog) (C : Fn) (ts : List Ty) (bounds : List (List Nat)) : Bool :=
  ts.length == bounds.length && ts.all Ty.stored && (ts.zip bounds).all fun x => x.2.all (meets r P C x.1)

/-- What the arm for `n` gets, and whether the pattern is allowed. `rest` says that there is an arm for the others. -/
def armOf (r : Rules) (rest : Bool) (n : Nat) (fs : List Ty) : Option Ty :=
  match fs.findSome? (fun | .tag m t => if m = n then some t else none | _ => none) with
  | none => none
  | some t =>
    let fine := fs.all fun
      | .tag m u => if m = n then !r.oneTag || t == u else rest || !r.allTags
      | _ => if rest then !r.openTag else !r.allTags
    if fine then some t else none

def Ty.join (r : Rules) : Ty → Ty → Option Ty
  | .never, u => some u
  | .fn k p q v fs ns, u => match u with
    | .fn k' p' q' v' fs' ns' => if p = p' ∧ q = q' ∧ v = v'
        then some (if r.branch then .fn (k && k') p q v (.or fs fs') (ns ++ ns') else .fn (k && k') p q v fs ns) else none
    | .never => some (.fn k p q v fs ns)
    | _ => none
  | t, u => if u.le true t then some t else none

/-- A function that is used as a value: nothing in its clauses depends on who calls it. -/
def Fn.plain (F : Fn) : Bool :=
  F.bounds.isEmpty && !F.p.lent && !F.q.lent && F.needs.all Need.isAtom && F.fails.all Ty.stored
  && F.p.ty.closed && F.q.ty.closed && F.ret.closed && F.fails.all Ty.closed

/-- What the call of a method for a `t` needs and fails with, without what it is given. -/
def ownOf (r : Rules) (P : Prog) (F : Fn) (i : Nat) (I : Iface) (ts : List Ty) (t : Ty) : Option (List Need × List Ty) :=
  let all := (I.fails.filter Ty.stored).flatMap fun t => (t.sub ts).errs
  match t.peel with
  | .tv s => if (F.bound s).contains i then
      let n := Need.meth s I.name (P.methWaits (F.bound s) I.name)
      some (if F.needs.any (·.covers n) then [n] else ownNs I.needs,
        if F.fails.contains (.lm s I.name) then
          .lm s I.name :: (if r.decided then (I.fails.filter fun t => t.stored && !t.closed).flatMap fun t => (t.sub ts).errs else [])
        else all)
    else none
  | .data n => if (P.impl (.data n) i).isSome then some (ownNs I.needs, all) else none
  | .dyn j => if meets r P F (.dyn j) i then some (ownNs I.needs, all) else none
  | _ => none

/-- The type of `e` in the body of `F`, and what it did. -/
def infer (r : Rules) (P : Prog) (F : Fn) : List Var → E → Option (Ty × Did)
  | _, .num _ => some (.int, {})
  | _, .data n => some (.data n, {})
  | _, .act a => some (.int, { ns := [.atom a] })
  | g, .var x => match g[x]? with | some v => some (v.2, {}) | none => none
  | g, .tag n e => match infer r P F g e with
    | some (t, d) => if t.forget.stored then some (.tag n t.forget, d) else none
    | none => none
  | g, .pair a b => match infer r P F g a, infer r P F g b with
    | some (t, d), some (u, d') => if t.forget.stored && u.forget.stored then some (.pair t.forget u.forget, d.with d') else none
    | _, _ => none
  | g, .fst e => match infer r P F g e with
    | some (.pair t _, d) => some (t, d) | _ => none
  | g, .snd e => match infer r P F g e with
    | some (.pair _ t, d) => some (t, d) | _ => none
  | g, .box e => match infer r P F g e with
    | some (t, d) => some (.box t.forget, d.with { ns := [.atom 1] }) | none => none
  | g, .bind t e b => match infer r P F g e with
    | some (u, d) =>
      let t := t.getD u
      if u.le r.moved t then match infer r P F ((false, t) :: g) b with
        | some (v, d') => some (v, d.with d') | none => none
      else none
    | none => none
  | g, .new t e b => match infer r P F g e with
    | some (u, d) =>
      let t := (t.getD u).forget
      if u.le r.moved t && t.stored then match infer r P F ((true, t) :: g) b with
        | some (v, d') => some (v, d.with d') | none => none
      else none
    | none => none
  | g, .set x e => match g[x]?, infer r P F g e with
    | some (true, t), some (u, d) => if u.le r.moved t then some (.int, d) else none
    | _, _ => none
  | g, .ite c a b => match infer r P F g c, infer r P F g a, infer r P F g b with
    | some (.int, d), some (t, d'), some (u, d'') => match t.join r u with
      | some v => some (v, (d.with d').with d'') | none => none
    | _, _, _ => none
  | _, .name f => match P.fns[f]? with
    | some G => if G.plain then some (.fn true G.p.ty G.q.ty G.ret (.all G.fails) G.needs, {}) else none
    | none => none
  | g, .clos p q v b => match infer r P F ((false, p) :: (false, q) :: g) b with
    | some (t, d) =>
      let u := (v.getD (d.rets.headD t)).forget
      if p.known && q.known && u.stored && t.le r.moved u && (!r.early || d.rets.all (·.le r.moved u)) then some (.fn false p q u (.all d.fs) d.ns,
          {}) else none
    | none => none
  | g, .app f a b => match infer r P F g f, infer r P F g a, infer r P F g b with
    | some (t, d), some (u, d'), some (v, d'') => match t.peel with
      | .fn _ p q w fs ns => if u.le (r.handed && (r.boxed || !u.isBox)) p && v.le (r.handed && (r.boxed || !v.isBox)) q
          then some (w, ((d.with d').with d'').with { fs := fs.errs, ns := ns }) else none
      | _ => none
    | _, _, _ => none
  | g, .call f ts a b => match P.fns[f]? with
    | some G => match (if G.p.lent then lend g a (G.p.ty.sub ts) else infer r P F g a), (if G.q.lent then lend g b (G.q.ty.sub ts) else infer r P F g b)
        with
      | some (t, d), some (u, d') =>
        if typesOk r P F ts G.bounds && passes r G.p 0 G.fails G.needs ts t && passes r G.q 1 G.fails G.needs ts u
        then some (G.ret.sub ts, (d.with d').with { fs := failsOf P F G ts t u, ns := needsOf r P F G ts t u }) else none
      | _, _ => none
    | none => none
  | g, .dyn i e => match infer r P F g e with
    | some (.data n, d) => if (P.impl (.data n) i).isSome then some (.dyn i, d.with { ns := [.atom 1] }) else none
    | _ => none
  | g, .meth i ts a b => match P.ifs[i]?, infer r P F g a, infer r P F g b with
    | some I, some (t, d), some (u, d') =>
      match ownOf r P F i I ts t with
      | some (ns, fs) =>
        if ts.length == I.tvs && ts.all Ty.stored && passes r I.q 1 I.fails I.needs ts u then
          let given := (I.needs.any fun n => n.covers (.par 1 false)) && r.handedM
          let waits := I.needs.any fun n => n.covers (.par 1 true)
          some (I.ret.sub ts, (d.with d').with {
            fs := fs ++ (if I.fails.contains (.lk 1) then u.does.2 else [])
            ns := ns ++ (if given then charge r waits u.does.1 else []) })
        else none
      | none => none
    | _, _, _ => none
  | g, .fail e => match infer r P F g e with
    | some (t, d) => if t.forget.stored then some (.never, d.with { fs := t.forget.errs }) else none
    | none => none
  | g, .ret e => match infer r P F g e with
    | some (t, d) => some (.never, d.with { rets := [t] }) | none => none
  | g, .catch e n a b => match infer r P F g e with
    | some (t, d) => match armOf r true n d.fs with
      | some w => match infer r P F ((false, w) :: g) a, infer r P F g b with
        | some (u, d'), some (v, d'') => match t.join r u with
          | some x => match x.join r v with
            | some y => some (y, (Did.with ⟨[], d.ns, d.rets⟩ d').with d'')
            | none => none
          | none => none
        | _, _ => none
      | none => none
    | none => none
  | g, .only e n a => match infer r P F g e with
    | some (t, d) => match armOf r false n d.fs with
      | some w => match infer r P F ((false, w) :: g) a with
        | some (u, d') => match t.join r u with
          | some x => some (x, Did.with ⟨[], d.ns, d.rets⟩ d')
          | none => none
        | none => none
      | none => none
    | none => none
where
  /-- `mut x`, for a parameter of type `t`. -/
  lend (g : List Var) (e : E) (t : Ty) : Option (Ty × Did) := match e with
    | .var x => match g[x]? with
      | some (true, u) => if if r.exact then u = t else t.le false u then some (.never, {}) else none
      | _ => none
    | _ => none

def Param.fine (a : Param) : Bool :=
  a.ty.known && (!a.lent || a.ty.stored) && (!a.open_ || match a.ty with | .fn false _ _ _ _ [] => true | _ => false)
def Param.isFn (a : Param) : Bool := !a.lent && match a.ty with | .fn _ _ _ _ _ _ => true | _ => false

/-- The function keeps what its signature says. -/
def Fn.ok (r : Rules) (P : Prog) (F : Fn) : Bool :=
  let one (s m : Nat) : Bool := let k := (P.having (F.bound s) m).length; k == 1 || !r.oneName && k != 0
  F.p.fine && F.q.fine && F.ret.stored
  && F.needs.all (fun | .atom _ => true | .par p _ => p < 2 && (F.par p).isFn | .meth s m _ => one s m | .lim _ _ _ => false)
  && F.fails.all (fun | .lk p => p < 2 && (F.par p).isFn | .lm s m => one s m | t => t.stored)
  && match infer r P F [F.inside 0, F.inside 1] F.body with
    | some (t, d) => t.le r.moved F.ret && d.rets.all (·.le r.moved F.ret) && fewer d.fs F.fails && within d.ns F.needs
    | none => false

def Iface.ok (I : Iface) : Bool :=
  I.q.fine && !I.q.lent && I.ret.stored
  && I.needs.all (fun | .atom _ => true | .par p _ => p == 1 && I.q.isFn | .meth _ _ _ => false | .lim _ _ _ => false)
  && I.fails.all (fun | .lk p => p == 1 && I.q.isFn | .lm _ _ => false | t => t.stored)

/-- The function that implements a method declares no more than the interface. -/
def Prog.implOk (r : Rules) (P : Prog) : (Key × Nat) × Nat → Bool
  | ((k, i), g) => match P.ifs[i]?, P.fns[g]? with
    | some I, some F =>
      F.bounds == List.replicate I.tvs [] && F.p == { ty := match k with | .data n => .data n | .dyn j => .dyn j } && F.q == I.q && F.ret == I.ret
      && fewer F.fails I.fails && within F.needs I.needs && (match k with | .data _ => true | .dyn _ => !r.noDyn)
      && (!r.asked || (!I.needs.contains (.par 1 true) || F.needs.contains (.par 1 true)) && (!I.fails.contains (.lk 1) || F.fails.contains (.lk 1)))
    | _, _ => false

/-- The checker accepts the program. -/
def Prog.ok (r : Rules) (P : Prog) : Bool :=
  P.fns.all (·.ok r P) && P.ifs.all Iface.ok && P.impls.all (P.implOk r)

/-! ## The claim -/

/-- Whether `v` is a value of type `t`, as far as a look at it can tell. -/
def Val.fits : Val → Ty → Bool
  | .num _, .int => true
  | .data n, .data m => n == m
  | .dyn i _, .dyn j => i == j
  | .tag n v, .tag m t => n == m && v.fits t
  | .pair v w, .pair t u => v.fits t && w.fits u
  | .name _, .fn _ _ _ _ _ _ => true
  | .clos .., .fn _ _ _ _ _ _ => true
  | v, .box t => v.fits t
  | v, .or t u => v.fits t || v.fits u
  | _, _ => false

/-- In the call `c`, the method `m` of `s` is the one that `g` does for `v`, by the interface `i`. -/
def Means (P : Prog) (c : Ctx) (s m i : Nat) (v : Val) (g : Nat) : Prop :=
  ∃ F t, P.fns[c.f]? = some F ∧ c.d[s]? = some t ∧ i ∈ F.bound s ∧ P.named i m = true ∧ v.fits t = true ∧ P.find i v = some g
/-- The effects of `g` itself, without `suspend` unless `w` says so. -/
def byItself (P : Prog) (w : Bool) (g : Nat) : List Need :=
  match P.fns[g]? with
  | some G => (ownNs G.needs).filter fun n => w || !n.waits
  | none => []

/-- The run never waits. -/
def Tr.still : Tr → Prop
  | .nil => True | .act a t => a ≠ pause ∧ t.still | .call _ _ i t => i.still ∧ t.still

/-- The limit of the `p`th parameter of the function that `c` calls. -/
def Prog.limit (P : Prog) (c : Ctx) (p : Nat) : Option (List Atom) := (P.fns[c.f]?).bind (·.limit p)

/-- The clause `needs ns` of the call `c`, filled in, allows everything in this run: each effect is named, or happens while
a parameter is called that is named, or is one that a method does by itself while that is called. A parameter that is
named without `await` may pause only if its limit does and `ns` says `suspend`. The third kind is what the body of a
function knows of such a parameter, and no clause has it: it stays within its limit besides. -/
def Allowed (P : Prog) (c : Ctx) : List Need → Tr → Prop
  | _, .nil => True
  | ns, .act a t => .atom a ∈ ns ∧ Allowed P c ns t
  | ns, .call w _ inside t =>
    (Allowed P c ns inside
      ∨ (∃ p b, .par p b ∈ ns ∧ w = .val (c.arg p)
          ∧ (b = true ∨ inside.still ∨ (.atom pause ∈ ns ∧ ∃ l, P.limit c p = some l ∧ pause ∈ l)))
      ∨ (∃ p b l, .lim p b l ∈ ns ∧ w = .val (c.arg p) ∧ P.limit c p = some l ∧ (b = true ∨ inside.still ∨ .atom pause ∈ ns)
          ∧ Allowed P c (l.map .atom) inside)
      ∨ (∃ s m b i v g, .meth s m b ∈ ns ∧ w = .meth i v g ∧ Means P c s m i v g ∧ Allowed P c (ns ++ byItself P b g) inside))
    ∧ Allowed P c ns t

/-- Somewhere in the run a call for which `who` holds ended in the failure `v`. -/
def Tr.failed (who : Who → Prop) (v : Val) : Tr → Prop
  | .nil => False | .act _ t => t.failed who v
  | .call w o i t => (who w ∧ o = .err v) ∨ i.failed who v ∨ t.failed who v

/-- The clause `fails fs` of the call `c`, filled in, allows the failure `v`: it is of a type in `fs`, or a parameter that is
named failed with it, or a method did that by itself. `is` says what it is to be of a type. -/
def Raised (P : Prog) (is : Val → Ty → Prop) (c : Ctx) (fs : List Ty) (run : Tr) (v : Val) : Prop :=
  (∃ t ∈ fs, t.stored = true ∧ is v (t.sub c.d))
  ∨ (∃ p, .lk p ∈ fs ∧ run.failed (· = .val (c.arg p)) v)
  ∨ (∃ s m i u g G t, .lm s m ∈ fs ∧ Means P c s m i u g ∧ run.failed (· = .meth i u g) v
      ∧ P.fns[g]? = some G ∧ t ∈ ownFs G.fails ∧ is v t)

/-- Every call of a function in the run keeps to the signature of that function, however deep it lies. -/
def Honest (P : Prog) : Tr → Prop
  | .nil => True
  | .act _ t => Honest P t
  | .call w o inside t => Honest P inside ∧ Honest P t ∧ match w with
    | .fn c => ∃ F, P.fns[c.f]? = some F ∧ Allowed P c F.needs inside ∧ ∀ v, o = .err v → Raised P (·.fits ·) c F.fails inside v
    | .val _ => True | .meth _ _ _ => True

/-- What the program does in `n` steps. Function 0 is `main`, which takes nothing that it could use. -/
def Prog.run (P : Prog) (n : Nat) : Res := enter P (eval P n) ⟨0, [], .num 0, .num 0⟩ (.val (.num 0)) (.val (.num 0)) []

/-! ### A run that breaks it -/

theorem atoms_still {l : List Atom} (h : pause ∉ l) : ∀ m ∈ l.map Need.atom, m.waits = false := by
  intro m hm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
  simpa [Need.waits] using fun x : z = pause => h (x ▸ hz)
def Tr.acts : Tr → List Atom
  | .nil => [] | .act a t => a :: t.acts | .call _ _ i t => i.acts ++ t.acts
/-- A function did what its clauses leave no room for, because they name no parameter and no method that could have done it. -/
def lies (P : Prog) : Tr → Bool
  | .nil => false
  | .act _ t => lies P t
  | .call w o i t => lies P i || lies P t || match w with
    | .fn c => match P.fns[c.f]? with
      | some F => (F.needs.all (!·.waits) && i.acts.contains pause)
        || (F.needs.all Need.isAtom && i.acts.any (fun a => !F.needs.contains (.atom a)))
        || (F.fails.all Ty.stored && match o with
          | .err v => F.fails.all fun t => !v.fits (t.sub c.d)
          | _ => false)
      | none => true
    | .val _ => false | .meth _ _ _ => false

theorem Allowed.acts {P c} : ∀ {t ns}, (∀ n ∈ ns, n.isAtom = true) → Allowed P c ns t → ∀ a ∈ t.acts, .atom a ∈ ns
  | .nil, _, _, _, _, h => by simp [Tr.acts] at h
  | .act b t, ns, hn, h, a, ha => by
    simp only [Tr.acts, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact Allowed.acts hn h.2 a ha
  | .call w o i t, ns, hn, h, a, ha => by
    simp only [Tr.acts, List.mem_append] at ha
    rcases ha with ha | ha
    · rcases h.1 with h | ⟨p, b, h, _⟩ | ⟨p, b, l, h, _⟩ | ⟨s, m, b, _, _, _, h, _⟩
      · exact Allowed.acts hn h a ha
      · exact absurd (hn _ h) (by simp [Need.isAtom])
      · exact absurd (hn _ h) (by simp [Need.isAtom])
      · exact absurd (hn _ h) (by simp [Need.isAtom])
    · exact Allowed.acts hn h.2 a ha

theorem Allowed.still {P c} : ∀ {t ns}, (∀ n ∈ ns, n.waits = false) → Allowed P c ns t → t.still
  | .nil, _, _, _ => trivial
  | .act a t, ns, hn, h => ⟨fun e => by simpa [Need.waits, e] using hn _ h.1, Allowed.still hn h.2⟩
  | .call w o i t, ns, hn, h => by
    refine ⟨?_, Allowed.still hn h.2⟩
    rcases h.1 with h | ⟨p, b, h, _, k⟩ | ⟨p, b, l, h, _, _, k, inner⟩ | ⟨s, m, b, _, _, g, h, _, _, k⟩
    · exact Allowed.still hn h
    · have x := hn _ h; simp only [Need.waits] at x; subst x
      rcases k with k | k | ⟨k, _⟩
      · cases k
      · exact k
      · exact absurd (hn _ k) (by simp [Need.waits])
    · have x := hn _ h
      by_cases z : pause ∈ l
      · have b0 : b = false := by cases b <;> simp_all [Need.waits]
        rcases k with k | k | k
        · simp [b0] at k
        · exact k
        · exact absurd (hn _ k) (by simp [Need.waits])
      · exact Allowed.still (atoms_still z) inner
    · have := hn _ h; simp only [Need.waits] at this; subst this
      refine Allowed.still ?_ k
      intro n hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hn _ hm
      · unfold byItself at hm; split at hm <;> simp_all
theorem Tr.still.acts : ∀ {t : Tr}, t.still → pause ∉ t.acts
  | .nil, _ => by simp [Tr.acts]
  | .act a t, h => by simp [Tr.acts, Ne.symm h.1, Tr.still.acts h.2]
  | .call _ _ i t, h => by simp [Tr.acts, Tr.still.acts h.1, Tr.still.acts h.2]

theorem lies_ok {P} : ∀ {t}, lies P t = true → ¬ Honest P t
  | .nil, h => by simp [lies] at h
  | .act _ t, h => fun k => lies_ok (t := t) h k
  | .call w o i t, h => by
    rintro ⟨h1, h2, h3⟩
    simp only [lies, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact lies_ok h h1
    · exact lies_ok h h2
    · cases w with
      | val => simp at h
      | meth => simp at h
      | fn c =>
        obtain ⟨F, hF, ha, hf⟩ := h3
        simp only [hF, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, List.all_eq_true] at h
        rcases h with (⟨hw, k⟩ | ⟨hp, a, h, n⟩) | ⟨hp, h⟩
        · exact absurd (by simpa using k) (Tr.still.acts (ha.still hw))
        · exact n (ha.acts hp a h)
        · cases o with
          | err v =>
            simp only [List.all_eq_true, Bool.not_eq_true'] at h
            rcases hf v rfl with ⟨t, ht, _, hv⟩ | ⟨p, ht, _⟩ | ⟨s, m, _, _, _, _, _, ht, _⟩
            · simp [h t ht] at hv
            · exact absurd (hp _ ht) (by simp [Ty.stored])
            · exact absurd (hp _ ht) (by simp [Ty.stored])
          | _ => simp at h

/-- The rules refuse `P`, without `r` they accept it, and then a run of `n` steps breaks the claim, or stops because a value
is not what its type says. -/
def Shown (P : Prog) (r : Rules) (n : Nat) : Bool :=
  !P.ok real && P.ok r && (lies P (P.run n).tr || match (P.run n).out with | .stuck => true | _ => false)
/-- The rules accept `P`, and it ends well. -/
def Good (P : Prog) (n : Nat) : Bool :=
  P.ok real && match (P.run n).out with | .ok _ => true | _ => false
/-- An effect other than `suspend` and `alloc`. -/
def term : Atom := 2

/-- `fn(i64, i64) -> i64 fails fs needs ns`. -/
def f0 (ns : List Need) : Ty := .fn false .int .int .int .never ns
def p0 (ns : List Need) : Ty := .fn true .int .int .int .never ns
def loud : Fn := { needs := [.atom term], body := .act term }
def quiet : Fn := { body := .num 0 }
def E.run (f : E) : E := .app f (.num 0) (.num 0)
/-- `fn pure(f: fn() needs {}) needs {} { f() }`. -/
def calls : Fn := { p := { ty := f0 [] }, body := .run (.var 0) }

/-! ### Every hole of the table in SPEC.md that this language can say

  `early2`, `twoTags`, `openTag` and `noArm` stop at a value of the wrong type; all others break the claim. -/

/-- A given function `f` handed on to a parameter whose type says less. -/
def handedOn : Prog := ⟨[{ needs := [.atom term], body := .call 1 [] (.name 3) (.num 0) },
  { p := { ty := f0 [], open_ := true }, needs := [.par 0 false], body := .call 2 [] (.var 0) (.num 0) }, calls, loud], [], []⟩
example : Shown handedOn { handed := false } 9 = true := by decide
/-- The same where the type of `f` says `needs {}` itself, and the clause names `f` too. -/
def writtenToo : Prog := ⟨[{ needs := [.atom term], body := .call 1 [] (.name 3) (.num 0) },
  { p := { ty := f0 [] }, needs := [.par 0 false], body := .call 2 [] (.var 0) (.num 0) }, calls, loud], [], []⟩
example : Shown writtenToo { written := false } 9 = true := by decide

/-- A function that waits, for a parameter that may not. -/
def waitsToo : Prog := ⟨[{ needs := [.atom pause], body := .call 1 [] (.clos .int .int none (.act pause)) (.num 0) },
  { p := { ty := f0 [], open_ := true }, needs := [.par 0 false], body := .run (.var 0) }], [], []⟩
example : Shown waitsToo { handed := false } 9 = true := by decide

/-- A function in a box. -/
def inBox : Prog := ⟨[{ needs := [.atom term, .atom 1], body := .call 1 [] (.box (.name 2)) (.num 0) }, calls, loud], [], []⟩
example : Shown inBox { boxed := false } 9 = true := by decide

/-- Given back by a function, at its end and by `return`; named by a `let` with a type; assigned. -/
def givenBack : Prog := ⟨[{ body := .run (.call 1 [] (.num 0) (.num 0)) }, { ret := p0 [], body := .name 2 }, loud], [], []⟩
def returned : Prog := ⟨[{ body := .run (.call 1 [] (.num 0) (.num 0)) }, { ret := p0 [], body := .ret (.name 2) }, loud], [], []⟩
def named : Prog := ⟨[{ body := .bind (some (p0 [])) (.name 1) (.run (.var 0)) }, loud], [], []⟩
def assigned : Prog := ⟨[{ body := .new none (.name 1) (.bind none (.set 0 (.name 2)) (.run (.var 1))) }, quiet, loud], [], []⟩
example : [givenBack, returned, named, assigned].all (Shown · { moved := false } 9) = true := by decide

/-- Chosen by an `if`. -/
def chosen : Prog := ⟨[{ body := .run (.ite (.num 0) (.name 1) (.name 2)) }, quiet, loud], [], []⟩
example : Shown chosen { branch := false } 9 = true := by decide

/-- A variable that holds a function, lent as `mut` to a parameter whose type allows more. -/
def lentMut : Prog := ⟨[{ body := .new none (.name 1) (.bind none (.call 3 [] (.var 0) (.num 0)) (.run (.var 1))) }, quiet, loud,
  { p := { lent := true, ty := p0 [.atom term] }, body := .set 0 (.name 2) }], [], []⟩
example : Shown lentMut { exact := false } 9 = true := by decide

/-- A `return` in a closure, with something else than the first one: a function that does more, and a value of another type. -/
def early : Prog := ⟨[{ body := .run (.run (.clos .int .int none
  (.bind none (.ite (.num 0) (.ret (.name 1)) (.ret (.name 2))) (.name 1)))) }, quiet, loud], [], []⟩
def early2 : Prog := ⟨[{ body := .run (.run (.clos .int .int none
  (.bind none (.ite (.num 0) (.ret (.name 1)) (.ret (.num 7))) (.name 1)))) }, quiet], [], []⟩
example : [early, early2].all (Shown · { early := false } 9) = true := by decide

/-- A function given to a method of a type parameter: `draw(x, f)`, in a function that names nothing but `s.draw`. -/
def toMethod : Prog := ⟨[{ body := .call 1 [.data 0] (.data 0) (.num 0) },
  { bounds := [[0]], p := { ty := .tv 0 }, needs := [.meth 0 5 false], body := .meth 0 [] (.var 0) (.name 3) },
  { p := { ty := .data 0 }, q := { ty := f0 [], open_ := true }, needs := [.par 1 false], body := .run (.var 1) }, loud],
  [{ name := 5, q := { ty := f0 [], open_ := true }, needs := [.par 1 false] }], [((.data 0, 0), 2)]⟩
example : Shown toMethod { handedM := false } 9 = true := by decide

/-- Two interfaces of `s` have a `draw`, and callers count the first. -/
def twoDraws : Prog := ⟨[{ body := .call 1 [.data 0] (.data 0) (.num 0) },
  { bounds := [[0, 1]], p := { ty := .tv 0 }, needs := [.meth 0 5 false], body := .call 2 [.tv 0] (.var 0) (.num 0) },
  { bounds := [[1]], p := { ty := .tv 0 }, needs := [.meth 0 5 false], body := .meth 1 [] (.var 0) (.num 0) },
  { quiet with p := { ty := .data 0 } }, { loud with p := { ty := .data 0 } }],
  [{ name := 5 }, { name := 5, needs := [.atom term] }], [((.data 0, 0), 3), ((.data 0, 1), 4)]⟩
example : Shown twoDraws { oneName := false } 9 = true := by decide

/-- `run[e]` fails with what the call decides, and `fails s.run` hides it. -/
def decides : Prog := ⟨[{ body := .call 1 [.data 0] (.data 0) (.num 0) },
  { bounds := [[0]], p := { ty := .tv 0 }, needs := [.meth 0 5 false], fails := [.lm 0 5],
    body := .meth 0 [.tag 7 .int] (.var 0) (.clos .int .int none (.fail (.tag 7 (.num 0)))) },
  { bounds := [[]], p := { ty := .data 0 }, q := { ty := .fn false .int .int .never (.tv 0) [], open_ := true }, fails := [.tv 0], needs := [.par 1 false],
    body := .run (.var 1) }],
  [{ name := 5, tvs := 1, q := { ty := .fn false .int .int .never (.tv 0) [], open_ := true }, fails := [.tv 0], needs := [.par 1 false] }],
  [((.data 0, 0), 2)]⟩
example : Shown decides { decided := false } 9 = true := by decide

/-- `impl other for dyn[shape]`. -/
def implDyn : Prog := ⟨[{ needs := [.atom 1], body := .call 1 [.dyn 0] (.dyn 0 (.data 0)) (.num 0) },
  { bounds := [[1]], p := { ty := .tv 0 }, needs := [.meth 0 6 false], body := .meth 1 [] (.var 0) (.num 0) },
  { quiet with p := { ty := .data 0 } }, { loud with p := { ty := .dyn 0 } }],
  [{ name := 5 }, { name := 6, needs := [.atom term] }], [((.data 0, 0), 2), ((.dyn 0, 1), 3)]⟩
example : Shown implDyn { noDyn := false } 9 = true := by decide

/-- An implementation that calls what it is given, and does not say that it may pause or fail. -/
def pausesUnsaid : Prog := ⟨[{ needs := [.atom pause], body := .meth 0 [] (.data 0) (.clos .int .int none (.act pause)) },
  { p := { ty := .data 0 }, q := { ty := f0 [], open_ := true }, needs := [.par 1 false], body := .run (.var 1) }],
  [{ name := 5, q := { ty := f0 [], open_ := true }, needs := [.par 1 true] }], [((.data 0, 0), 1)]⟩
def failsUnsaid : Prog := ⟨[{ fails := [.tag 7 .int], body := .meth 0 [] (.data 0) (.clos .int .int (some .int) (.fail (.tag 7 (.num 0)))) },
  { p := { ty := .data 0 }, q := { ty := f0 [], open_ := true }, needs := [.par 1 false], body := .run (.var 1) }],
  [{ name := 5, q := { ty := f0 [], open_ := true }, fails := [.lk 1], needs := [.par 1 false] }], [((.data 0, 0), 1)]⟩
example : [pausesUnsaid, failsUnsaid].all (Shown · { asked := false } 9) = true := by decide

/-- A failure with `bad[i64]` and with `bad[pair]`, and a pattern that takes one for the other. -/
def twoTags : Prog := ⟨[{
  body := .catch (.ite (.num 0) (.fail (.tag 5 (.num 0))) (.fail (.tag 5 (.pair (.num 0) (.num 0))))) 5
    (.ite (.var 0) (.num 0) (.num 0)) (.num 0) }], [], []⟩
example : Shown twoTags { oneTag := false } 9 = true := by decide

/-- The same where one of the two is a type parameter. -/
def openTag : Prog := ⟨[{ body := .call 1 [.tag 5 (.pair .int .int)] (.clos .int .int none (.fail (.tag 5 (.pair (.num 0) (.num 0))))) (.num 0) },
  { bounds := [[]], p := { ty := .fn false .int .int .never (.tv 0) [], open_ := true }, needs := [.par 0 false],
    body := .catch (.ite (.num 0) (.fail (.tag 5 (.num 0))) (.run (.var 0))) 5 (.ite (.var 0) (.num 0) (.num 0)) (.num 0) }], [], []⟩
example : Shown openTag { openTag := false } 9 = true := by decide

/-- A `match` without `_` on a union with a type parameter. -/
def noArm : Prog := ⟨[{ body := .call 1 [.tag 6 .int] (.clos .int .int none (.fail (.tag 6 (.num 0)))) (.num 0) },
  { bounds := [[]], p := { ty := .fn false .int .int .never (.tv 0) [], open_ := true }, needs := [.par 0 false],
    body := .only (.ite (.num 0) (.fail (.tag 5 (.num 0))) (.run (.var 0))) 5 (.num 0) }], [], []⟩
example : Shown noArm { allTags := false } 9 = true := by decide

/-! ### A limit that a clause names

  `g: fn() needs { io.term }`, or `{ suspend, io.term }`, and `needs { g }`: a caller is charged for what it gives. -/

def says : List Need := [.atom term]
def both : List Need := [.atom pause, .atom term]
def pausing : Fn := { needs := [.atom pause], body := .act pause }
/-- `fn takes(p: fn() needs { io.term }) needs { p } { p() }`. -/
def takes : Fn := { p := { ty := f0 says }, needs := [.par 0 false], body := .run (.var 0) }
/-- `fn waits(p: fn() needs { suspend, io.term }) needs { suspend, await p } { await p() }`. -/
def awaits : Fn := { p := { ty := f0 both }, needs := [.atom pause, .par 0 true], body := .run (.var 0) }

/-- `takes(quiet)` needs nothing: the limit is not counted. -/
def quietGiven : Prog := ⟨[{ body := .call 1 [] (.name 2) (.num 0) }, takes, quiet], [], []⟩
/-- A function hands the parameter on, directly or in a closure that it calls, and its caller pays for what it gave. -/
def passed (to : Fn) (mine : List Need) (inClosure : Bool) (gave : Fn) (pays : List Need) : Prog :=
  let pass (x : Nat) : E := .call 2 [] (.var x) (.num 0)
  ⟨[{ needs := pays, body := .call 1 [] (.name 3) (.num 0) },
    { p := to.p, needs := mine, body := if inClosure then .run (.clos .int .int none (pass 2)) else pass 0 }, to, gave], [], []⟩
example : Good quietGiven 9 = true := by decide
example : [false, true].all (fun k =>
    Good (passed takes [.par 0 false] k loud says) 9 && Good (passed takes [.par 0 false] k quiet []) 9          -- under `g`
    && Good (passed awaits [.atom pause, .par 0 true] k loud both) 9                                          -- under `await g`
    && Good (passed awaits [.atom pause, .par 0 true] k quiet [.atom pause]) 9
    && Good (passed takes [.par 0 true] k loud says) 9                                                        -- `await g` to `g`
    && !(passed takes [.par 0 false] k loud []).ok real) = true := by decide

/-- After `let g = p`, calling `g` counts as `p`. -/
def throughLet : Prog := ⟨[{ body := .call 1 [] (.name 2) (.num 0) }, { takes with body := .bind none (.var 0) (.run (.var 0)) }, quiet], [], []⟩
example : Good throughLet 9 = true := by decide

/-- Whether it may pause is up to the limit, and then the function says `suspend`. A caller pays for the pause of what it gives. -/
def paused (mine : List Need) (pays : List Need) : Prog :=
  ⟨[{ needs := pays, body := .call 1 [] (.name 2) (.num 0) }, { p := { ty := f0 both }, needs := mine, body := .run (.var 0) }, pausing], [], []⟩
example : Good (paused [.atom pause, .par 0 false] [.atom pause]) 9 = true := by decide
example : !(paused [.par 0 false] [.atom pause]).ok real = true := by decide
example : !(paused [.atom pause, .par 0 false] []).ok real = true := by decide

/-- Without the name in the clause the whole limit counts, whatever is given. -/
def whole : Prog := ⟨[{ body := .call 1 [] (.name 2) (.num 0) }, { takes with needs := says }, quiet], [], []⟩
example : !whole.ok real = true := by decide

/-- A parameter that only says it pauses does not take along what `await g` does besides: `quiet` says `suspend` and prints
otherwise. `tests/reject/effect_under_pause.wave`. -/
def underPause : Prog := ⟨[{ needs := both, body := .call 1 [] (.clos .int .int none (.act term)) (.num 0) },
  { p := { ty := f0 both }, needs := [.atom pause, .par 0 true],
    body := .call 2 [] (.clos .int .int none (.call 3 [] (.var 2) (.num 0))) (.num 0) },
  { p := { ty := f0 [.atom pause] }, needs := [.atom pause], body := .run (.var 0) },
  { p := { ty := f0 both }, needs := [.atom pause, .par 0 false], body := .run (.var 0) }], [], []⟩
example : Shown underPause { kept := false } 12 = true := by decide

/-! ### Programs that are right -/

/-- `fn both[p, q](f: fn() fails p, g: fn() fails q) fails p | q needs { f, await g }`, with one error for both, `disk`. What
is given waits, prints and changes a variable outside, and goes by a second function that has a name for it. -/
def bothOne : Prog := ⟨[{ needs := [.atom term, .atom pause], body := .new none (.num 0) (.bind none
    (.catch (.call 1 [.tag 7 .int, .tag 7 .int] (.clos .int .int (some .int) (.act term))
      (.clos .int .int (some .int) (.bind none (.set 2 (.num 4)) (.bind none (.act pause) (.fail (.tag 7 (.num 3))))))) 7 (.var 0) (.num 9))
    (.pair (.var 0) (.var 1))) , ret := .pair .int .int },
  { bounds := [[], []], p := { ty := .fn false .int .int .int (.tv 0) [], open_ := true },
    q := { ty := .fn false .int .int .int (.tv 1) [], open_ := true },
    fails := [.tv 0, .tv 1], needs := [.par 0 false, .par 1 true], body := .bind none (.run (.var 0)) (.call 2 [.tv 1] (.var 2) (.num 0)) },
  { bounds := [[]], p := { ty := .fn false .int .int .int (.tv 0) [], open_ := true }, fails := [.tv 0], needs := [.par 0 true], body := .run (.var 0) }],
      [], []⟩
example : Good bothOne 12 = true := by decide
example : (match (bothOne.run 12).out with | .ok (.pair (.num 3) (.num 4)) => true | _ => false) = true := by decide

/-- A method that prints by itself, waits, fails with an error of its own and with one that the call decides, and calls what
it is given; through a type, a `dyn` and a type parameter of a type parameter. -/
def methods : Prog :=
  let q : Param := { ty := .fn false .int .int .int (.tv 0) [], open_ := true }
  let f : E := .clos .int .int (some .int) (.bind none (.act 3) (.fail (.tag 7 (.num 0))))
  ⟨[{
      needs := [.atom term, .atom pause, .atom 1, .atom 3]
      body := .bind none
        (.catch (.call 1 [.data 0] (.data 0) (.num 0)) 8 (.num 0) (.num 0)) (.catch (.call 1 [.dyn 0] (.dyn 0 (.data 0)) (.num 0)) 7 (.num 0) (.num 0)) },
    { bounds := [[0]], p := { ty := .tv 0 }, fails := [.lm 0 5, .tag 7 .int], needs := [.meth 0 5 true, .atom 3],
        body := .call 2 [.tv 0] (.var 0) (.num 0) },
    { bounds := [[0]], p := { ty := .tv 0 }, fails := [.lm 0 5, .tag 7 .int], needs := [.meth 0 5 true, .atom 3],
        body := .meth 0 [.tag 7 .int] (.var 0) f },
    {
      bounds := [[]], p := { ty := .data 0 }, q := q, fails := [.tv 0, .tag 8 .int], needs := [.par 1 false, .atom term, .atom pause]
      body := .bind none (.act term) (.bind none (.act pause) (.ite (.num 0) (.fail (.tag 8 (.num 0))) (.run (.var 3)))) }],
    [{ name := 5, tvs := 1, q := q, fails := [.tv 0, .tag 8 .int], needs := [.par 1 false, .atom term, .atom pause] }], [((.data 0, 0), 3)]⟩
example : Good methods 14 = true := by decide

/-- Functions in a pair, in a box and in a variable; one that calls itself; and one handed to a closure. -/
def stored : Prog := ⟨[{ needs := [.atom term, .atom 1], body := .bind none (.box (.name 1)) (.bind none (.pair (.name 1) (.name 2)) (.new (some (p0 [.atom
    term])) (.name 2)
    (.bind none (.set 0 (.fst (.var 1))) (.bind none (.call 3 [] (.var 3) (.var 1))
      (.app (.clos (f0 [.atom term]) .int none (.run (.var 0))) (.clos .int .int none (.run (.var 4))) (.num 0)))))) }, loud, quiet,
  { p := { ty := f0 [], open_ := true }, q := { ty := f0 [], open_ := true }, needs := [.par 0 false, .par 1 false],
    body := .bind none (.run (.var 0)) (.ite (.num 0) (.call 3 [] (.var 1) (.ite (.num 1) (.var 1) (.var 2))) (.run (.var 2))) }], [], []⟩
example : Good stored 14 = true := by decide

/-! ## Types -/

theorem Ty.sub_comp (ts d : List Ty) (t : Ty) : (t.sub ts).sub d = t.sub (ts.map (·.sub d)) := by
  induction t <;> simp_all [Ty.sub]
  case tv s => cases ts[s]? <;> simp [Ty.sub]
theorem Ty.sub_known {d : List Ty} (hd : ∀ x ∈ d, x.known = true) {t : Ty} : t.known = true → (t.sub d).known = true := by
  induction t <;> simp_all [Ty.sub, Ty.known]
  case tv s =>
    cases h : d[s]? with
    | none => simp [Ty.known]
    | some x => simpa using hd x (List.mem_of_getElem? h)
theorem Ty.stored_known {t : Ty} : t.stored = true → t.known = true := by
  induction t <;> simp_all [Ty.stored, Ty.known]
theorem Ty.sub_stored {d : List Ty} (hd : ∀ x ∈ d, x.stored = true) {t : Ty} : t.stored = true → (t.sub d).stored = true := by
  have hk := fun x hx => Ty.stored_known (hd x hx)
  induction t <;> simp_all [Ty.sub, Ty.stored, Ty.sub_known]
  case tv s =>
    cases h : d[s]? with
    | none => simp [Ty.stored]
    | some x => simpa using hd x (List.mem_of_getElem? h)
theorem Ty.sub_closed {d : List Ty} {t : Ty} : t.closed = true → t.sub d = t := by
  induction t <;> simp_all [Ty.sub, Ty.closed]
theorem Ty.errs_all (l : List Ty) : (Ty.all l).errs = l.flatMap Ty.errs := by
  induction l <;> simp_all [Ty.all, Ty.errs]
theorem Ty.sub_all (d l : List Ty) : (Ty.all l).sub d = Ty.all (l.map (·.sub d)) := by
  induction l <;> simp_all [Ty.all, Ty.sub]
/-- The errors of a list of types, once the type parameters stand for something. -/
def close (d l : List Ty) : List Ty := l.flatMap fun t => (t.sub d).errs
theorem Ty.errs_sub (d : List Ty) (t : Ty) : (t.sub d).errs = close d t.errs := by
  induction t <;> simp_all [Ty.sub, Ty.errs, close]
theorem close_all (d l : List Ty) : ((Ty.all l).sub d).errs = close d l := by
  simp [Ty.sub_all, Ty.errs_all, close, List.flatMap_map]
theorem close_append (d a b : List Ty) : close d (a ++ b) = close d a ++ close d b := by simp [close]
theorem close_mono {d a b : List Ty} (h : fewer a b = true) : ∀ t ∈ close d a, t ∈ close d b := by
  intro t ht
  simp only [close, List.mem_flatMap] at ht ⊢
  obtain ⟨x, hx, ht⟩ := ht
  exact ⟨x, by simpa using (List.all_eq_true.1 h) x hx, ht⟩
theorem Ty.errs_known {t : Ty} : t.known = true → ∀ x ∈ t.errs, x.known = true := by
  induction t <;> simp_all [Ty.known, Ty.errs]
  case or a b ha hb => intro h1 h2 x hx; exact hx.elim (ha h1 x) (hb h2 x)
theorem Ty.errs_stored {t : Ty} : t.stored = true → ∀ x ∈ t.errs, x.stored = true := by
  induction t <;> simp_all [Ty.stored, Ty.errs]
  case or a b ha hb => intro h1 h2 x hx; exact hx.elim (ha h1 x) (hb h2 x)
theorem Ty.errs_errs {t : Ty} : ∀ x ∈ t.errs, x.errs = [x] := by
  induction t <;> simp_all [Ty.errs]
  case or a b ha hb => intro x hx; exact hx.elim (ha x) (hb x)

theorem Need.covers_refl (n : Need) : n.covers n = true := by cases n <;> simp [Need.covers]
theorem Need.covers_trans {a b c : Need} : a.covers b = true → b.covers c = true → a.covers c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Need.covers] <;> grind
theorem atom_covers {ms : List Need} {a} : (ms.any fun m => m.covers (.atom a)) = true ↔ .atom a ∈ ms := by
  refine ⟨fun h => ?_, fun h => List.any_eq_true.2 ⟨_, h, Need.covers_refl _⟩⟩
  obtain ⟨m, hm, e⟩ := List.any_eq_true.1 h
  cases m <;> simp_all [Need.covers]
theorem under_iff {n : Need} {ms} : n.under ms = true ↔ ∃ p w l, n = .lim p w l ∧ ∀ x ∈ l, .atom x ∈ ms := by
  cases n with
  | lim p w l =>
    simp only [Need.under, List.all_eq_true, atom_covers]
    exact ⟨fun h => ⟨p, w, l, rfl, h⟩, fun ⟨_, _, _, e, h⟩ => by cases e; exact h⟩
  | _ => simp [Need.under]
theorem within_iff {a b : List Need} : within a b = true ↔ ∀ n ∈ a, (∃ m ∈ b, m.covers n = true) ∨ ∃ p w l, n = .lim p w l ∧ ∀ x ∈ l, .atom x ∈ b := by
  simp only [within, List.all_eq_true, Bool.or_eq_true, under_iff, List.any_eq_true]
theorem within_of {a b : List Need} (h : ∀ n ∈ a, ∃ m ∈ b, m.covers n = true) : within a b = true := within_iff.2 fun n hn => .inl (h n hn)
theorem within_refl (a : List Need) : within a a = true := within_of fun n h => ⟨n, h, n.covers_refl⟩
theorem within_atom {a b : List Need} {x} (h : within a b = true) (k : .atom x ∈ a) : .atom x ∈ b := by
  rcases within_iff.1 h _ k with ⟨m, hm, e⟩ | ⟨_, _, _, e, _⟩
  · cases m <;> simp_all [Need.covers]
  · cases e
theorem within_par {a b : List Need} {p w} (h : within a b = true) (k : .par p w ∈ a) : ∃ w', .par p w' ∈ b ∧ (w = true → w' = true) := by
  rcases within_iff.1 h _ k with ⟨m, hm, e⟩ | ⟨_, _, _, e, _⟩
  · cases m <;> simp [Need.covers] at e
    obtain ⟨rfl, e⟩ := e
    exact ⟨_, hm, fun x => by simpa [x] using e⟩
  · cases e
theorem within_meth {a b : List Need} {s n w} (h : within a b = true) (k : .meth s n w ∈ a) : ∃ w', .meth s n w' ∈ b ∧ (w = true → w' = true) := by
  rcases within_iff.1 h _ k with ⟨m, hm, e⟩ | ⟨_, _, _, e, _⟩
  · cases m <;> simp [Need.covers] at e
    obtain ⟨⟨rfl, rfl⟩, e⟩ := e
    exact ⟨_, hm, fun x => by simpa [x] using e⟩
  · cases e
theorem within_lim {a b : List Need} {p w l} (h : within a b = true) (k : .lim p w l ∈ a) :
    (∃ w', .par p w' ∈ b ∧ (w = true → w' = true)) ∨ (∃ w', .lim p w' l ∈ b ∧ (w = true → w' = true)) ∨ ∀ x ∈ l, .atom x ∈ b := by
  rcases within_iff.1 h _ k with ⟨m, hm, e⟩ | ⟨_, _, _, e, x⟩
  · cases m <;> simp [Need.covers] at e
    · obtain ⟨rfl, e⟩ := e
      exact .inl ⟨_, hm, fun x => by simpa [x] using e⟩
    · obtain ⟨⟨rfl, e⟩, rfl⟩ := e
      exact .inr (.inl ⟨_, hm, fun x => by simpa [x] using e⟩)
  · cases e; exact .inr (.inr x)
/-- A name that covers what a parameter with a limit does goes on as what covers that name. -/
theorem within_named {a b : List Need} {m : Need} {p w l} (h : within a b = true) (hm : m ∈ a) (e : m.covers (.lim p w l) = true) :
    (∃ m' ∈ b, m'.covers (.lim p w l) = true) ∨ ∀ x ∈ l, .atom x ∈ b := by
  rcases within_iff.1 h _ hm with ⟨m', hm', e'⟩ | ⟨p', w', l', rfl, x⟩
  · exact .inl ⟨m', hm', Need.covers_trans e' e⟩
  · simp [Need.covers] at e
    obtain ⟨_, rfl⟩ := e
    exact .inr x
theorem within_trans {a b c : List Need} (h : within a b = true) (k : within b c = true) : within a c = true := by
  refine within_iff.2 fun n hn => ?_
  rcases within_iff.1 h n hn with ⟨m, hm, e⟩ | ⟨p, w, l, rfl, x⟩
  · rcases within_iff.1 k m hm with ⟨o, ho, e'⟩ | ⟨p, w, l, rfl, x⟩
    · exact .inl ⟨o, ho, Need.covers_trans e' e⟩
    · cases n <;> simp [Need.covers] at e
      obtain ⟨_, rfl⟩ := e
      exact .inr ⟨_, _, _, rfl, x⟩
  · exact .inr ⟨p, w, l, rfl, fun y hy => within_atom k (x y hy)⟩
/-- What is within a list that never waits never waits. -/
theorem within_still {a b : List Need} (h : within a b = true) (k : ∀ m ∈ b, m.waits = false) : ∀ n ∈ a, n.waits = false := by
  intro n hn
  rcases within_iff.1 h n hn with ⟨m, hm, e⟩ | ⟨p, w, l, rfl, x⟩
  · cases q : n.waits
    · rfl
    · have y : m.waits = true := by cases m <;> cases n <;> simp_all [Need.covers, Need.waits] <;> grind
      simp [k m hm] at y
  · have : pause ∉ l := fun z => by simpa [Need.waits] using k _ (x _ z)
    simp [Need.waits, this]
theorem within_sub {a b : List Need} (h : ∀ n ∈ a, n ∈ b) : within a b = true := within_of fun n hn => ⟨n, h n hn, n.covers_refl⟩
theorem within_append {a b a' b' : List Need} (h : within a b = true) (k : within a' b' = true) : within (a ++ a') (b ++ b') = true := by
  have l : within a (b ++ b') = true := within_trans h (within_sub fun n hn => List.mem_append_left _ hn)
  have r : within a' (b ++ b') = true := within_trans k (within_sub fun n hn => List.mem_append_right _ hn)
  refine within_iff.2 fun n hn => ?_
  rcases List.mem_append.1 hn with hn | hn
  · exact within_iff.1 l n hn
  · exact within_iff.1 r n hn
/-- What holds no name, or only names of which the limit is in `ms`: it says the same about a run in every call. -/
def Free (ns ms : List Need) : Prop := ∀ n ∈ ns, n.isAtom = true ∨ ∃ p w l, n = .lim p w l ∧ ∀ x ∈ l, .atom x ∈ ms
theorem Free.atoms {ns ms : List Need} (h : ∀ n ∈ ns, n.isAtom = true) : Free ns ms := fun n hn => .inl (h n hn)
theorem Free.of_within {a b : List Need} (h : within a b = true) (hb : ∀ m ∈ b, m.isAtom = true) : Free a b := by
  intro n hn
  rcases within_iff.1 h n hn with ⟨m, hm, e⟩ | x
  · have := hb m hm
    cases m <;> cases n <;> simp_all [Need.covers, Need.isAtom]
  · exact .inr x
theorem Free.trans {a b c : List Need} (h : Free a b) (k : within b c = true) : Free a c := fun n hn =>
  (h n hn).imp_right fun ⟨p, w, l, e, x⟩ => ⟨p, w, l, e, fun y hy => within_atom k (x y hy)⟩
theorem mem_atoms {x} {ns : List Need} : x ∈ atoms ns ↔ .atom x ∈ ns := by
  simp only [atoms, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, e⟩; cases n <;> simp at e; exact e ▸ hn
  · intro h; exact ⟨_, h, rfl⟩
theorem atoms_eq {ns : List Need} (h : ∀ n ∈ ns, n.isAtom = true) : (atoms ns).map .atom = ns := by
  induction ns with
  | nil => rfl
  | cons n l ih =>
    have hl : ∀ m ∈ l, m.isAtom = true := fun m hm => h m (List.mem_cons_of_mem _ hm)
    have hn := h n (.head _)
    cases n <;> simp [Need.isAtom] at hn
    simp only [atoms, List.filterMap_cons] at ih ⊢
    simp [ih hl]
theorem Need.atom_of {m : Need} {a} : m.covers (.atom a) = true → m = .atom a := by cases m <;> simp [Need.covers]
theorem Need.par_of {m : Need} {p w} : m.covers (.par p w) = true → ∃ w', m = .par p w' ∧ (w = true → w' = true) := by
  cases m <;> simp [Need.covers] <;> grind
theorem Need.isAtom_iff {n : Need} : n.isAtom = true ↔ ∃ a, n = .atom a := by cases n <;> simp [Need.isAtom]
theorem Need.covers_waits {m n : Need} : m.covers n = true → n.waits = true → m.waits = true := by
  cases m <;> cases n <;> simp [Need.covers, Need.waits] <;> grind

theorem fewer_iff {a b : List Ty} : fewer a b = true ↔ ∀ t ∈ a, t ∈ b := by simp [fewer]
theorem Ty.le_refl : ∀ t : Ty, t.le true t = true := by
  intro t; cases t <;> simp [Ty.le, fewer_iff, within_refl]
theorem Ty.le_forget (t : Ty) : t.le true t.forget = true := by
  cases t <;> try exact Ty.le_refl _
  simp only [Ty.forget, Ty.le, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, fewer_iff, Bool.or_not_self, Bool.true_and]
  refine ⟨fun _ h => h, within_iff.2 fun n hn => ?_⟩
  cases n with
  | lim p w l => exact .inr ⟨p, w, l, rfl, fun x hx => List.mem_flatMap.2 ⟨_, hn, List.mem_map.2 ⟨x, hx, rfl⟩⟩⟩
  | _ => exact .inl ⟨_, List.mem_flatMap.2 ⟨_, hn, List.mem_singleton.2 rfl⟩, Need.covers_refl _⟩
theorem Ty.le_sub (d : List Ty) : ∀ (t u : Ty), t.le true u = true → (t.sub d).le true (u.sub d) = true := by
  have eqc : ∀ t u : Ty, t = u → (t.sub d).le true (u.sub d) = true := fun t u h => h ▸ Ty.le_refl _
  intro t u
  induction t generalizing u <;> try (intro h; exact eqc _ _ (by simpa [Ty.le] using h))
  case never => intro; simp [Ty.sub, Ty.le]
  case box a ih =>
    intro h
    simp only [Ty.le, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Ty.le_refl _
    · simp [Ty.sub, Ty.le, ih u h]
  case fn k p q r fs ns _ _ _ _ =>
    intro h
    cases u with
    | fn k' p' q' r' fs' ns' =>
      simp only [Ty.le, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at h
      obtain ⟨⟨⟨⟨hk, rfl⟩, rfl⟩, rfl⟩, hf, hn⟩ := h
      simp only [Ty.sub, Ty.le, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or, and_true]
      refine ⟨hk, ?_, hn⟩
      rw [fewer_iff, Ty.errs_sub, Ty.errs_sub]
      exact close_mono hf
    | _ => simp [Ty.le] at h

/-! ## Values

  `H` says what each place holds. A function value keeps what the rules know of its body; `Link` says how that is named in the
  call that has the value now: by the same names, or as what one of its parameters does. -/

mutual
/-- The closures in it hold only the first `n` places. -/
def Val.upTo (n : Nat) : Val → Bool
  | .tag _ v => v.upTo n | .pair a b => a.upTo n && b.upTo n | .clos _ _ _ _ env _ _ _ _ => env.upTo n
  | .num _ => true | .data _ => true | .dyn _ _ => true | .name _ => true
def Env.upTo (n : Nat) : Env → Bool
  | .nil => true | .val v e => v.upTo n && e.upTo n | .loc l e => decide (l < n) && e.upTo n
end
theorem Env.upTo_loc {n l} : ∀ {e : Env} {x}, e.upTo n = true → e.get x = some (.loc l) → l < n
  | .val _ e, x + 1, h, k => by simp only [Env.upTo, Bool.and_eq_true] at h; exact Env.upTo_loc (e := e) h.2 k
  | .loc _ e, x + 1, h, k => by simp only [Env.upTo, Bool.and_eq_true] at h; exact Env.upTo_loc (e := e) h.2 k
  | .loc _ _, 0, h, k => by simp_all [Env.upTo, Env.get]
theorem Env.upTo_val {n v} : ∀ {e : Env} {x}, e.upTo n = true → e.get x = some (.val v) → v.upTo n = true
  | .val _ e, x + 1, h, k => by simp only [Env.upTo, Bool.and_eq_true] at h; exact Env.upTo_val (e := e) h.2 k
  | .loc _ e, x + 1, h, k => by simp only [Env.upTo, Bool.and_eq_true] at h; exact Env.upTo_val (e := e) h.2 k
  | .val _ _, 0, h, k => by simp_all [Env.upTo, Env.get]
mutual
theorem Val.upTo_le {n m} (h : n ≤ m) : ∀ {v : Val}, v.upTo n = true → v.upTo m = true
  | .tag _ v, k => Val.upTo_le h (v := v) k
  | .pair a b, k => by simp only [Val.upTo, Bool.and_eq_true] at *; exact ⟨Val.upTo_le h k.1, Val.upTo_le h k.2⟩
  | .clos _ _ _ _ env _ _ _ _, k => Env.upTo_le h (e := env) k
  | .num _, _ => rfl | .data _, _ => rfl | .dyn _ _, _ => rfl | .name _, _ => rfl
theorem Env.upTo_le {n m} (h : n ≤ m) : ∀ {e : Env}, e.upTo n = true → e.upTo m = true
  | .nil, _ => rfl
  | .val v e, k => by simp only [Env.upTo, Bool.and_eq_true] at *; exact ⟨Val.upTo_le h k.1, Env.upTo_le h k.2⟩
  | .loc l e, k => by simp only [Env.upTo, Bool.and_eq_true, decide_eq_true_eq] at *; exact ⟨by omega, Env.upTo_le h k.2⟩
end

/-- Later more places are known. -/
def Grows (H H' : List Ty) : Prop := ∀ (l : Nat) t, H[l]? = some t → H'[l]? = some t
theorem Grows.refl (H) : Grows H H := fun _ _ h => h
theorem Grows.trans {H H' H''} (h : Grows H H') (k : Grows H' H'') : Grows H H'' := fun l t x => k l t (h l t x)
theorem Grows.length {H H'} (h : Grows H H') : H.length ≤ H'.length := by
  rcases Nat.lt_or_ge H'.length H.length with k | k
  · have := h _ _ (List.getElem?_eq_getElem k); simp at this
  · exact k

/-- What the types of a function in its own call `c0` say, in the call `c`. It does what `ns` says by itself; or it is what an
open parameter was given; or what one with a limit was given, which a name in `ns` covers, and then it stays within that. -/
def Link (P : Prog) (c0 : Ctx) (ns0 : List Need) (fs0 : List Ty) (c : Ctx) (ns : List Need) (fs : List Ty) (v : Val) : Prop :=
  (((c0 = c ∨ Free ns0 ns) ∧ within ns0 ns = true)
    ∨ (∃ p w, .par p w ∈ ns ∧ c.arg p = v ∧ (w = true ∨ ∀ n ∈ ns0, n.waits = false))
    ∨ ∃ p w l, (∃ m ∈ ns, m.covers (.lim p w l) = true) ∧ c.arg p = v ∧ P.limit c p = some l
        ∧ (pause ∈ l → w = true ∨ (∀ n ∈ ns0, n.waits = false) ∨ .atom pause ∈ ns) ∧ within ns0 (l.map .atom) = true)
  ∧ (((c0 = c ∨ ∀ t ∈ fs0, t.known = true) ∧ ∀ t ∈ fs0, t ∈ fs) ∨ ∃ p, .lk p ∈ fs ∧ c.arg p = v)

/-- What stands for a type parameter keeps its bounds. -/
def Meets (P : Prog) (t : Ty) (i : Nat) : Prop := (∃ n, t = .data n ∧ (P.impl (.data n) i).isSome = true) ∨ t = .dyn i
structure Frame (P : Prog) (c : Ctx) (F : Fn) : Prop where
  fn : P.fns[c.f]? = some F
  st : ∀ t ∈ c.d, t.stored = true
  len : c.d.length = F.bounds.length
  meets : ∀ s t, c.d[s]? = some t → ∀ i ∈ F.bound s, Meets P t i

inductive Has (P : Prog) (H : List Ty) : Ctx → Val → Ty → Prop where
  | num {c k} : Has P H c (.num k) .int
  | data {c n} : Has P H c (.data n) (.data n)
  | dyn {c n i} : (P.impl (.data n) i).isSome = true → Has P H c (.dyn i n) (.dyn i)
  | tag {c n v t} : Has P H c v t → Has P H c (.tag n v) (.tag n t)
  | pair {c v w t u} : Has P H c v t → Has P H c w u → Has P H c (.pair v w) (.pair t u)
  | box {c v t} : Has P H c v t → Has P H c v (.box t)
  | orl {c v t u} : Has P H c v t → Has P H c v (.or t u)
  | orr {c v t u} : Has P H c v u → Has P H c v (.or t u)
  | name {c g G k fs ns} : P.fns[g]? = some G → G.plain = true → Link P ⟨g, [], .num 0, .num 0⟩ G.needs (close [] G.fails) c ns fs.errs (.name g) →
      Has P H c (.name g) (.fn k G.p.ty G.q.ty G.ret fs ns)
  | clos {c F f D a b g env p q u o e t d fs ns} : Frame P ⟨f, D, a, b⟩ F → env.upTo H.length = true →
      infer real P F ((false, p) :: (false, q) :: g) e = some (t, d) → p.known = true → q.known = true → u.stored = true →
      t.le true u = true → (∀ x ∈ d.rets, x.le true u = true) →
      (∀ x t, g[x]? = some (true, t) → t.stored = true ∧ ∃ l, env.get x = some (.loc l) ∧ H[l]? = some (t.sub D)) →
      (∀ x t, g[x]? = some (false, t) → ∃ v, env.get x = some (.val v)) →
      (∀ x t v, g[x]? = some (false, t) → env.get x = some (.val v) → Has P H ⟨f, D, a, b⟩ v (t.sub D)) →
      Link P ⟨f, D, a, b⟩ d.ns (close D d.fs) c ns fs.errs (.clos f D a b env p q o e) →
      Has P H c (.clos f D a b env p q o e) (.fn false (p.sub D) (q.sub D) (u.sub D) fs ns)

/-- `v` is of the type `t` wherever it goes. -/
def Is (P : Prog) (v : Val) (t : Ty) : Prop := ∀ H c, Has P H c v t

theorem Has.more {P} {H H' : List Ty} {c v t} (h : Has P H c v t) (k : Grows H H') : Has P H' c v t := by
  induction h with
  | num => exact .num
  | data => exact .data
  | dyn h => exact .dyn h
  | tag _ ih => exact .tag ih
  | pair _ _ a b => exact .pair a b
  | box _ ih => exact .box ih
  | orl _ ih => exact .orl ih
  | orr _ ih => exact .orr ih
  | name a b c => exact .name a b c
  | clos fr bl i a b s l r e1 e2 _ lk ih =>
    exact .clos fr (Env.upTo_le k.length bl) i a b s l r (fun x t h => let ⟨s, l, a, b⟩ := e1 x t h; ⟨s, l, a, k _ _ b⟩) e2 ih lk

theorem Has.upTo {P H c v t} (h : Has P H c v t) : v.upTo H.length = true := by
  induction h <;> simp_all [Val.upTo]
/-- Nothing new is known of a value that was there before. -/
theorem Has.back {P} {H H' : List Ty} {c v t} (h : Has P H' c v t) (k : Grows H H') : v.upTo H.length = true → Has P H c v t := by
  induction h with
  | num => intro _; exact .num
  | data => intro _; exact .data
  | dyn h => intro _; exact .dyn h
  | tag _ ih => intro b; exact .tag (ih b)
  | pair _ _ x y => intro b; simp only [Val.upTo, Bool.and_eq_true] at b; exact .pair (x b.1) (y b.2)
  | box _ ih => intro b; exact .box (ih b)
  | orl _ ih => intro b; exact .orl (ih b)
  | orr _ ih => intro b; exact .orr (ih b)
  | name a b c => intro _; exact .name a b c
  | clos fr bl i a b s l r e1 e2 _ lk ih =>
    intro b'
    refine .clos fr b' i a b s l r (fun x t h => ?_) e2 (fun x t v h g => ih x t v h g (Env.upTo_val b' g)) lk
    obtain ⟨s, l, a, b⟩ := e1 x t h
    have := k _ _ (List.getElem?_eq_getElem (Env.upTo_loc b' a))
    exact ⟨s, l, a, by rw [List.getElem?_eq_getElem (Env.upTo_loc b' a)]; exact this.symm.trans b⟩

/-- The same function, under a type that says more. -/
theorem Link.wider {P c0 ns0 fs0 c ns fs ns' fs' v} (h : Link P c0 ns0 fs0 c ns fs v) (hn : within ns ns' = true) (hf : ∀ t ∈ fs, t ∈ fs') :
    Link P c0 ns0 fs0 c ns' fs' v := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨a, b⟩ | ⟨p, w, a, b, d⟩ | ⟨p, w, l, ⟨m, hm, e⟩, b, hl, d, x⟩
    · exact .inl ⟨a.imp_right fun a => a.trans hn, within_trans b hn⟩
    · obtain ⟨w', a, hw⟩ := within_par hn a
      exact .inr (.inl ⟨p, w', a, b, d.imp_left hw⟩)
    · rcases within_named hn hm e with k | k
      · exact .inr (.inr ⟨p, w, l, k, b, hl, fun y => (d y).imp_right (·.imp_right (within_atom hn)), x⟩)
      · have y : within (l.map .atom) ns' = true := within_sub fun n hn => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn; exact k z hz
        exact .inl ⟨.inr ((Free.of_within x (by simp [Need.isAtom])).trans y), within_trans x y⟩
  · rcases h.2 with ⟨a, b⟩ | ⟨p, a, b⟩
    · exact .inl ⟨a, fun t ht => hf t (b t ht)⟩
    · exact .inr ⟨p, hf _ a, b⟩
/-- A type that names no parameter says the same in every call. -/
theorem Link.move {P c0 ns0 fs0 c ns fs v c'} (h : Link P c0 ns0 fs0 c ns fs v) (hn : ∀ n ∈ ns, n.isAtom = true) (hf : ∀ t ∈ fs, t.known = true) :
    Link P c0 ns0 fs0 c' ns fs v := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨_, b⟩ | ⟨p, w, a, _⟩ | ⟨p, w, l, ⟨m, hm, e⟩, _⟩
    · exact .inl ⟨.inr (Free.of_within b hn), b⟩
    · exact absurd (hn _ a) (by simp [Need.isAtom])
    · have := hn _ hm
      cases m <;> simp_all [Need.covers, Need.isAtom]
  · rcases h.2 with ⟨_, b⟩ | ⟨p, a, _⟩
    · exact .inl ⟨.inr fun t ht => hf t (b t ht), b⟩
    · exact absurd (hf _ a) (by simp [Ty.known])

theorem Has.le {P H c v} : ∀ {t u : Ty}, t.le true u = true → Has P H c v t → Has P H c v u := by
  intro t u
  induction t generalizing u <;> try (intro h k; exact (show _ = u by simpa [Ty.le] using h) ▸ k)
  case never => intro _ k; cases k
  case box a ih =>
    intro h k
    simp only [Ty.le, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact k
    · cases k with | box k => exact ih h k
  case fn k p q r fs ns _ _ _ _ =>
    intro h hv
    cases u with
    | fn k' p' q' r' fs' ns' =>
      simp only [Ty.le, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hk, rfl⟩, rfl⟩, rfl⟩, hf, hn⟩ := h
      cases hv with
      | name a b l => exact .name a b (l.wider hn (fewer_iff.1 hf))
      | clos fr bl i a b s l r e1 e2 e3 lk =>
        obtain rfl : k' = false := by simpa using hk
        exact .clos fr bl i a b s l r e1 e2 e3 (lk.wider hn (fewer_iff.1 hf))
    | _ => simp [Ty.le] at h

theorem Has.move {P H c c' v} : ∀ {t : Ty}, t.known = true → Has P H c v t → Has P H c' v t := by
  intro t ht h
  induction h with
  | num => exact .num
  | data => exact .data
  | dyn h => exact .dyn h
  | tag _ ih => exact .tag (ih (by simpa [Ty.known] using ht))
  | pair _ _ a b => simp only [Ty.known, Bool.and_eq_true] at ht; exact .pair (a ht.1) (b ht.2)
  | box _ ih => exact .box (ih (by simpa [Ty.known] using ht))
  | orl _ ih => simp only [Ty.known, Bool.and_eq_true] at ht; exact .orl (ih ht.1)
  | orr _ ih => simp only [Ty.known, Bool.and_eq_true] at ht; exact .orr (ih ht.2)
  | name a b l =>
    simp only [Ty.known, Bool.and_eq_true, List.all_eq_true] at ht
    exact .name a b (l.move ht.2 (Ty.errs_known ht.1.2))
  | clos fr bl i a b s l r e1 e2 e3 lk _ =>
    simp only [Ty.known, Bool.and_eq_true, List.all_eq_true] at ht
    exact .clos fr bl i a b s l r e1 e2 e3 (lk.move ht.2 (Ty.errs_known ht.1.2))

/-- What may be stored holds no closure, so nothing in it depends on a place or on a call. -/
theorem Has.stays {P H c v} : ∀ {t : Ty}, t.stored = true → Has P H c v t → Is P v t := by
  intro t ht h H' c'
  refine Has.move (Ty.stored_known ht) (c := c) ?_
  induction h with
  | num => exact .num
  | data => exact .data
  | dyn h => exact .dyn h
  | tag _ ih => exact .tag (ih (by simpa [Ty.stored] using ht))
  | pair _ _ a b => simp only [Ty.stored, Bool.and_eq_true] at ht; exact .pair (a ht.1) (b ht.2)
  | box _ ih => exact .box (ih (by simpa [Ty.stored] using ht))
  | orl _ ih => simp only [Ty.stored, Bool.and_eq_true] at ht; exact .orl (ih ht.1)
  | orr _ ih => simp only [Ty.stored, Bool.and_eq_true] at ht; exact .orr (ih ht.2)
  | name a b l => exact .name a b l
  | clos => simp [Ty.stored] at ht

theorem Has.errs {P H c v} {t : Ty} (h : Has P H c v t) : ∃ u ∈ t.errs, Has P H c v u := by
  induction h with
  | orl _ ih => obtain ⟨u, a, b⟩ := ih; exact ⟨u, by simp [Ty.errs, a], b⟩
  | orr _ ih => obtain ⟨u, a, b⟩ := ih; exact ⟨u, by simp [Ty.errs, a], b⟩
  | num => exact ⟨_, .head _, .num⟩
  | data => exact ⟨_, .head _, .data⟩
  | dyn h => exact ⟨_, .head _, .dyn h⟩
  | tag h _ => exact ⟨_, .head _, .tag h⟩
  | pair a b _ _ => exact ⟨_, .head _, .pair a b⟩
  | box h _ => exact ⟨_, .head _, .box h⟩
  | name a b l => exact ⟨_, .head _, .name a b l⟩
  | clos a b c d e f g h i j k l _ => exact ⟨_, .head _, .clos a b c d e f g h i j k l⟩
theorem Has.of_errs {P H c v} : ∀ {t u : Ty}, u ∈ t.errs → Has P H c v u → Has P H c v t := by
  intro t
  induction t <;> simp only [Ty.errs, List.mem_singleton, List.mem_append, List.not_mem_nil, false_implies, implies_true] <;> try (rintro u rfl h; exact h)
  case or a b ha hb => intro u h k; exact h.elim (fun h => .orl (ha h k)) (fun h => .orr (hb h k))
theorem Has.fits {P H c v t} (h : Has P H c v t) : v.fits t = true := by
  induction h <;> simp_all [Val.fits]
theorem Has.peel {P H c v} {t : Ty} (h : Has P H c v t) : Has P H c v t.peel := by
  induction h with
  | box _ ih => exact ih
  | num => exact .num | data => exact .data | dyn h => exact .dyn h | tag h _ => exact .tag h | pair a b _ _ => exact .pair a b
  | orl h _ => exact .orl h | orr h _ => exact .orr h | name a b l => exact .name a b l
  | clos a b c d e f g h i j k l _ => exact .clos a b c d e f g h i j k l
theorem Ty.peel_sub (d : List Ty) (t : Ty) : (t.sub d).peel = (t.peel.sub d).peel := by
  induction t <;> simp_all [Ty.peel, Ty.sub]

/-! ## Runs -/

theorem Tr.app_nil : ∀ t : Tr, t.app .nil = t
  | .nil => rfl | .act _ t => by simp [Tr.app, Tr.app_nil t] | .call _ _ _ t => by simp [Tr.app, Tr.app_nil t]

theorem byItself_atoms {P b g} : ∀ n ∈ byItself P b g, n.isAtom = true := by
  intro n h; unfold byItself at h; split at h <;> simp_all [ownNs]
theorem byItself_mono {P b b' g} (h : b = true → b' = true) : ∀ n ∈ byItself P b g, n ∈ byItself P b' g := by
  intro n hn; unfold byItself at *; split at hn <;> simp_all; grind

theorem Allowed.app {P c} : ∀ {t u ns}, Allowed P c ns t → Allowed P c ns u → Allowed P c ns (t.app u)
  | .nil, _, _, _, k => k
  | .act _ _, _, _, h, k => ⟨h.1, Allowed.app h.2 k⟩
  | .call _ _ _ _, _, _, h, k => ⟨h.1, Allowed.app h.2 k⟩

theorem Allowed.move {P c c'} : ∀ {t ns ms}, (c = c' ∨ Free ns ms) → within ns ms = true → Allowed P c ns t → Allowed P c' ms t
  | .nil, _, _, _, _, _ => trivial
  | .act a t, ns, ms, hc, hw, h => ⟨within_atom hw h.1, Allowed.move hc hw h.2⟩
  | .call w o i t, ns, ms, hc, hw, h => by
    refine ⟨?_, Allowed.move hc hw h.2⟩
    have same : ∀ n ∈ ns, n.isAtom = false → (∀ p w l, n ≠ .lim p w l) → c = c' := fun n hn a b =>
      hc.elim id fun f => (f n hn).elim (fun x => absurd x (by simp [a])) fun ⟨p, w, l, e, _⟩ => absurd e (b p w l)
    rcases h.1 with h | ⟨p, b, h, e, k⟩ | ⟨p, b, l, h, e, hl, k, inner⟩ | ⟨s, m, b, j, v, g, h, e, k, l⟩
    · exact .inl (Allowed.move hc hw h)
    · obtain rfl := same _ h rfl (by simp)
      obtain ⟨b', hm, hb⟩ := within_par hw h
      exact .inr (.inl ⟨p, b', hm, e, k.imp hb (·.imp_right fun x => ⟨within_atom hw x.1, x.2⟩)⟩)
    · have wide : (∀ x ∈ l, .atom x ∈ ms) → Allowed P c' ms i := fun x => by
        have y : within (l.map .atom) ms = true := within_sub fun n hn => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn; exact x z hz
        exact Allowed.move (.inr (.atoms (by simp [Need.isAtom]))) y inner
      by_cases q : c = c'
      · subst q
        rcases within_lim hw h with ⟨b', hm, hb⟩ | ⟨b', hm, hb⟩ | x
        · refine .inr (.inl ⟨p, b', hm, e, ?_⟩)
          rcases k with k | k | k
          · exact .inl (hb k)
          · exact .inr (.inl k)
          · by_cases y : pause ∈ l
            · exact .inr (.inr ⟨within_atom hw k, l, hl, y⟩)
            · exact .inr (.inl (Allowed.still (atoms_still y) inner))
        · exact .inr (.inr (.inl ⟨p, b', l, hm, e, hl, k.imp hb (·.imp_right (within_atom hw)), inner⟩))
        · exact .inl (wide x)
      · refine .inl (wide ?_)
        rcases hc.resolve_left q _ h with x | ⟨_, _, _, x, y⟩
        · simp [Need.isAtom] at x
        · cases x; exact y
    · obtain rfl := same _ h rfl (by simp)
      obtain ⟨b', hm, hb⟩ := within_meth hw h
      exact .inr (.inr (.inr ⟨s, m, b', j, v, g, hm, e, k, Allowed.move (.inl rfl) (within_append hw (within_sub (byItself_mono hb))) l⟩))

/-- A run that never waits needs no `suspend`. -/
theorem Allowed.drop {P c} : ∀ {t ns}, t.still → Allowed P c ns t → Allowed P c (ns.filter (· != .atom pause)) t
  | .nil, _, _, _ => trivial
  | .act a t, ns, s, h => ⟨List.mem_filter.2 ⟨h.1, by simpa using s.1⟩, Allowed.drop s.2 h.2⟩
  | .call w o i t, ns, s, h => by
    refine ⟨?_, Allowed.drop s.2 h.2⟩
    have keep : ∀ n ∈ ns, n.isAtom = false → n ∈ ns.filter (· != .atom pause) := fun n hn a =>
      List.mem_filter.2 ⟨hn, by cases n <;> simp_all [Need.isAtom]⟩
    rcases h.1 with h | ⟨p, b, h, e, _⟩ | ⟨p, b, l, h, e, hl, _, inner⟩ | ⟨y, m, b, j, v, g, h, e, k, l⟩
    · exact .inl (Allowed.drop s.1 h)
    · exact .inr (.inl ⟨p, b, keep _ h rfl, e, .inr (.inl s.1)⟩)
    · exact .inr (.inr (.inl ⟨p, b, l, keep _ h rfl, e, hl, .inr (.inl s.1), inner⟩))
    · refine .inr (.inr (.inr ⟨y, m, b, j, v, g, keep _ h rfl, e, k, Allowed.move (.inl rfl) (within_sub fun n hn => ?_) (Allowed.drop s.1 l)⟩))
      obtain ⟨hn, x⟩ := List.mem_filter.1 hn
      rcases List.mem_append.1 hn with hn | hn
      · exact List.mem_append_left _ (List.mem_filter.2 ⟨hn, x⟩)
      · exact List.mem_append_right _ hn

/-- What a failure of the types `fs` is, seen from the call `c`. The types are what they stand for there. -/
def Fail (P : Prog) (c : Ctx) (fs : List Ty) (run : Tr) (v : Val) : Prop :=
  (∃ t ∈ fs, t.stored = true ∧ Is P v t)
  ∨ (∃ p, .lk p ∈ fs ∧ run.failed (· = .val (c.arg p)) v)
  ∨ (∃ s m i u g G t, .lm s m ∈ fs ∧ Means P c s m i u g ∧ run.failed (· = .meth i u g) v
      ∧ P.fns[g]? = some G ∧ t ∈ ownFs G.fails ∧ Is P v t)

theorem Fail.mono {P c fs fs' r r' v} (hf : ∀ t ∈ fs, t ∈ fs') (hr : ∀ w, r.failed w v → r'.failed w v) (h : Fail P c fs r v) : Fail P c fs' r' v := by
  rcases h with ⟨t, a, b, d⟩ | ⟨p, a, b⟩ | ⟨s, m, i, u, g, G, t, a, b, d, e⟩
  · exact .inl ⟨t, hf t a, b, d⟩
  · exact .inr (.inl ⟨p, hf _ a, hr _ b⟩)
  · exact .inr (.inr ⟨s, m, i, u, g, G, t, hf _ a, b, hr _ d, e⟩)
theorem Tr.failed_left {w v} : ∀ {t u : Tr}, t.failed w v → (t.app u).failed w v
  | .act _ t, _, h => Tr.failed_left (t := t) h
  | .call _ _ _ _, _, h => h.imp_right (·.imp_right Tr.failed_left)
theorem Tr.failed_right {w v} : ∀ {t u : Tr}, u.failed w v → (t.app u).failed w v
  | .nil, _, h => h
  | .act _ t, _, h => Tr.failed_right (t := t) h
  | .call _ _ _ _, _, h => .inr (.inr (Tr.failed_right h))

/-- Each call of a function value does what every type says that the value has, and each call of a function keeps to its
signature. -/
def Faithful (P : Prog) (H : List Ty) : Tr → Prop
  | .nil => True
  | .act _ t => Faithful P H t
  | .call w o i t => Faithful P H i ∧ Faithful P H t ∧ match w with
    | .fn c => ∃ F, P.fns[c.f]? = some F ∧ Allowed P c F.needs i ∧ ∀ v, o = .err v → Raised P (·.fits ·) c F.fails i v
    | .val u => u.upTo H.length = true ∧ ∀ c k p q r fs ns, Has P H c u (.fn k p q r fs ns) →
        Allowed P c ns (.call w o i .nil) ∧ ∀ v, o = .err v → Fail P c fs.errs (.call w o i .nil) v
    | .meth _ _ _ => True

theorem Faithful.honest {P H} : ∀ {t}, Faithful P H t → Honest P t
  | .nil, _ => trivial
  | .act _ t, h => Faithful.honest (t := t) h
  | .call w _ _ _, h => ⟨Faithful.honest h.1, Faithful.honest h.2.1, by cases w <;> first | exact h.2.2 | trivial⟩
theorem Faithful.app {P H} : ∀ {t u}, Faithful P H t → Faithful P H u → Faithful P H (t.app u)
  | .nil, _, _, k => k
  | .act _ t, _, h, k => Faithful.app (t := t) h k
  | .call _ _ _ _, _, h, k => ⟨h.1, Faithful.app h.2.1 k, h.2.2⟩
/-- What held before still holds when more places are known. -/
theorem Faithful.more {P} {H H' : List Ty} (hk : Grows H H') : ∀ {t}, Faithful P H t → Faithful P H' t
  | .nil, _ => trivial
  | .act _ t, h => Faithful.more (t := t) hk h
  | .call w _ _ _, h => ⟨Faithful.more hk h.1, Faithful.more hk h.2.1, by
      cases w with
      | val u => exact ⟨Val.upTo_le hk.length h.2.2.1, fun c k p q r fs ns hv => h.2.2.2 c k p q r fs ns (hv.back hk h.2.2.1)⟩
      | _ => exact h.2.2⟩

/-- How the names in the clauses `ms` of the call `c'` are filled in, seen from the call `c` that may do `ns`. -/
structure Fills (P : Prog) (H : List Ty) (c' : Ctx) (ms : List Need) (c : Ctx) (ns : List Need) : Prop where
  atom : ∀ a, .atom a ∈ ms → .atom a ∈ ns
  lim : ∀ p b l, .lim p b l ∉ ms
  par : ∀ p b, .par p b ∈ ms → ∃ k t u r fs xs, Has P H c (c'.arg p) (.fn k t u r fs xs) ∧ within (charge real b xs) ns = true
  meth : ∀ s m b, .meth s m b ∈ ms → ∀ i v g, Means P c' s m i v g →
    within (byItself P b g) ns = true ∨ ∃ s' b', .meth s' m b' ∈ ns ∧ Means P c s' m i v g ∧ ∀ n ∈ byItself P b g, n ∈ byItself P b' g

theorem Fills.and {P H c' ms c ns} (h : Fills P H c' ms c ns) {xs ys : List Need} (hx : ∀ n ∈ xs, n.isAtom = true) (hy : ∀ n ∈ xs, n ∈ ns ++ ys) :
    Fills P H c' (ms ++ xs) c (ns ++ ys) := by
  have wl : ∀ zs, within zs ns = true → within zs (ns ++ ys) = true := fun zs h => within_trans h (within_sub fun n hn => List.mem_append_left _ hn)
  refine ⟨fun a ha => ?_, fun p b l hp => ?_, fun p b hp => ?_, fun s m b hp i v g k => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (h.atom a ha)
    · exact hy _ ha
  · rcases List.mem_append.1 hp with hp | hp
    · exact h.lim p b l hp
    · exact absurd (hx _ hp) (by simp [Need.isAtom])
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨k, t, u, r, fs, zs, a, b⟩ := h.par p b hp
      exact ⟨k, t, u, r, fs, zs, a, wl _ b⟩
    · exact absurd (hx _ hp) (by simp [Need.isAtom])
  · rcases List.mem_append.1 hp with hp | hp
    · rcases h.meth s m b hp i v g k with a | ⟨s', b', a, d⟩
      · exact .inl (wl _ a)
      · exact .inr ⟨s', b', List.mem_append_left _ a, d⟩
    · exact absurd (hx _ hp) (by simp [Need.isAtom])

/-- What a call may do by its own clause, its caller may do by the clause filled in. -/
theorem Allowed.through {P H c' c} : ∀ {t ms ns}, Fills P H c' ms c ns → Faithful P H t → Allowed P c' ms t → Allowed P c ns t
  | .nil, _, _, _, _, _ => trivial
  | .act a t, _, _, f, k, h => ⟨f.atom a h.1, Allowed.through f (t := t) k h.2⟩
  | .call w o i t, ms, ns, f, k, h => by
    refine ⟨?_, Allowed.through f k.2.1 h.2⟩
    rcases h.1 with h | ⟨p, b, x, rfl, cond⟩ | ⟨p, b, l, x, _⟩ | ⟨s, m, b, j, v, g, x, rfl, mn, l⟩
    · exact .inl (Allowed.through f k.1 h)
    · obtain ⟨kk, t, u, r, fs, xs, a, e⟩ := f.par p b x
      have all := (k.2.2.2 _ _ _ _ _ _ _ a).1
      cases b with
      | true =>
        have : charge real true xs = xs := by simp [charge]
        exact (all.move (.inl rfl) (this ▸ e)).1
      | false =>
        have e : within (xs.filter (· != .atom pause)) ns = true := by simpa [charge, real] using e
        rcases cond with cond | cond | ⟨cond, _⟩
        · cases cond
        · have s : (Tr.call (.val (c'.arg p)) o i .nil).still := ⟨cond, trivial⟩
          exact ((all.drop s).move (.inl rfl) e).1
        · have y := f.atom _ cond
          refine (all.move (.inl rfl) (within_iff.2 fun n hn => ?_)).1
          by_cases q : n = .atom pause
          · exact .inl ⟨n, q ▸ y, Need.covers_refl _⟩
          · exact within_iff.1 e n (List.mem_filter.2 ⟨hn, by simpa using q⟩)
    · exact absurd x (f.lim p b l)
    · rcases f.meth s m b x j v g mn with a | ⟨s', b', a, mn', hb⟩
      · refine .inl (Allowed.through ?_ k.1 l)
        have := f.and (xs := byItself P b g) (ys := byItself P b g) byItself_atoms (fun n hn => List.mem_append_right _ hn)
        refine ⟨fun x hx => ?_, fun p b l hp => ?_, fun p b hp => ?_, fun s m b hp i v g k => ?_⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact f.atom x hx
          · exact within_atom a hx
        · exact f.lim p b l ((List.mem_append.1 hp).resolve_right fun x => absurd (byItself_atoms _ x) (by simp [Need.isAtom]))
        · exact f.par p b ((List.mem_append.1 hp).resolve_right fun x => absurd (byItself_atoms _ x) (by simp [Need.isAtom]))
        · exact f.meth s m b ((List.mem_append.1 hp).resolve_right fun x => absurd (byItself_atoms _ x) (by simp [Need.isAtom])) i v g k
      · exact .inr (.inr (.inr ⟨s', m, b', j, v, g, a, rfl, mn', Allowed.through
          (f.and byItself_atoms fun n hn => List.mem_append_right _ (hb n hn)) k.1 l⟩))

/-- The same for failures: what a parameter failed with is of a type that it may fail with. -/
theorem Faithful.failed {P H c u k p q r fs ns v} (hv : Has P H c u (.fn k p q r fs ns)) : ∀ {t}, Faithful P H t → t.failed (· = .val u) v →
    Fail P c fs.errs t v
  | .act _ t, h, x => (Faithful.failed hv (t := t) h x).mono (fun _ h => h) (fun _ h => h)
  | .call w o i t, h, x => by
    rcases x with ⟨rfl, rfl⟩ | x | x
    · refine ((h.2.2.2 _ _ _ _ _ _ _ hv).2 v rfl).mono (fun _ h => h) fun w h => ?_
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim
    · exact (Faithful.failed hv h.1 x).mono (fun _ h => h) fun _ h => .inr (.inl h)
    · exact (Faithful.failed hv h.2.1 x).mono (fun _ h => h) fun _ h => .inr (.inr h)

structure FillsF (P : Prog) (H : List Ty) (c' : Ctx) (fs : List Ty) (c : Ctx) (gs : List Ty) : Prop where
  st : ∀ t ∈ fs, t.stored = true → t ∈ gs
  par : ∀ p, .lk p ∈ fs → ∃ k t u r es xs, Has P H c (c'.arg p) (.fn k t u r es xs) ∧ ∀ t ∈ es.errs, t ∈ gs
  meth : ∀ s m, .lm s m ∈ fs → ∀ i v g, Means P c' s m i v g → ∀ G, P.fns[g]? = some G →
    (∀ t ∈ ownFs G.fails, ∀ x ∈ t.errs, x ∈ gs) ∨ ∃ s', .lm s' m ∈ gs ∧ Means P c s' m i v g
theorem Fail.through {P H c' c fs gs t v} (f : FillsF P H c' fs c gs) (k : Faithful P H t) (h : Fail P c' fs t v) : Fail P c gs t v := by
  rcases h with ⟨t, a, b, d⟩ | ⟨p, a, b⟩ | ⟨s, m, i, u, g, G, t, a, b, d, e, l, n⟩
  · exact .inl ⟨t, f.st t a b, b, d⟩
  · obtain ⟨_, _, _, _, _, _, hv, hs⟩ := f.par p a
    exact (k.failed hv b).mono hs fun _ h => h
  · rcases f.meth s m a i u g b G e with x | ⟨s', x, y⟩
    · have st : t.stored = true := by simp only [ownFs, List.mem_filter, Bool.and_eq_true] at l; exact l.2.1
      obtain ⟨y, hy, hv⟩ := (n [] c).errs
      exact .inl ⟨y, x t l y hy, Ty.errs_stored st y hy, hv.stays (Ty.errs_stored st y hy)⟩
    · exact .inr (.inr ⟨s', m, i, u, g, G, t, x, y, d, e, l, n⟩)

/-! ## What the rules say of a program they accept -/

structure FnOk (P : Prog) (F : Fn) : Prop where
  p : F.p.fine = true
  q : F.q.fine = true
  ret : F.ret.stored = true
  lim : ∀ p w l, .lim p w l ∉ F.needs
  par : ∀ p w, .par p w ∈ F.needs → p < 2 ∧ (F.par p).isFn = true
  meth : ∀ s m w, .meth s m w ∈ F.needs → (P.having (F.bound s) m).length = 1
  fails : ∀ t ∈ F.fails, (∃ p, t = .lk p ∧ p < 2 ∧ (F.par p).isFn = true) ∨ (∃ s m, t = .lm s m ∧ (P.having (F.bound s) m).length = 1) ∨ t.stored = true
  body : ∃ t d, infer real P F [F.inside 0, F.inside 1] F.body = some (t, d) ∧ t.le true F.ret = true ∧ (∀ x ∈ d.rets, x.le true F.ret = true)
    ∧ fewer d.fs F.fails = true ∧ within d.ns F.needs = true

theorem ok_fn {P : Prog} (hP : P.ok real = true) {f : Nat} {F} (h : P.fns[f]? = some F) : FnOk P F := by
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hP
  have h := hP.1.1 F (List.mem_of_getElem? h)
  simp only [Fn.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun p w l hp => by simpa using h4 _ hp, fun p w hp => ?_, fun s m w hp => ?_, fun t ht => ?_, ?_⟩
  · simpa using h4 _ hp
  · simpa [real] using h4 _ hp
  · have := h5 t ht
    cases t <;> first | exact .inl ⟨_, rfl, by simpa using this⟩ | exact .inr (.inl ⟨_, _, rfl, by simpa [real] using this⟩) | exact .inr (.inr this)
  · split at h6
    · rename_i t d e
      simp only [Bool.and_eq_true, List.all_eq_true] at h6
      exact ⟨t, d, e, h6.1.1.1, h6.1.1.2, h6.1.2, h6.2⟩
    · simp at h6

structure ImplOk (P : Prog) (n i g : Nat) (I : Iface) (G : Fn) : Prop where
  fn : P.fns[g]? = some G
  bounds : G.bounds = List.replicate I.tvs []
  p : G.p = { ty := .data n }
  q : G.q = I.q
  ret : G.ret = I.ret
  fails : fewer G.fails I.fails = true
  needs : within G.needs I.needs = true
  waits : .par 1 true ∈ I.needs → .par 1 true ∈ G.needs
  raises : .lk 1 ∈ I.fails → .lk 1 ∈ G.fails

theorem ok_impl {P : Prog} (hP : P.ok real = true) {n i g} (h : P.impl (.data n) i = some g) : ∃ I G, P.ifs[i]? = some I ∧ ImplOk P n i g I G := by
  simp only [Prog.impl, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have e : x.1 = (Key.data n, i) := by simpa using List.find?_some hx
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hP
  have h := hP.2 x (List.mem_of_find?_eq_some hx)
  obtain ⟨⟨k, j⟩, g⟩ := x
  cases e
  simp only [Prog.implOk] at h
  split at h
  · rename_i I F hI hF
    simp only [real, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq, and_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩ := h
    exact ⟨I, F, hI, hF, h1, h2, h3, h4, h5, h6, fun x => h7.resolve_left (· x), fun x => h8.resolve_left (· x)⟩
  · simp at h
theorem ok_iface {P : Prog} (hP : P.ok real = true) {i : Nat} {I} (h : P.ifs[i]? = some I) : I.q.fine = true ∧ I.q.lent = false ∧ I.ret.stored = true
    ∧ (∀ n ∈ I.needs, n.isAtom = true ∨ (∃ w, n = .par 1 w) ∧ I.q.isFn = true) ∧ (∀ t ∈ I.fails, t = .lk 1 ∧ I.q.isFn = true ∨ t.stored = true) := by
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hP
  have h := hP.1.2 I (List.mem_of_getElem? h)
  simp only [Iface.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun n hn => ?_, fun t ht => ?_⟩
  · have := h4 n hn; cases n <;> simp_all [Need.isAtom]
  · have := h5 t ht; cases t <;> simp_all

/-- What `fits` says of a receiver, and where its method is. -/
theorem Means.data {P : Prog} (hP : P.ok real = true) {c s m i v g} (h : Means P c s m i v g) (fr : ∀ F, P.fns[c.f]? = some F → Frame P c F) :
    ∃ n I G, P.impl (.data n) i = some g ∧ P.ifs[i]? = some I ∧ I.name = m ∧ ImplOk P n i g I G ∧ (c.d[s]? = some (.data n) ∨ c.d[s]? = some (.dyn i)) := by
  obtain ⟨F, t, hF, ht, hi, hn, hv, hg⟩ := h
  have hm := (fr F hF).meets s t ht i hi
  have : ∃ n, P.impl (.data n) i = some g ∧ (t = .data n ∨ t = .dyn i) := by
    rcases hm with ⟨n, rfl, _⟩ | rfl
    · cases v <;> simp only [Val.fits, beq_iff_eq, Bool.false_eq_true] at hv
      subst hv; exact ⟨_, hg, .inl rfl⟩
    · cases v <;> simp only [Val.fits, beq_iff_eq, Bool.false_eq_true] at hv
      subst hv; exact ⟨_, by simpa [Prog.find] using hg, .inr rfl⟩
  obtain ⟨n, a, b⟩ := this
  obtain ⟨I, G, hI, o⟩ := ok_impl hP a
  refine ⟨n, I, G, a, hI, ?_, o, b.imp (fun e => by rw [ht, e]) (fun e => by rw [ht, e])⟩
  simpa [Prog.named, hI] using hn

theorem mem_own {n : Need} {ns} : n ∈ ownNs ns ↔ n ∈ ns ∧ n.isAtom = true := by simp [ownNs]
theorem own_within {a b : List Need} (h : within a b = true) : ∀ n ∈ ownNs a, n ∈ ownNs b := by
  intro n hn
  obtain ⟨hn, ha⟩ := mem_own.1 hn
  obtain ⟨x, rfl⟩ := Need.isAtom_iff.1 ha
  exact mem_own.2 ⟨within_atom h hn, rfl⟩
theorem ownFs_fewer {a b : List Ty} (h : fewer a b = true) : ∀ t ∈ ownFs a, t ∈ ownFs b := by
  intro t ht
  simp only [ownFs, List.mem_filter] at *
  exact ⟨fewer_iff.1 h t ht.1, ht.2⟩
theorem byItself_eq {P g G} (h : P.fns[g]? = some G) (b : Bool) : ∀ n, n ∈ byItself P b g ↔ n ∈ ownNs G.needs ∧ (b = true ∨ n.waits = false) := by
  intro n; simp [byItself, h]

/-! ## Calling a function -/

/-- What stands for the type parameters of a call. -/
theorem typesOk_frame {P C F c ts f} (h : typesOk real P C ts F.bounds = true) (fr : Frame P c C) (hF : P.fns[f]? = some F) (a b : Val) :
    Frame P ⟨f, ts.map (·.sub c.d), a, b⟩ F := by
  simp only [typesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hs⟩, hm⟩ := h
  refine ⟨hF, ?_, by simpa using hl, fun s t ht i hi => ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact Ty.sub_stored fr.st (hs x hx)
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    have hb : ∃ bs, F.bounds[s]? = some bs ∧ i ∈ bs := by
      simp only [Fn.bound] at hi
      cases e : F.bounds[s]? with
      | none => simp [e] at hi
      | some bs => exact ⟨bs, rfl, by simpa [e] using hi⟩
    obtain ⟨bs, e, hi⟩ := hb
    have := hm (x, bs) (List.mem_of_getElem? (i := s) (by simp [List.getElem?_zip_eq_some, hx, e])) i hi
    cases x <;> simp only [meets, real, Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.or_false, beq_iff_eq, List.contains_eq_mem,
        decide_eq_true_eq] at this
    · exact .inl ⟨_, rfl, this⟩
    · subst this; exact .inr rfl
    · rename_i s'
      have : ∃ t, c.d[s']? = some t := by
        have : s' < c.d.length := by
          rw [fr.len]
          simp only [Fn.bound] at this
          cases e : C.bounds[s']? with
          | none => simp [e] at this
          | some => exact (List.getElem?_eq_some_iff.1 e).1
        exact ⟨_, List.getElem?_eq_getElem this⟩
      obtain ⟨t, ht⟩ := this
      simpa [Ty.sub, ht] using fr.meets s' t ht i ‹_›
theorem typesOk_meets {P} {C F : Fn} {ts : List Ty} {s : Nat} {t i} (h : typesOk real P C ts F.bounds = true) (ht : ts[s]? = some t) (hi : i ∈ F.bound s) :
    meets real P C t i = true := by
  simp only [typesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  simp only [Fn.bound] at hi
  cases e : F.bounds[s]? with
  | none => simp [e] at hi
  | some bs => exact h.2 (t, bs) (List.mem_of_getElem? (i := s) (by simp [List.getElem?_zip_eq_some, ht, e])) i (by simpa [e] using hi)

/-- A value of a function type under another one, with another way to say what it does. -/
theorem Has.relink {P H c c' v k p q r fs ns fs' ns'} (h : Has P H c v (.fn k p q r fs ns))
    (l : ∀ c0 ns0 fs0, Link P c0 ns0 fs0 c ns fs.errs v → Link P c0 ns0 fs0 c' ns' fs'.errs v) : Has P H c' v (.fn k p q r fs' ns') := by
  cases h with
  | name a b x => exact .name a b (l _ _ _ x)
  | clos fr i a b s x r o e1 e2 e3 lk => exact .clos fr i a b s x r o e1 e2 e3 (l _ _ _ lk)

/-- What is given is a function, seen from the one that gets it. -/
theorem Has.inside {P H c c' v} {F : Fn} {a : Param} {p : Nat} {k t u r fs ns fs1 ns1 d w l} (hf : a.fine = true) (e : a.ty = .fn k t u r fs ns)
    (hd : ∀ x ∈ d, Ty.known x = true) (h : Has P H c v (.fn k (t.sub d) (u.sub d) (r.sub d) fs1 ns1))
    (ho : a.open_ = true → w = true ∨ ∀ n ∈ ns1, n.waits = false) (hn : a.open_ = false → ns1 = ns)
    (hm : a.open_ = false → (F.needs.contains (.par p false) || F.needs.contains (.par p true)) = true → P.limit c' p = some (atoms ns))
    (hl : l = false → fs1.errs = (fs.sub d).errs) (hv : c'.arg p = v) :
    Has P H c' v (Ty.sub d (.fn k t u r (if l then .or fs (.lk p) else fs) (if a.open_ then [.par p w] else limited F p ns))) := by
  simp only [Param.fine, Bool.and_eq_true, e, Ty.known, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨_, kf⟩, kn⟩, _⟩, _⟩ := hf
  refine (Has.relink h (c' := c') fun c0 ns0 fs0 lk => ⟨?_, ?_⟩)
  · cases o : a.open_ with
    | false =>
      have y := ((Link.move (P := P) (c' := c') (fs := []) (fs0 := []) ⟨lk.1, .inl ⟨.inr (by simp), by simp⟩⟩ (hn o ▸ kn) (by simp)).1)
      simp only [Bool.false_eq_true, ite_false, limited]
      split
      · rename_i named
        have x : within ns0 ns = true := by
          rcases lk.1 with ⟨_, b⟩ | ⟨_, _, a', _⟩ | ⟨_, _, _, ⟨m, m', e'⟩, _⟩
          · exact hn o ▸ b
          · exact absurd (kn _ (hn o ▸ a')) (by simp [Need.isAtom])
          · have := kn _ (hn o ▸ m')
            cases m <;> simp_all [Need.covers, Need.isAtom]
        refine .inr (.inr ⟨p, _, atoms ns, ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), Need.covers_refl _⟩, hv, hm o named, fun z => .inr (.inr ?_),
          by rw [atoms_eq kn]; exact x⟩)
        rw [ite_eq_left (List.contains_iff_mem.2 z)]
        exact List.mem_append_left _ (List.mem_singleton.2 rfl)
      · simpa [hn o] using y
    | true =>
      refine .inr (.inl ⟨p, w, by simp, hv, (ho o).imp id fun q => ?_⟩)
      rcases lk.1 with ⟨_, b⟩ | ⟨p', w', a, _, b⟩ | ⟨p', w', l', ⟨m, hm, e⟩, _, _, b, x⟩
      · exact within_still b q
      · rcases b with rfl | b
        · exact absurd (q _ a) (by simp [Need.waits])
        · exact b
      · by_cases z : pause ∈ l'
        · rcases b z with rfl | b | b
          · have y : m.waits = true := by cases m <;> simp_all [Need.covers, Need.waits] <;> grind
            simp [q m hm] at y
          · exact b
          · exact absurd (q _ b) (by simp [Need.waits])
        · exact within_still x (atoms_still z)
  · cases l with
    | true => exact .inr ⟨p, by simp [Ty.sub, Ty.errs], hv⟩
    | false =>
      have := (Link.move (P := P) (c' := c') (ns := []) (ns0 := []) ⟨.inl ⟨.inr (.atoms (by simp)), by simp [within]⟩, lk.2⟩ (by simp)
        (by rw [hl rfl]; exact Ty.errs_known (Ty.sub_known hd kf))).2
      simpa [hl rfl] using this

/-- An argument that may be handed over, seen from the function that gets it. -/
theorem takes_inside {P H C c c' v} {G : Fn} {a : Param} {p : Nat} {t : Ty} {ts gf : List Ty} {fails : List Ty} {needs : List Need} (hf : a.fine = true)
    (hG : P.fns[c'.f]? = some G) (ha : G.par p = a)
    (hn : (∃ w, Need.par p w ∈ needs) → a.isFn = true) (hk : Ty.lk p ∈ fails → a.isFn = true)
    (hs : ∀ x ∈ ts, x.stored = true) (fr : Frame P c C) (hd : c'.d = ts.map (·.sub c.d)) (he : c'.arg p = v)
    (gw : .par p true ∈ needs → Need.par p true ∈ G.needs) (gl : .lk p ∈ fails → Ty.lk p ∈ gf)
    (hp : passes real a p fails needs ts t = true) (h : Has P H c v (t.sub c.d)) :
    Has P H c' v (Ty.sub c'.d (match a.ty with
      | .fn k t u r fs ns => .fn k t u r (if gf.contains (.lk p) then .or fs (.lk p) else fs)
          (if a.open_ then [.par p (G.needs.contains (.par p true))] else limited G p ns)
      | t => t)) := by
  have h := h.le (Ty.le_sub c.d _ _ (show t.le true (a.takes real p fails needs ts t) = true from hp))
  have hd' : ∀ x ∈ c'.d, Ty.known x = true := by
    rw [hd]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact Ty.stored_known (Ty.sub_stored fr.st (hs y hy))
  by_cases hfn : ∃ k t u r fs ns, a.ty = .fn k t u r fs ns
  · obtain ⟨k, x, u, r, fs, ns, e⟩ := hfn
    have shape : ∃ fs1 ns1, a.takes real p fails needs ts t = .fn k (x.sub ts) (u.sub ts) (r.sub ts) fs1 ns1
        ∧ (a.open_ = true → needs.contains (.par p true) = true ∨ ∀ n ∈ ns1, n.waits = false) ∧ (a.open_ = false → ns1 = ns)
        ∧ (fails.contains (.lk p) = false → fs1 = fs.sub ts) := by
      have o : a.open_ = true → ns = [] := by
        intro o
        simp only [Param.fine, Bool.and_eq_true, e, o, Bool.not_true, Bool.false_or] at hf
        have := hf.2; split at this <;> simp_all
      simp only [Param.takes, e, Ty.sub]
      split
      · rename_i e1 e2
        simp only [Ty.fn.injEq] at e1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e1
        refine ⟨_, _, rfl, fun ho => ?_, fun ho => by simp [ho, real], fun hl => by rw [hl]; rfl⟩
        split
        · cases needs.contains (.par p true) <;> simp
        · simp [o ho]
      · exact ⟨_, _, rfl, fun ho => .inr (by simp [o ho]), fun _ => rfl, fun _ => rfl⟩
    obtain ⟨fs1, ns1, e1, h1, h2, h3⟩ := shape
    rw [e1] at h
    simp only [Ty.sub, Ty.sub_comp, ← hd] at h
    simp only [e]
    have lim : a.open_ = false → P.limit c' p = some (atoms ns) := fun o => by
      simp only [Prog.limit, hG, Option.bind_some, Fn.limit, ha, o, e, Bool.false_eq_true, ite_false]
    refine Has.inside (F := G) hf e hd' h (fun o => (h1 o).imp_left fun x => ?_) h2 (fun o _ => lim o) (fun hl => ?_) he
    · simp only [List.contains_eq_mem, decide_eq_true_eq] at *; exact gw x
    · rw [h3 (by simp only [List.contains_eq_mem, decide_eq_false_iff_not] at *; exact fun x => hl (gl x)), Ty.sub_comp, ← hd]
  · have nf : a.isFn = false := by
      simp only [Param.isFn]; split
      · rename_i e; exact absurd ⟨_, _, _, _, _, _, e⟩ hfn
      · simp
    have e1 : a.takes real p fails needs ts t = a.ty.sub ts := by
      have x1 : fails.contains (.lk p) = false := by simp only [List.contains_eq_mem, decide_eq_false_iff_not]; intro x; simp [hk x] at nf
      have x2 : needs.any (fun n => n.covers (.par p false)) = false := by
        rw [Bool.eq_false_iff]; intro x
        obtain ⟨m, hm, x⟩ := List.any_eq_true.1 x
        obtain ⟨w, rfl, _⟩ := Need.par_of x
        simp [hn ⟨w, hm⟩] at nf
      simp only [Param.takes, x1, x2]; split <;> simp_all
    rw [e1, Ty.sub_comp, ← hd] at h
    have : (match a.ty with
      | .fn k t u r fs ns => Ty.fn k t u r (if gf.contains (.lk p) then .or fs (.lk p) else fs)
          (if a.open_ then [.par p (G.needs.contains (.par p true))] else limited G p ns)
      | t => t) = a.ty := by split; · rename_i e; exact absurd ⟨_, _, _, _, _, _, e⟩ hfn
                             · rfl
    rw [this]
    simp only [Param.fine, Bool.and_eq_true] at hf
    exact h.move (Ty.sub_known hd' hf.1.1)

/-! ## What a run keeps -/

structure Heap (P : Prog) (H : List Ty) (h : List Val) : Prop where
  len : H.length = h.length
  has : ∀ (l : Nat) t, H[l]? = some t → t.stored = true ∧ ∃ v, h[l]? = some v ∧ Is P v t
/-- What a slot is for a variable of the call `c`. -/
def Fits (P : Prog) (H : List Ty) (c : Ctx) (x : Var) (s : Slot) : Prop :=
  match x with
  | (true, t) => t.stored = true ∧ ∃ l, s = .loc l ∧ H[l]? = some (t.sub c.d)
  | (false, t) => ∃ v, s = .val v ∧ Has P H c v (t.sub c.d)
structure EnvOk (P : Prog) (H : List Ty) (c : Ctx) (g : List Var) (env : Env) : Prop where
  has : ∀ (x : Nat) y, g[x]? = some y → ∃ s, env.get x = some s ∧ Fits P H c y s
  upTo : env.upTo H.length = true

theorem Fits.more {P H H' c x s} (k : Grows H H') (h : Fits P H c x s) : Fits P H' c x s := by
  obtain ⟨b, t⟩ := x
  cases b with
  | true => obtain ⟨a, l, e, h⟩ := h; exact ⟨a, l, e, k _ _ h⟩
  | false => obtain ⟨v, e, h⟩ := h; exact ⟨v, e, h.more k⟩
theorem EnvOk.more {P H H' c g env} (k : Grows H H') (h : EnvOk P H c g env) : EnvOk P H' c g env :=
  ⟨fun x y e => let ⟨s, a, b⟩ := h.has x y e; ⟨s, a, b.more k⟩, Env.upTo_le k.length h.upTo⟩
theorem EnvOk.put {P H c g env x s} (h : EnvOk P H c g env) (f : Fits P H c x s) : EnvOk P H c (x :: g) (.put s env) := by
  obtain ⟨b, t⟩ := x
  constructor
  · intro y z e
    cases y with
    | zero => obtain rfl : (b, t) = z := by simpa using e
              exact ⟨s, by cases s <;> rfl, f⟩
    | succ y => obtain ⟨s', a, k⟩ := h.has y z (by simpa using e)
                exact ⟨s', by cases s <;> exact a, k⟩
  · cases b with
    | true => obtain ⟨_, l, rfl, e⟩ := f
              simp only [Env.put, Env.upTo, h.upTo, Bool.and_true, decide_eq_true_eq]; exact (List.getElem?_eq_some_iff.1 e).1
    | false => obtain ⟨v, rfl, e⟩ := f
               simp [Env.put, Env.upTo, h.upTo, e.upTo]
theorem EnvOk.nil {P H c} : EnvOk P H c [] .nil := ⟨by simp, rfl⟩

def Ends (P : Prog) (H : List Ty) (c : Ctx) (T : Ty) (d : Did) (r : Res) : Prop :=
  match r.out with
  | .ok v => Has P H c v (T.sub c.d)
  | .err v => Fail P c (close c.d d.fs) r.tr v
  | .ret v => ∃ t ∈ d.rets, Has P H c v (t.sub c.d)
  | .stuck => False
  | .more => True
/-- The run does what `d` says, in the call `c`, and ends with a value of type `T` if it ends that way. -/
def Fine (P : Prog) (c : Ctx) (H : List Ty) (T : Ty) (d : Did) (r : Res) : Prop :=
  ∃ H', Grows H H' ∧ Heap P H' r.heap ∧ Faithful P H' r.tr ∧ Allowed P c d.ns r.tr ∧ Ends P H' c T d r

theorem Fine.done {P c H h v T} (hh : Heap P H h) (hv : Has P H c v (T.sub c.d)) : Fine P c H T {} ⟨.nil, .ok v, h⟩ :=
  ⟨H, .refl _, hh, trivial, trivial, hv⟩
theorem Fine.wider {P c H T T' d d' r} (h : Fine P c H T d r) (hT : T.le true T' = true) (hf : ∀ t ∈ d.fs, t ∈ d'.fs) (hn : ∀ n ∈ d.ns, n ∈ d'.ns)
    (hr : ∀ t ∈ d.rets, t ∈ d'.rets) : Fine P c H T' d' r := by
  obtain ⟨H', a, b, e, f, g⟩ := h
  refine ⟨H', a, b, e, f.move (.inl rfl) (within_sub hn), ?_⟩
  unfold Ends at *
  split <;> simp_all
  · exact g.le (Ty.le_sub _ _ _ hT)
  · exact g.mono (close_mono (fewer_iff.2 hf)) fun _ h => h
  · obtain ⟨t, x, y⟩ := g; exact ⟨t, hr t x, y⟩
theorem Fine.andThen {P c H T T' d d' r k} (h : Fine P c H T d r)
    (hk : ∀ v H' h', Grows H H' → Heap P H' h' → Has P H' c v (T.sub c.d) → Fine P c H' T' d' (k v h')) : Fine P c H T' (d.with d') (r.andThen k) := by
  obtain ⟨H1, a, b, e, f, g⟩ := h
  obtain ⟨tr, o, hp⟩ := r
  have f' : Allowed P c (d.with d').ns tr := f.move (.inl rfl) (within_sub fun n hn => List.mem_append_left _ hn)
  cases o with
  | ok v =>
    obtain ⟨H2, a2, b2, e2, f2, g2⟩ := hk v H1 hp a b g
    refine ⟨H2, a.trans a2, b2, (e.more a2).app e2, f'.app (f2.move (.inl rfl) (within_sub fun n hn => List.mem_append_right _ hn)), ?_⟩
    simp only [Res.andThen, Ends] at *
    split <;> simp_all
    · exact g2.mono (close_mono (fewer_iff.2 fun t ht => List.mem_append_right _ ht)) fun _ h => Tr.failed_right h
    · obtain ⟨t, x, y⟩ := g2; exact ⟨t, List.mem_append_right _ x, y⟩
  | err v => exact ⟨H1, a, b, e, f', g.mono (close_mono (fewer_iff.2 fun t ht => List.mem_append_left _ ht)) fun _ h => h⟩
  | ret v => obtain ⟨t, x, y⟩ := g; exact ⟨H1, a, b, e, f', t, List.mem_append_left _ x, y⟩
  | stuck => exact g.elim
  | more => exact ⟨H1, a, b, e, f', trivial⟩

/-- The rules hold of every expression that is watched for `n` steps. -/
def Sound (P : Prog) (n : Nat) : Prop := ∀ e c F g env H h T d, Frame P c F → EnvOk P H c g env → Heap P H h → infer real P F g e = some (T, d) →
  Fine P c H T d (eval P n c env h e)

/-! ## Calls -/

/-- How a call ended: with a value of type `t`, or a failure that `fails` allows. -/
def Left (P : Prog) (t : Ty) (fails : Val → Prop) : Out → Prop
  | .ok v => Is P v t | .err v => fails v | .ret _ => False | .stuck => False | .more => True

theorem Left.leave {P t f o} (h : Left P t f o) : o.leave = o := by cases o <;> first | rfl | exact h.elim
theorem Left.imp {P t f g o} (h : Left P t f o) (k : ∀ v, o = .err v → f v → g v) : Left P t g o := by
  cases o <;> first | exact h | exact k _ rfl h

/-- A body with all its `return`s. -/
theorem Fine.leave {P c H T d r u} (h : Fine P c H T d r) (hu : u.stored = true) (st : ∀ t ∈ c.d, t.stored = true) (ht : T.le true u = true)
    (hr : ∀ x ∈ d.rets, x.le true u = true) : Left P (u.sub c.d) (Fail P c (close c.d d.fs) r.tr) r.out.leave := by
  obtain ⟨H', _, _, _, _, g⟩ := h
  have hu := Ty.sub_stored st hu
  unfold Ends at g
  cases e : r.out <;> simp only [e] at g <;> simp only [Out.leave, Left]
  · exact (g.le (Ty.le_sub _ _ _ ht)).stays hu
  · exact g
  · obtain ⟨t, x, y⟩ := g; exact (y.le (Ty.le_sub _ _ _ (hr t x))).stays hu

theorem Fail.raised {P c tr v} {F : Fn} (st : ∀ t ∈ c.d, t.stored = true) (h : Fail P c (close c.d F.fails) tr v)
    (hF : ∀ t ∈ F.fails, (∃ p, t = .lk p) ∨ (∃ s m, t = .lm s m) ∨ t.stored = true) : Raised P (·.fits ·) c F.fails tr v := by
  have back : ∀ x ∈ close c.d F.fails, ∃ t ∈ F.fails, x ∈ (t.sub c.d).errs := fun x hx => by simpa [close] using hx
  rcases h with ⟨t, a, b, d⟩ | ⟨p, a, b⟩ | ⟨s, m, i, u, g, G, t, a, b, d, e, l, n⟩
  · obtain ⟨x, hx, k⟩ := back t a
    rcases hF x hx with ⟨p, rfl⟩ | ⟨s, m, rfl⟩ | hs
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at k; subst k; simp [Ty.stored] at b
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at k; subst k; simp [Ty.stored] at b
    · exact .inl ⟨x, hx, hs, (Has.of_errs k (d [] c)).fits⟩
  · obtain ⟨x, hx, k⟩ := back _ a
    rcases hF x hx with ⟨p, rfl⟩ | ⟨s, m, rfl⟩ | hs
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at k; cases k; exact .inr (.inl ⟨p, hx, b⟩)
    · simp [Ty.sub, Ty.errs] at k
    · exact absurd (Ty.errs_stored (Ty.sub_stored st hs) _ k) (by simp [Ty.stored])
  · obtain ⟨x, hx, k⟩ := back _ a
    rcases hF x hx with ⟨p, rfl⟩ | ⟨s, m, rfl⟩ | hs
    · simp [Ty.sub, Ty.errs] at k
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at k; cases k; exact .inr (.inr ⟨s, m, i, u, g, G, t, hx, b, d, e, l, (n [] c).fits⟩)
    · exact absurd (Ty.errs_stored (Ty.sub_stored st hs) _ k) (by simp [Ty.stored])

/-- A function that is entered with what its parameters say keeps its signature. -/
theorem enter_ok {P : Prog} (hP : P.ok real = true) {n} (ih : Sound P n) {c F H h s t} (fr : Frame P c F) (hh : Heap P H h)
    (hs : Fits P H c (F.inside 0) s) (ht : Fits P H c (F.inside 1) t) :
    ∃ H' h' i o, enter P (eval P n) c s t h = ⟨.call (.fn c) o i .nil, o, h'⟩ ∧ Grows H H' ∧ Heap P H' h' ∧ Faithful P H' (.call (.fn c) o i .nil)
      ∧ Allowed P c F.needs i ∧ Left P (F.ret.sub c.d) (Fail P c (close c.d F.fails) i) o := by
  have ok := ok_fn hP fr.fn
  obtain ⟨T, d, e, a, b, f, w⟩ := ok.body
  have hB := ih _ _ _ _ _ _ h _ _ fr ((EnvOk.nil.put ht).put hs) hh e
  have hl := hB.leave ok.ret fr.st a b
  obtain ⟨H', x1, x2, x3, x4, _⟩ := hB
  have hl' : Left P (F.ret.sub c.d) (Fail P c (close c.d F.fails) (eval P n c (.put s (.put t .nil)) h F.body).tr)
      (eval P n c (.put s (.put t .nil)) h F.body).out.leave :=
    Left.imp hl fun _ _ y => y.mono (close_mono f) fun _ h => h
  have hw := x4.move (.inl rfl) w
  refine ⟨H', _, _, _, by simp only [enter, fr.fn]; rfl, x1, x2, ⟨x3, trivial, F, fr.fn, hw, fun v hv => ?_⟩, hw, hl'⟩
  rw [hv] at hl'
  exact Fail.raised fr.st hl' fun t ht => by rcases ok.fails t ht with ⟨p, h, _⟩ | ⟨s, m, h, _⟩ | h <;> simp_all

theorem Fn.plain_iff {F : Fn} (h : F.plain = true) : F.bounds = [] ∧ F.p.lent = false ∧ F.q.lent = false ∧ (∀ n ∈ F.needs, n.isAtom = true)
    ∧ (∀ t ∈ F.fails, t.stored = true) ∧ F.p.ty.closed = true ∧ F.q.ty.closed = true ∧ F.ret.closed = true ∧ ∀ t ∈ F.fails, t.closed = true := by
  simpa [Fn.plain, and_assoc] using h

/-- What a function value did by its own body, seen under a type that it has. -/
theorem Link.uses {P c0 ns0 fs0 c ns fs u o i} (lk : Link P c0 ns0 fs0 c ns fs u) (ha : Allowed P c0 ns0 i) (hf : ∀ v, o = .err v → Fail P c0 fs0 i v) :
    Allowed P c ns (.call (.val u) o i .nil) ∧ ∀ v, o = .err v → Fail P c fs (.call (.val u) o i .nil) v := by
  refine ⟨⟨?_, trivial⟩, fun v hv => ?_⟩
  · rcases lk.1 with ⟨a, b⟩ | ⟨p, w, a, b, d⟩ | ⟨p, w, l, ⟨m, hm, e⟩, b, hl, d, x⟩
    · exact .inl (ha.move a b)
    · exact .inr (.inl ⟨p, w, a, by rw [b], d.imp_right fun x => .inl (ha.still x)⟩)
    · have inner : Allowed P c (l.map .atom) i := ha.move (.inr (Free.of_within x (by simp [Need.isAtom]))) x
      have cond : w = true ∨ i.still ∨ .atom pause ∈ ns := by
        by_cases z : pause ∈ l
        · exact (d z).imp_right (·.imp_left fun y => ha.still y)
        · exact .inr (.inl (inner.still (atoms_still z)))
      cases m <;> simp [Need.covers] at e
      · rename_i q w'
        obtain ⟨rfl, e⟩ := e
        refine .inr (.inl ⟨q, w', hm, by rw [b], ?_⟩)
        rcases cond with c1 | c1 | c1
        · exact .inl (by simpa [c1] using e)
        · exact .inr (.inl c1)
        · by_cases z : pause ∈ l
          · exact .inr (.inr ⟨c1, l, hl, z⟩)
          · exact .inr (.inl (inner.still (atoms_still z)))
      · rename_i q w' k
        obtain ⟨⟨rfl, e⟩, rfl⟩ := e
        exact .inr (.inr (.inl ⟨q, w', k, hm, by rw [b], hl, cond.imp_left (fun c1 => by simpa [c1] using e), inner⟩))
  · rcases lk.2 with ⟨a, b⟩ | ⟨p, a, b⟩
    · rcases a with rfl | a
      · exact (hf v hv).mono b fun _ h => .inr (.inl h)
      · rcases hf v hv with ⟨t, x, y⟩ | ⟨p, x, _⟩ | ⟨s, m, _, _, _, _, _, x, _⟩
        · exact .inl ⟨t, b t x, y⟩
        · exact absurd (a _ x) (by simp [Ty.known])
        · exact absurd (a _ x) (by simp [Ty.known])
    · exact .inr (.inl ⟨p, a, .inl ⟨by rw [b], hv⟩⟩)

/-- A parameter of a function that is used as a value says of itself what its type says. -/
theorem plain_inside {P H c c' v} {F : Fn} {p : Nat} (hF : F.plain = true) (hf : (F.par p).fine = true) (hd : c'.d = []) (hv : c'.arg p = v)
    (h : Has P H c v (F.par p).ty) : Fits P H c' (F.inside p) (.val v) := by
  obtain ⟨_, l1, l2, n, f, c1, c2, _, _⟩ := Fn.plain_iff hF
  have hl : (F.par p).lent = false := by simp only [Fn.par]; split <;> assumption
  have hc : (F.par p).ty.closed = true := by simp only [Fn.par]; split <;> assumption
  have x1 : F.fails.contains (.lk p) = false := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]; intro x; exact absurd (f _ x) (by simp [Ty.stored])
  simp only [Fn.inside, hl, Fits, hd]
  refine ⟨v, rfl, ?_⟩
  split
  · rename_i k t u r fs ns e
    rw [e] at h hc
    simp only [Ty.closed, Bool.and_eq_true] at hc
    have y : ∀ {t : Ty}, t.closed = true → t.sub [] = t := Ty.sub_closed
    have un : (F.needs.contains (.par p false) || F.needs.contains (.par p true)) = false := by
      simp only [Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨fun x => by simpa [Need.isAtom] using n _ x, fun x => by simpa [Need.isAtom] using n _ x⟩
    refine Has.inside (fs1 := fs) (ns1 := ns) (d := []) (F := F) hf e (by simp) (by rw [y hc.1.1.1, y hc.1.1.2, y hc.1.2]; exact h) (fun o => .inr ?_)
      (fun _ => rfl) (fun _ x => by rw [un] at x; cases x) (fun _ => by rw [y hc.2]) hv
    simp only [Param.fine, Bool.and_eq_true, e, o, Bool.not_true, Bool.false_or] at hf
    have := hf.2; split at this <;> simp_all
  · rw [Ty.sub_closed hc]
    exact h.move (by simp only [Param.fine, Bool.and_eq_true] at hf; exact hf.1.1)

/-- A value has one kind of parameters, whatever is said of what it does. -/
theorem Has.same {P H H' c c' u k p q r fs ns k' p' q' r' fs' ns'} (h : Has P H c u (.fn k p q r fs ns)) (h' : Has P H' c' u (.fn k' p' q' r' fs' ns')) :
    p = p' ∧ q = q' := by
  cases h with
  | name a b l => cases h' with | name a' b' l' => obtain rfl := Option.some.inj (a.symm.trans a'); exact ⟨rfl, rfl⟩
  | clos => cases h' with | clos => exact ⟨rfl, rfl⟩
theorem Has.known {P : Prog} (hP : P.ok real = true) {H c u k p q r fs ns} (h : Has P H c u (.fn k p q r fs ns)) : p.known = true ∧ q.known = true := by
  cases h with
  | name a b l =>
    have ok := ok_fn hP a
    have h1 := ok.p; have h2 := ok.q
    simp only [Param.fine, Bool.and_eq_true] at h1 h2
    exact ⟨h1.1.1, h2.1.1⟩
  | clos fr _ _ a b =>
    have st := fun x hx => Ty.stored_known (fr.st x hx)
    exact ⟨Ty.sub_known st a, Ty.sub_known st b⟩

theorem seen {P : Prog} (hP : P.ok real = true) {n} (ih : Sound P n) {c H h u v w k p q r fs ns} (hh : Heap P H h) (hu : Has P H c u (.fn k p q r fs ns))
    (hv : Has P H c v p) (hw : Has P H c w q) :
    ∃ H' h' i o c0 ns0 fs0, apply P (eval P n) u v w h = ⟨.call (.val u) o i .nil, o, h'⟩ ∧ Grows H H' ∧ Heap P H' h' ∧ Faithful P H' i
      ∧ Allowed P c0 ns0 i ∧ Left P r (Fail P c0 fs0 i) o ∧ Link P c0 ns0 fs0 c ns fs.errs u := by
  have kn := hu.known hP
  cases hu with
  | @name _ g G k fs ns a b lk =>
    have ok := ok_fn hP a
    obtain ⟨b0, _, _, pn, pf, _, _, cr, cf⟩ := Fn.plain_iff b
    have fr : Frame P ⟨g, [], v, w⟩ G := ⟨a, by simp, by simp [b0], by simp⟩
    obtain ⟨H', h', i, o, e, x1, x2, x3, x4, x5⟩ := enter_ok hP ih fr hh (s := .val v) (t := .val w)
      (plain_inside (c := c) b ok.p rfl rfl hv) (plain_inside (c := c) b ok.q rfl rfl hw)
    rw [show G.ret.sub [] = G.ret from Ty.sub_closed cr] at x5
    refine ⟨H', h', _, o, ⟨g, [], v, w⟩, G.needs, close [] G.fails, ?_, x1, x2, x3, ⟨.inl x4, trivial⟩,
        x5.imp fun _ _ y => y.mono (fun _ h => h) fun _ h => .inr (.inl h), ?_⟩
    · simp only [apply, e, Res.in, x5.leave]
    · refine ⟨lk.1.imp_left fun y => ⟨.inr (.atoms pn), y.2⟩, lk.2.imp_left fun y => ⟨.inr fun t ht => ?_, y.2⟩⟩
      simp only [close, List.mem_flatMap] at ht
      obtain ⟨x, hx, ht⟩ := ht
      exact Ty.stored_known (Ty.errs_stored (Ty.sub_stored (by simp) (pf x hx)) _ ht)
  | @clos _ F f D a b g env p q u o e t d fs ns fr bl i k1 k2 s l rs e1 e2 e3 lk =>
    have env0 : EnvOk P H ⟨f, D, a, b⟩ g env := by
      refine ⟨fun x y hy => ?_, bl⟩
      obtain ⟨m, t⟩ := y
      cases m with
      | true => obtain ⟨s, l, x1, x2⟩ := e1 x t hy; exact ⟨_, x1, s, l, rfl, x2⟩
      | false => obtain ⟨v, x1⟩ := e2 x t hy; exact ⟨_, x1, v, rfl, e3 x t v hy x1⟩
    have hB := ih _ _ _ _ _ _ h _ _ fr ((env0.put (x := (false, q)) (s := .val w) ⟨w, rfl, hw.move kn.2⟩).put (x := (false, p)) (s := .val v) ⟨v, rfl,
        hv.move kn.1⟩) hh i
    have hl := hB.leave s fr.st l rs
    obtain ⟨H', x1, x2, x3, x4, _⟩ := hB
    exact ⟨H', _, _, _, _, _, _, rfl, x1, x2, x3, x4, hl, lk⟩

/-- A function value that is called does what its type says, whichever type that is. -/
theorem apply_ok {P : Prog} (hP : P.ok real = true) {n} (ih : Sound P n) {c H h u v w k p q r fs ns} (hh : Heap P H h) (hu : Has P H c u (.fn k p q r fs
    ns))
    (hv : Has P H c v p) (hw : Has P H c w q) :
    ∃ H' h' i o, apply P (eval P n) u v w h = ⟨.call (.val u) o i .nil, o, h'⟩ ∧ Grows H H' ∧ Heap P H' h' ∧ Faithful P H' (.call (.val u) o i .nil)
      ∧ Allowed P c ns (.call (.val u) o i .nil) ∧ Left P r (Fail P c fs.errs (.call (.val u) o i .nil)) o := by
  have kn := hu.known hP
  obtain ⟨H', h', i, o, c0, ns0, fs0, e, x1, x2, x3, x4, x5, lk⟩ := seen hP ih hh hu hv hw
  have hf : ∀ v, o = .err v → Fail P c0 fs0 i v := fun v hv => by rw [hv] at x5; exact x5
  have us := lk.uses x4 hf
  refine ⟨H', h', i, o, e, x1, x2, ⟨x3, trivial, Val.upTo_le x1.length hu.upTo, fun c2 k2 p2 q2 r2 fs2 ns2 hu2 => ?_⟩, us.1, x5.imp fun v hv _ => us.2 v hv⟩
  obtain ⟨rfl, rfl⟩ := hu.same hu2
  obtain ⟨_, _, i2, o2, c02, ns02, fs02, e2, _, _, _, y4, y5, lk2⟩ := seen hP ih hh (hu2.back x1 hu.upTo) (hv.move kn.1) (hw.move kn.2)
  rw [e] at e2
  simp only [Res.mk.injEq, Tr.call.injEq] at e2
  obtain ⟨⟨_, rfl, rfl, _⟩, _, _⟩ := e2
  exact lk2.uses y4 fun v hv => by rw [hv] at y5; exact y5

theorem Ty.le_fn : ∀ {t : Ty} {k p q r fs ns}, t.le true (.fn k p q r fs ns) = true → t.peel = .never ∨ ∃ k' fs' ns', t.peel = .fn k' p q r fs' ns' := by
  intro t
  induction t <;> intro k p q r fs ns h <;> simp only [Ty.le, beq_iff_eq, reduceCtorEq] at h
  case never => exact .inl rfl
  case box a ih => simp only [Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or] at h; exact ih h
  case fn =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, _⟩ := h
    exact .inr ⟨_, _, _, rfl⟩

/-- What a given function does counts for the caller by the type of the argument. -/
theorem arg_does {P H c v} {a : Param} {p : Nat} {fails needs ts} {t : Ty} (ha : a.isFn = true) (hp : passes real a p fails needs ts t = true) (h : Has P H
    c v (t.sub c.d)) :
    ∃ k x u r fs, Has P H c v (.fn k x u r fs t.does.1) ∧ fs.errs = close c.d t.does.2 := by
  have hp : t.le true (a.takes real p fails needs ts t) = true := hp
  have : ∃ k x u r fs ns, a.takes real p fails needs ts t = .fn k x u r fs ns := by
    simp only [Param.isFn, Bool.and_eq_true] at ha
    have ha := ha.2; split at ha
    · rename_i e; simp only [Param.takes, e, Ty.sub]; split
      · exact ⟨_, _, _, _, _, _, rfl⟩
      · exact ⟨_, _, _, _, _, _, rfl⟩
    · simp at ha
  obtain ⟨k, x, u, r, fs, ns, e⟩ := this
  rw [e] at hp
  have h := h.peel
  rw [Ty.peel_sub] at h
  rcases Ty.le_fn hp with y | ⟨k', fs', ns', y⟩
  · rw [y] at h; cases h
  · rw [y] at h
    simp only [Ty.does, y]
    exact ⟨_, _, _, _, _, h, Ty.errs_sub _ _⟩

theorem one_of {i : Nat} {l : List Nat} (h : i ∈ l) (k : l.length = 1) : l = [i] := by
  match l, k with | [x], _ => simp at h; simp [h]
theorem mem_having {P : Prog} {i m : Nat} {bs} : i ∈ P.having bs m ↔ i ∈ bs ∧ P.named i m = true := by simp [Prog.having]

/-- What `s.m` in a clause stands for covers what the method did, whichever type `s` is in this call. -/
theorem behind_ok {P : Prog} (hP : P.ok real = true) {c C c'} {G : Fn} {ts s m i v g} (fr : Frame P c C) (fr' : Frame P c' G) (hd : c'.d = ts.map (·.sub
    c.d))
    (ht : typesOk real P C ts G.bounds = true) (one : (P.having (G.bound s) m).length = 1) (h : Means P c' s m i v g) : ∃ K, P.fns[g]? = some K ∧
    (((∀ n ∈ ownNs K.needs, n ∈ (behind P C (G.bound s) ((Ty.tv s).sub ts) m).1) ∧ ∀ t ∈ ownFs K.fails, t ∈ (behind P C (G.bound s) ((Ty.tv s).sub ts) m).2)
      ∨ ∃ s' w, behind P C (G.bound s) ((Ty.tv s).sub ts) m = ([.meth s' m w], [.lm s' m]) ∧ Means P c s' m i v g ∧ ∀ n ∈ ownNs K.needs, n.waits = true
          → w = true) := by
  obtain ⟨n, I, K, him, hI, hnm, io, hty⟩ := h.data hP fun F hF => by obtain rfl := Option.some.inj (fr'.fn.symm.trans hF); exact fr'
  obtain ⟨G', t, hG, htt, hi, hn, hv, hg⟩ := h
  obtain rfl := Option.some.inj (fr'.fn.symm.trans hG)
  refine ⟨K, io.fn, ?_⟩
  have hx : ∃ x, ts[s]? = some x ∧ x.sub c.d = t := by simpa [hd] using htt
  obtain ⟨x, hx, rfl⟩ := hx
  have hm := typesOk_meets ht hx hi
  have hh := one_of (mem_having.2 ⟨hi, hn⟩) one
  have e : (Ty.tv s).sub ts = x := by simp [Ty.sub, hx]
  rw [e]
  cases x <;> simp only [meets, Bool.false_eq_true] at hm
  case data n' =>
    have : n' = n := by simpa [htt, Ty.sub] using hty
    subst this
    left; simp [behind, hh, him, io.fn]
  case dyn j =>
    have : i = j := by simpa [real] using hm
    subst this
    left; simp only [behind, hI, hnm, ite_true]
    exact ⟨own_within io.needs, ownFs_fewer io.fails⟩
  case tv s' =>
    right
    refine ⟨s', _, rfl, ⟨C, _, fr.fn, ?_, by simpa using hm, hn, hv, hg⟩, fun y hy hw => ?_⟩
    · simp only [Ty.sub]
      have : s' < c.d.length := by
        rw [fr.len]; simp only [Fn.bound] at hm
        cases e : C.bounds[s']? with
        | none => simp [e] at hm
        | some => exact (List.getElem?_eq_some_iff.1 e).1
      simp [List.getElem?_eq_getElem this]
    · simp only [Prog.methWaits, List.any_eq_true]
      exact ⟨i, mem_having.2 ⟨by simpa using hm, hn⟩, by simpa [hI] using ⟨y, own_within io.needs y hy, hw⟩⟩

theorem call_fills {P : Prog} (hP : P.ok real = true) {H c C c'} {G : Fn} {ts} {ta tb : Ty} (fr : Frame P c C) (fr' : Frame P c' G) (hd : c'.d = ts.map
    (·.sub c.d))
    (ht : typesOk real P C ts G.bounds = true) (ha : G.p.lent = false → passes real G.p 0 G.fails G.needs ts ta = true ∧ Has P H c c'.a (ta.sub c.d))
    (hb : G.q.lent = false → passes real G.q 1 G.fails G.needs ts tb = true ∧ Has P H c c'.b (tb.sub c.d)) :
    Fills P H c' G.needs c (needsOf real P C G ts ta tb) ∧ FillsF P H c' (close c'.d G.fails) c (close c.d (failsOf P C G ts ta tb)) := by
  have ok := ok_fn hP fr'.fn
  have arg : ∀ p < 2, (G.par p).isFn = true → ∃ k x u r fs, Has P H c (c'.arg p) (.fn k x u r fs (if p = 0 then ta else tb).does.1)
      ∧ fs.errs = close c.d (if p = 0 then ta else tb).does.2 := by
    intro p hp hf
    have hl : (G.par p).lent = false := by simp only [Param.isFn, Bool.and_eq_true, Bool.not_eq_true'] at hf; exact hf.1
    match p, hp with
    | 0, _ => obtain ⟨x, y⟩ := ha hl; exact arg_does hf x y
    | 1, _ => obtain ⟨x, y⟩ := hb hl; exact arg_does hf x y
  have mem : ∀ n ∈ G.needs, ∀ m ∈ needsOf real P C { G with needs := [n] } ts ta tb, m ∈ needsOf real P C G ts ta tb := fun n hn m hm => by
    simp only [needsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
    exact List.mem_flatMap.2 ⟨n, hn, hm⟩
  have memP : ∀ p w, .par p w ∈ G.needs → ∀ m ∈ charge real w (if p = 0 then ta else tb).does.1, m ∈ needsOf real P C G ts ta tb :=
    fun p w hp m hm => mem _ hp m (by simpa [needsOf] using hm)
  have memM : ∀ s n w, .meth s n w ∈ G.needs → ∀ m ∈ (behind P C (G.bound s) ((Ty.tv s).sub ts) n).1, m ∈ needsOf real P C G ts ta tb :=
    fun s n w hp m hm => mem _ hp m (by simpa [needsOf, Fn.bound] using hm)
  have back : ∀ x ∈ close c'.d G.fails, (∃ p, x = .lk p ∧ .lk p ∈ G.fails ∧ p < 2 ∧ (G.par p).isFn = true)
      ∨ (∃ s m, x = .lm s m ∧ .lm s m ∈ G.fails ∧ (P.having (G.bound s) m).length = 1) ∨ (x.stored = true ∧ ∃ t ∈ G.fails, t.stored = true
          ∧ x ∈ (t.sub c'.d).errs) := by
    intro x hx
    simp only [close, List.mem_flatMap] at hx
    obtain ⟨t, h, hx⟩ := hx
    rcases ok.fails t h with ⟨p, rfl, a, b⟩ | ⟨s, m, rfl, a⟩ | hs
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at hx; exact .inl ⟨p, hx, h, a, b⟩
    · simp only [Ty.sub, Ty.errs, List.mem_singleton] at hx; exact .inr (.inl ⟨s, m, hx, h, a⟩)
    · exact .inr (.inr ⟨Ty.errs_stored (Ty.sub_stored fr'.st hs) _ hx, t, h, hs, hx⟩)
  have memF : ∀ t ∈ G.fails, ∀ y ∈ ((match t with
      | .lk p => (if p = 0 then ta else tb).does.2
      | .lm s m => (behind P C (G.bound s) ((Ty.tv s).sub ts) m).2
      | t => (t.sub ts).errs) : List Ty),
      ∀ x ∈ (y.sub c.d).errs, x ∈ close c.d (failsOf P C G ts ta tb) :=
    fun t ht y hy x hx => List.mem_flatMap.2 ⟨y, List.mem_flatMap.2 ⟨t, ht, by cases t <;> exact hy⟩, hx⟩
  refine ⟨⟨fun a ha => mem _ ha _ (by simp [needsOf]), ok.lim, fun p b hp => ?_, fun s m b hp i v g mn => ?_⟩, ⟨fun x hx hs => ?_, fun p hp => ?_,
      fun s m hp i v g mn K hK => ?_⟩⟩
  · obtain ⟨x, y⟩ := ok.par p b hp
    obtain ⟨k, x, u, r, fs, hv, _⟩ := arg p x y
    exact ⟨k, x, u, r, fs, _, hv, within_sub fun n hn => memP p b hp n hn⟩
  · obtain ⟨K, hK, ⟨x, _⟩ | ⟨s', w, x, y, z⟩⟩ := behind_ok hP fr fr' hd ht (ok.meth s m b hp) mn
    · exact .inl (within_sub fun n hn => memM s m b hp n (x n ((byItself_eq hK b n).1 hn).1))
    · refine .inr ⟨s', w, memM s m b hp _ (by simp [x]), y, fun n hn => ?_⟩
      have := ((byItself_eq hK b n).1 hn).1
      refine (byItself_eq hK w n).2 ⟨this, ?_⟩
      cases e : n.waits
      · exact .inr rfl
      · exact .inl (z n this e)
  · rcases back x hx with ⟨p, rfl, _⟩ | ⟨s, m, rfl, _⟩ | ⟨_, t, ht, st, k⟩
    · simp [Ty.stored] at hs
    · simp [Ty.stored] at hs
    · rw [hd, ← Ty.sub_comp, Ty.errs_sub] at k
      obtain ⟨y, hy, k⟩ := List.mem_flatMap.1 k
      exact memF t ht y (by cases t <;> first | exact hy | simp [Ty.stored] at st) x k
  · rcases back _ hp with ⟨p', e, h, a, b⟩ | ⟨s, m, e, _⟩ | ⟨h, _⟩
    · cases e
      obtain ⟨k, x, u, r, fs, hv, hf⟩ := arg p a b
      refine ⟨k, x, u, r, fs, _, hv, fun t ht => ?_⟩
      rw [hf] at ht
      obtain ⟨y, hy, k⟩ := List.mem_flatMap.1 ht
      exact memF _ h y hy t k
    · cases e
    · simp [Ty.stored] at h
  · rcases back _ hp with ⟨p', e, _⟩ | ⟨s', m', e, h, one⟩ | ⟨h, _⟩
    · cases e
    · cases e
      obtain ⟨K', hK', ⟨_, x⟩ | ⟨s', w, x, y, _⟩⟩ := behind_ok hP fr fr' hd ht one mn
      · obtain rfl := Option.some.inj (hK.symm.trans hK')
        refine .inl fun t ht z hz => memF _ h t (x t ht) z ?_
        simp only [ownFs, List.mem_filter, Bool.and_eq_true] at ht
        rwa [Ty.sub_closed ht.2.2]
      · exact .inr ⟨s', memF _ h (.lm s' m) (by simp [x]) _ (by simp [Ty.sub, Ty.errs]), y⟩
    · simp [Ty.stored] at h

theorem recv_ok {P : Prog} (hP : P.ok real = true) {H c C i I ts t ns fs v} (hI : P.ifs[i]? = some I) (fr : Frame P c C)
    (ho : ownOf real P C i I ts t = some (ns, fs)) (hv : Has P H c v (t.sub c.d)) :
    ∃ n g K, ImplOk P n i g I K ∧ v.self i = .data n ∧ P.find i v = some g
      ∧ (ns = ownNs I.needs ∨ ∃ s w, ns = [.meth s I.name w] ∧ Means P c s I.name i v g ∧ ∀ n ∈ ownNs I.needs, n.waits = true → w = true)
      ∧ (fs = ((I.fails.filter Ty.stored).flatMap fun t => (t.sub ts).errs)
        ∨ ∃ s, fs = .lm s I.name :: ((I.fails.filter fun t => t.stored && !t.closed).flatMap fun t => (t.sub ts).errs) ∧ Means P c s I.name i v g) := by
  have hv := hv.peel
  rw [Ty.peel_sub] at hv
  have hnm : P.named i I.name = true := by simp [Prog.named, hI]
  have of_n : ∀ n, (P.impl (.data n) i).isSome = true → v = .data n ∨ v = .dyn i n → ∃ g K, ImplOk P n i g I K ∧ v.self i = .data n
      ∧ P.find i v = some g := by
    intro n hn hv
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨I', K, hI', io⟩ := ok_impl hP hg
    obtain rfl := Option.some.inj (hI.symm.trans hI')
    exact ⟨g, K, io, by rcases hv with rfl | rfl <;> simp [Val.self], by rcases hv with rfl | rfl <;> simp [Prog.find, hg]⟩
  have of_m : ∀ x, Meets P x i → Has P H c v x → ∃ n g K, ImplOk P n i g I K ∧ v.self i = .data n ∧ P.find i v = some g := by
    rintro x (⟨n, rfl, hn⟩ | rfl) hv
    · cases hv; obtain ⟨g, K, a⟩ := of_n n hn (.inl rfl); exact ⟨n, g, K, a⟩
    · cases hv with | dyn hn => obtain ⟨g, K, a⟩ := of_n _ hn (.inr rfl); exact ⟨_, g, K, a⟩
  simp only [ownOf] at ho
  split at ho
  · rename_i s e
    rw [e] at hv
    split at ho
    · rename_i hb
      have hb : i ∈ C.bound s := by simpa using hb
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨x, hx⟩ : ∃ x, c.d[s]? = some x := by
        have : s < c.d.length := by
          rw [fr.len]; simp only [Fn.bound] at hb
          cases e : C.bounds[s]? with
          | none => simp [e] at hb
          | some => exact (List.getElem?_eq_some_iff.1 e).1
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have hm := fr.meets s x hx i hb
      have hv : Has P H c v x := by
        simp only [Ty.sub, hx, Option.getD_some] at hv
        rcases hm with ⟨n, rfl, _⟩ | rfl <;> exact hv
      obtain ⟨n, g, K, io, h1, h2⟩ := of_m x hm hv
      have mn : Means P c s I.name i v g := ⟨C, x, fr.fn, hx, hb, hnm, hv.fits, h2⟩
      refine ⟨n, g, K, io, h1, h2, ?_, ?_⟩
      · rw [← ho.1]; split
        · refine .inr ⟨s, _, rfl, mn, fun n hn hw => ?_⟩
          simp only [Prog.methWaits, List.any_eq_true]
          exact ⟨i, mem_having.2 ⟨hb, hnm⟩, by simpa [hI] using ⟨n, hn, hw⟩⟩
        · exact .inl rfl
      · rw [← ho.2]; split
        · exact .inr ⟨s, rfl, mn⟩
        · exact .inl rfl
    · simp at ho
  · rename_i n e
    rw [e] at hv
    split at ho
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨n, g, K, io, h1, h2⟩ := of_m _ (.inl ⟨n, rfl, hn⟩) hv
      exact ⟨n, g, K, io, h1, h2, .inl ho.1.symm, .inl ho.2.symm⟩
    · simp at ho
  · rename_i j e
    rw [e] at hv
    split at ho
    · rename_i hn
      obtain rfl : i = j := by simpa [meets, real] using hn
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨n, g, K, io, h1, h2⟩ := of_m _ (.inr rfl) hv
      exact ⟨n, g, K, io, h1, h2, .inl ho.1.symm, .inl ho.2.symm⟩
    · simp at ho
  · simp at ho

theorem meth_ok {P : Prog} (hP : P.ok real = true) {n} (ih : Sound P n) {H c C i I ts ta tb ns fs v w h} (hI : P.ifs[i]? = some I) (fr : Frame P c C)
    (hh : Heap P H h) (ho : ownOf real P C i I ts ta = some (ns, fs)) (hv : Has P H c v (ta.sub c.d)) (hw : Has P H c w (tb.sub c.d))
    (hl : ts.length = I.tvs) (hs : ∀ t ∈ ts, t.stored = true) (hp : passes real I.q 1 I.fails I.needs ts tb = true) :
    Fine P c H (I.ret.sub ts) {
        fs := fs ++ (if I.fails.contains (.lk 1) then tb.does.2 else [])
        ns := ns ++ (if (I.needs.any fun n => n.covers (.par 1 false)) && real.handedM
          then charge real (I.needs.any fun n => n.covers (.par 1 true)) tb.does.1 else []) }
      (match P.find i v with
      | some g => (enter P (eval P n) ⟨g, ts.map (·.sub c.d), v.self i, w⟩ (.val (v.self i)) (.val w) h).in (.meth i v g)
      | none => ⟨.nil, .stuck, h⟩) := by
  obtain ⟨m, g, K, io, h1, h2, hn, hf⟩ := recv_ok hP hI fr ho hv
  obtain ⟨iq, il, ir, inn, ifs⟩ := ok_iface hP hI
  rw [h2, h1]
  have fr' : Frame P ⟨g, ts.map (·.sub c.d), .data m, w⟩ K := by
    refine ⟨io.fn, ?_, by simp [io.bounds, hl], fun s t _ j hj => ?_⟩
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact Ty.sub_stored fr.st (hs x hx)
    · simp only [Fn.bound, io.bounds, List.getElem?_replicate] at hj
      split at hj <;> simp at hj
  have s0 : Fits P H ⟨g, ts.map (·.sub c.d), .data m, w⟩ (K.inside 0) (.val (.data m)) := by
    simp only [Fn.inside, Fn.par, ite_eq_left, io.p]; exact ⟨_, rfl, .data⟩
  have ifn : (∃ w, Need.par 1 w ∈ I.needs) → I.q.isFn = true := by
    rintro ⟨w, hw⟩; rcases inn _ hw with x | ⟨_, x⟩
    · simp [Need.isAtom] at x
    · exact x
  have ilk : Ty.lk 1 ∈ I.fails → I.q.isFn = true := by
    intro x; rcases ifs _ x with ⟨_, x⟩ | x
    · exact x
    · simp [Ty.stored] at x
  have s1 : Fits P H ⟨g, ts.map (·.sub c.d), .data m, w⟩ (K.inside 1) (.val w) := by
    have e : K.par 1 = I.q := io.q
    simp only [Fn.inside, e, il]
    exact ⟨w, rfl, takes_inside iq io.fn e ifn ilk hs fr rfl rfl io.waits io.raises hp hw⟩
  obtain ⟨H', h', j, o, e, x1, x2, x3, x4, x5⟩ := enter_ok hP ih fr' hh s0 s1
  simp only [e, Res.in, x5.leave]
  have fills : ∀ U : List Need, (∀ n ∈ ownNs K.needs, n ∈ U) → (∀ n ∈ (if (I.needs.any fun n => n.covers (.par 1 false)) && real.handedM
      then charge real (I.needs.any fun n => n.covers (.par 1 true)) tb.does.1 else []), n ∈ U) →
      Fills P H' ⟨g, ts.map (·.sub c.d), .data m, w⟩ K.needs c U := by
    intro U u1 u2
    refine ⟨fun a ha => u1 _ (mem_own.2 ⟨ha, rfl⟩), (ok_fn hP io.fn).lim, fun p b hb => ?_, fun s m b hb => ?_⟩
    · obtain ⟨b', hy, hw'⟩ := within_par io.needs hb
      rcases inn _ hy with x | ⟨⟨_, x⟩, q⟩
      · simp [Need.isAtom] at x
      · cases x
        obtain ⟨k, x, u, r, fs, z, _⟩ := arg_does q hp hw
        refine ⟨k, x, u, r, fs, _, z.more x1, within_sub fun n hn => u2 n ?_⟩
        rw [ite_eq_left]
        · obtain ⟨hn, f⟩ := List.mem_filter.1 hn
          refine List.mem_filter.2 ⟨hn, ?_⟩
          cases b with
          | false =>
            cases h : (I.needs.any fun n => n.covers (.par 1 true))
            · exact f
            · rfl
          | true =>
            have : (I.needs.any fun n => n.covers (.par 1 true)) = true :=
              List.any_eq_true.2 ⟨_, hy, by simp [Need.covers, hw' rfl]⟩
            simp [this]
        · simp only [real, Bool.and_true, List.any_eq_true]; exact ⟨_, hy, by simp [Need.covers]⟩
    · obtain ⟨b', hy, _⟩ := within_meth io.needs hb
      rcases inn _ hy with x | ⟨⟨_, x⟩, _⟩
      · simp [Need.isAtom] at x
      · cases x
  have xn := own_within io.needs
  refine ⟨H', x1, x2, ⟨x3, trivial, trivial⟩, ⟨?_, trivial⟩, ?_⟩
  · have inner := Allowed.move (c' := ⟨g, ts.map (·.sub c.d), .data m, w⟩) (.inl rfl) (within_refl _) x4
    rcases hn with rfl | ⟨s, b, rfl, mn, hb⟩
    · exact .inl ⟨.inl (Allowed.through (fills _ (fun n hn => List.mem_append_left _ (xn n hn)) fun n hn => List.mem_append_right _ hn) x3.1 x4), trivial⟩
    · refine .inr (.inr (.inr ⟨s, I.name, b, i, v, g, by simp, rfl, mn, ⟨.inl (Allowed.through (fills _ (fun n hn => ?_) fun n hn => ?_) x3.1 x4), trivial⟩⟩))
      · refine List.mem_append_right _ ((byItself_eq io.fn b n).2 ⟨hn, ?_⟩)
        cases e : n.waits
        · exact .inr rfl
        · exact .inl (hb n (xn n hn) e)
      · exact List.mem_append_left _ (List.mem_append_right _ hn)
  · cases o with
    | ok y =>
      have : Is P y (K.ret.sub (ts.map (·.sub c.d))) := x5
      rw [io.ret, ← Ty.sub_comp] at this
      exact this _ _
    | err y =>
      have back : ∀ x ∈ close (ts.map (·.sub c.d)) K.fails, x = .lk 1 ∧ .lk 1 ∈ I.fails ∧ I.q.isFn = true
          ∨ ∃ t ∈ I.fails, t ∈ K.fails ∧ t.stored = true ∧ x ∈ (t.sub (ts.map (·.sub c.d))).errs := by
        intro x hx
        obtain ⟨t, h, hx⟩ := List.mem_flatMap.1 hx
        have h' := fewer_iff.1 io.fails t h
        rcases ifs t h' with ⟨rfl, q⟩ | q
        · exact .inl ⟨by simpa [Ty.sub, Ty.errs] using hx, h', q⟩
        · exact .inr ⟨t, h', h, q, hx⟩
      have st : ∀ t : Ty, t.stored = true → (t.sub (ts.map (·.sub c.d))).stored = true := fun t => Ty.sub_stored fr'.st
      have x5 : Fail P ⟨g, ts.map (·.sub c.d), .data m, w⟩ (close (ts.map (·.sub c.d)) K.fails) j y := x5
      show Fail P c (close c.d _) _ y
      rw [close_append]
      rcases x5 with ⟨t, a, b, d⟩ | ⟨p, a, b⟩ | ⟨s, m, _, _, _, _, _, a, _⟩
      · rcases back t a with ⟨rfl, _⟩ | ⟨t0, i0, k0, s0, z⟩
        · simp [Ty.stored] at b
        · have deep : ∀ L : List Ty, t0 ∈ L → t ∈ close c.d (L.flatMap fun t => (t.sub ts).errs) := by
            intro L hL
            rw [← Ty.sub_comp, Ty.errs_sub] at z
            obtain ⟨y, hy, z⟩ := List.mem_flatMap.1 z
            exact List.mem_flatMap.2 ⟨y, List.mem_flatMap.2 ⟨t0, hL, hy⟩, z⟩
          rcases hf with rfl | ⟨s, rfl, mn⟩
          · exact .inl ⟨t, List.mem_append_left _ (deep _ (by simp [i0, s0])), b, d⟩
          · cases cl : t0.closed with
            | false =>
              have := deep (I.fails.filter fun t => t.stored && !t.closed) (by simp [i0, s0, cl])
              refine .inl ⟨t, List.mem_append_left _ ?_, b, d⟩
              obtain ⟨y, hy, z⟩ := List.mem_flatMap.1 this
              exact List.mem_flatMap.2 ⟨y, List.mem_cons_of_mem _ hy, z⟩
            | true =>
              rw [Ty.sub_closed cl] at z
              exact .inr (.inr ⟨s, I.name, i, v, g, K, t0, by simp [close, Ty.sub, Ty.errs], mn, .inl ⟨rfl, rfl⟩, io.fn, by simp [ownFs, k0, s0, cl],
                fun H c => .of_errs z (d H c)⟩)
      · rcases back _ a with ⟨e, i0, q⟩ | ⟨t0, _, _, s0, z⟩
        · cases e
          obtain ⟨k, x, u, r, fs, z, zf⟩ := arg_does q hp hw
          refine (x3.1.failed (z.more x1) b).mono (fun t ht => ?_) fun _ h => .inr (.inl (.inr (.inl h)))
          rw [zf] at ht
          exact List.mem_append_right _ (by simpa [i0] using ht)
        · exact absurd (Ty.errs_stored (st _ s0) _ z) (by simp [Ty.stored])
      · rcases back _ a with ⟨e, _⟩ | ⟨t0, _, _, s0, z⟩
        · cases e
        · exact absurd (Ty.errs_stored (st _ s0) _ z) (by simp [Ty.stored])
    | ret => exact x5.elim
    | stuck => exact x5.elim
    | more => trivial

/-! ## Every expression -/

theorem Fine.same {P c H T T' d d' r} (h : Fine P c H T d r) (hT : T.le true T' = true) (hd : d = d') : Fine P c H T' d' r :=
  h.wider hT (hd ▸ fun _ h => h) (hd ▸ fun _ h => h) (hd ▸ fun _ h => h)
theorem Fine.left {P c H T T' d r} (d' : Did) (h : Fine P c H T d r) (hT : T.le true T' = true) : Fine P c H T' (d.with d') r :=
  h.wider hT (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _)
theorem Fine.right {P c H T T' d' r} (d : Did) (h : Fine P c H T d' r) (hT : T.le true T' = true) : Fine P c H T' (d.with d') r :=
  h.wider hT (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _)
theorem Fine.after {P c H H' T s tr} {d d' : Did} (g : Grows H H') (f : Faithful P H' tr) (a : Allowed P c d.ns tr) (h : Fine P c H' T d' s) :
    Fine P c H T (d.with d') ⟨tr.app s.tr, s.out, s.heap⟩ := by
  obtain ⟨H2, a2, b2, e2, f2, g2⟩ := h
  refine ⟨H2, g.trans a2, b2, (f.more a2).app e2, (a.move (.inl rfl) (within_sub fun n hn => List.mem_append_left _ hn)).app
    (f2.move (.inl rfl) (within_sub fun n hn => List.mem_append_right _ hn)), ?_⟩
  simp only [Ends] at *
  split <;> simp_all
  · exact g2.mono (close_mono (fewer_iff.2 fun t ht => List.mem_append_right _ ht)) fun _ h => Tr.failed_right h
  · obtain ⟨t, x, y⟩ := g2; exact ⟨t, List.mem_append_right _ x, y⟩

theorem join_le {t u v : Ty} (h : t.join real u = some v) : t.le true v = true ∧ u.le true v = true := by
  cases t <;> simp only [Ty.join] at h
  case never => obtain rfl := Option.some.inj h; exact ⟨rfl, Ty.le_refl _⟩
  case fn k p q r fs ns =>
    cases u <;> simp only [reduceCtorEq] at h
    case fn k' p' q' r' fs' ns' =>
      split at h
      · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e
        simp only [real, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_⟩ <;> simp only [Ty.le, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Ty.errs, fewer_iff]
        · exact ⟨by cases k <;> cases k' <;> rfl, fun _ h => List.mem_append_left _ h, within_sub fun _ h => List.mem_append_left _ h⟩
        · exact ⟨by cases k <;> cases k' <;> rfl, fun _ h => List.mem_append_right _ h, within_sub fun _ h => List.mem_append_right _ h⟩
      · simp at h
    case never => obtain rfl := Option.some.inj h; exact ⟨Ty.le_refl _, rfl⟩
  all_goals
    split at h
    · rename_i e; obtain rfl := Option.some.inj h; exact ⟨Ty.le_refl _, e⟩
    · simp at h

theorem arm_ok {rest k fs w} (h : armOf real rest k fs = some w) : ∀ x ∈ fs, ∃ m u, x = .tag m u ∧ (m = k → u = w) ∧ (rest = false → m = k) := by
  have hf : ∀ x ∈ fs, (match x with
      | .tag m u => if m = k then !real.oneTag || w == u else rest || !real.allTags
      | _ => if rest then !real.openTag else !real.allTags) = true := by
    simp only [armOf] at h
    split at h
    · simp at h
    · rw [Option.ite_none_right_eq_some] at h
      obtain ⟨a, h⟩ := h
      obtain rfl := Option.some.inj h
      exact List.all_eq_true.1 a
  intro x hx
  have := hf x hx
  cases x <;> simp only [real, Bool.not_true, ite_self, Bool.false_eq_true] at this
  case tag m u =>
    refine ⟨m, u, rfl, fun e => ?_, fun e => ?_⟩
    · simp [e] at this; exact this.symm
    · by_cases q : m = k
      · exact q
      · simp [q, e] at this

/-- What a `catch` gets is of a type that its pattern was checked for. -/
theorem caught {P c tr v rest k fs w} (h : armOf real rest k fs = some w) (hf : Fail P c (close c.d fs) tr v) :
    ∃ m v', v = .tag m v' ∧ (m = k → Is P v' (w.sub c.d)) ∧ (rest = false → m = k) := by
  have back : ∀ x ∈ close c.d fs, ∃ m u, x = .tag m (u.sub c.d) ∧ (m = k → u = w) ∧ (rest = false → m = k) := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨m, u, rfl, a⟩ := arm_ok h t ht
    exact ⟨m, u, by simpa [Ty.sub, Ty.errs] using hx, a⟩
  rcases hf with ⟨t, a, b, d⟩ | ⟨p, a, _⟩ | ⟨s, m, _, _, _, _, _, a, _⟩
  · obtain ⟨m, u, rfl, y, z⟩ := back t a
    have := d [] c
    cases this with | tag x => exact ⟨m, _, rfl, fun e => y e ▸ x.stays (by simpa [Ty.stored] using b), z⟩
  · obtain ⟨_, _, e, _⟩ := back _ a; cases e
  · obtain ⟨_, _, e, _⟩ := back _ a; cases e

theorem Heap.push {P H h v t} (hh : Heap P H h) (ht : t.stored = true) (hv : Is P v t) : Heap P (H ++ [t]) (h ++ [v]) := by
  refine ⟨by simp [hh.len], fun l u e => ?_⟩
  have hl := hh.len
  rcases Nat.lt_or_ge l H.length with k | k
  · rw [List.getElem?_append_left k] at e
    obtain ⟨a, x, b, d⟩ := hh.has l u e
    exact ⟨a, x, by rw [List.getElem?_append_left (by omega)]; exact b, d⟩
  · rw [List.getElem?_append_right k] at e
    have : l = H.length := by
      have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    subst this
    simp at e; subst e
    exact ⟨ht, v, by simp [hl], hv⟩
theorem Grows.push (H t) : Grows H (H ++ [t]) := fun l u e => by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem Heap.put {P H h v t l} (hh : Heap P H h) (e : H[l]? = some t) (hv : Is P v t) : Heap P H (h.set l v) := by
  refine ⟨by simp [hh.len], fun m u e' => ?_⟩
  obtain ⟨a, x, b, d⟩ := hh.has m u e'
  by_cases q : l = m
  · subst q
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ⟨a, v, by simp [(List.getElem?_eq_some_iff.1 b).1], hv⟩
  · exact ⟨a, x, by simp [q, b], d⟩

theorem given_ok {P : Prog} {n} (ih : Sound P n) {c F g env H h lent a t d T0} (fr : Frame P c F) (he : EnvOk P H c g env) (hh : Heap P H h)
    (hi : (if lent = true then infer.lend real g a T0 else infer real P F g a) = some (t, d)) :
    ∃ t0, Fine P c H t0 d (given (eval P n) c env h lent a) ∧ (lent = false → t0 = t)
      ∧ (lent = true → T0.stored = true ∧ ∃ x l, a = .var x ∧ env.get x = some (.loc l) ∧ H[l]? = some (T0.sub c.d)) := by
  cases lent with
  | false => exact ⟨t, ih _ _ _ _ _ _ _ _ _ fr he hh hi, fun _ => rfl, by simp⟩
  | true =>
    simp only [ite_true, infer.lend] at hi
    split at hi
    · rename_i x
      split at hi
      · rename_i u e
        simp only [real, ite_true] at hi
        split at hi
        · rename_i q; subst q
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨_, rfl⟩ := hi
          obtain ⟨s, a, b, l, rfl, k⟩ := he.has x _ e
          refine ⟨.int, ?_, by simp, fun _ => ⟨b, x, l, rfl, a, k⟩⟩
          simp only [given, place, ite_true, a]
          exact Fine.done hh .num
        · simp at hi
      · simp at hi
    · simp at hi

theorem slot_ok {P : Prog} {H H' c c' C} {G : Fn} {p : Nat} {ts t t0 env a v} (ok : FnOk P G) (hG : P.fns[c'.f]? = some G) (hp : p < 2) (fr : Frame P c C) (hd : c'.d = ts.map (·.sub
    c.d))
    (hs : ∀ x ∈ ts, x.stored = true) (he : c'.arg p = v) (g : Grows H H') (hv : Has P H' c v (t0.sub c.d)) (h1 : (G.par p).lent = false → t0 = t)
    (h2 : (G.par p).lent = true → ((G.par p).ty.sub ts).stored = true ∧ ∃ x l, a = .var x ∧ env.get x = some (.loc l)
        ∧ H[l]? = some (((G.par p).ty.sub ts).sub c.d))
    (hps : passes real (G.par p) p G.fails G.needs ts t = true) :
    Fits P H' c' (G.inside p) ((place (G.par p).lent env a).getD (.val v)) := by
  have hf : (G.par p).fine = true := by match p, hp with | 0, _ => exact ok.p | 1, _ => exact ok.q
  have x1 : (∃ w, Need.par p w ∈ G.needs) → (G.par p).isFn = true := fun ⟨w, h⟩ => (ok.par p w h).2
  have x2 : Ty.lk p ∈ G.fails → (G.par p).isFn = true := fun h => by
    rcases ok.fails _ h with ⟨_, e, _, x⟩ | ⟨_, _, e, _⟩ | e
    · cases e; exact x
    · cases e
    · simp [Ty.stored] at e
  cases l : (G.par p).lent with
  | false =>
    have : place false env a = none := by cases a <;> rfl
    simp only [this, Option.getD_none, Fn.inside, l]
    exact ⟨v, rfl, takes_inside hf hG rfl x1 x2 hs fr hd he id id hps (h1 l ▸ hv)⟩
  | true =>
    obtain ⟨st, x, l', rfl, a2, a3⟩ := h2 l
    have nf : (G.par p).isFn = false := by simp [Param.isFn, l]
    have x3 : G.fails.contains (.lk p) = false := by simp only [List.contains_eq_mem, decide_eq_false_iff_not]; intro x; simp [x2 x] at nf
    simp only [Param.fine, Bool.and_eq_true, l, Bool.not_true, Bool.false_or] at hf
    have nn : (G.needs.contains (.par p false) || G.needs.contains (.par p true)) = false := by
      simp only [Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨fun h => by simp [x1 ⟨_, h⟩] at nf, fun h => by simp [x1 ⟨_, h⟩] at nf⟩
    have : G.inside p = (true, (G.par p).ty) := by
      simp only [Fn.inside, l, x3]
      split
      · rename_i k t u r fs ns e
        have : (G.par p).open_ = false := by
          have a := hf.1.2; have b := hf.2
          rw [e] at a b
          cases k
          · simp [Ty.stored] at a
          · cases o : (G.par p).open_ <;> simp [o] at b ⊢
        simp only [this, e, limited, nn, Bool.false_eq_true, ite_false]
      · rfl
    simp only [this, place, a2, ite_true, Option.getD_some]
    exact ⟨hf.1.2, l', rfl, g _ _ (by rw [hd, ← Ty.sub_comp]; exact a3)⟩

theorem sound {P : Prog} (hP : P.ok real = true) : ∀ n, Sound P n := by
  intro n
  induction n with
  | zero => intro e c F g env H h T d fr he hh hi; exact ⟨H, .refl _, hh, trivial, trivial, trivial⟩
  | succ n ih =>
  intro e c F g env H h T d fr he hh hi
  have IH := fun {e' g' env' H' h' T' d'} (he : EnvOk P H' c g' env') (hh : Heap P H' h') (hi : infer real P F g' e' = some (T',
      d')) => ih e' c F g' env' H' h' T' d' fr he hh hi
  cases e with
  | num k => simp only [infer, Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi; exact .done hh .num
  | data k => simp only [infer, Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi; exact .done hh .data
  | act a =>
    simp only [infer, Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
    exact ⟨H, .refl _, hh, trivial, ⟨by simp, trivial⟩, .num⟩
  | var x =>
    simp only [infer] at hi
    split at hi
    · rename_i v e
      simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨s, a, b⟩ := he.has x v e
      obtain ⟨m, t⟩ := v
      cases m with
      | true =>
        obtain ⟨_, l, rfl, b⟩ := b
        obtain ⟨_, v, e, k⟩ := hh.has l _ b
        simp only [eval, a, e]; exact .done hh (k _ _)
      | false => obtain ⟨v, rfl, b⟩ := b; simp only [eval, a]; exact .done hh b
    · simp at hi
  | tag k e =>
    simp only [infer] at hi
    split at hi
    · rename_i t d' e1
      split at hi
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        simp only [eval]
        exact ((IH he hh e1).andThen (T' := .tag k t.forget) (d' := {}) fun v H' h' _ hh hv =>
          .done hh (.tag (hv.le (Ty.le_sub _ _ _ (Ty.le_forget t))))).same (Ty.le_refl _) (by simp [Did.with])
      · simp at hi
    · simp at hi
  | pair a b =>
    simp only [infer] at hi
    split at hi
    · rename_i t d1 u d2 e1 e2
      split at hi
      · rename_i st
        simp only [Bool.and_eq_true] at st
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        simp only [eval]
        refine (IH he hh e1).andThen fun v H1 h1 k1 hh1 hv => ?_
        exact ((IH (he.more k1) hh1 e2).andThen (T' := .pair t.forget u.forget) (d' := {}) fun w H' h' k hh hw =>
          .done hh (.pair ((hv.le (Ty.le_sub _ _ _ (Ty.le_forget t))).more k) (hw.le (Ty.le_sub _ _ _ (Ty.le_forget u))))).same (Ty.le_refl _) (by simp [Did.with])
      · simp at hi
    · simp at hi
  | fst e =>
    simp only [infer] at hi
    split at hi
    · rename_i t u d' e1
      simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
      simp only [eval]
      refine ((IH he hh e1).andThen (T' := t) (d' := {}) fun v H' h' _ hh hv => ?_).same (Ty.le_refl _) (by simp [Did.with])
      cases hv with | pair a b => exact .done hh a
    · simp at hi
  | snd e =>
    simp only [infer] at hi
    split at hi
    · rename_i t u d' e1
      simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
      simp only [eval]
      refine ((IH he hh e1).andThen (T' := u) (d' := {}) fun v H' h' _ hh hv => ?_).same (Ty.le_refl _) (by simp [Did.with])
      cases hv with | pair a b => exact .done hh b
    · simp at hi
  | box e =>
    simp only [infer] at hi
    split at hi
    · rename_i t d' e1
      simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
      simp only [eval]
      obtain ⟨H', a, b, e, f, g⟩ := (IH he hh e1).wider (Ty.le_forget t) (d' := d'.with { ns := [.atom 1] }) (by simp [Did.with]) (by simp [Did.with]; grind)
          (by simp [Did.with])
      refine ⟨H', a, b, e, f, ?_⟩
      unfold Ends at *
      split <;> simp_all
      exact .box g
    · simp at hi
  | bind t e b =>
    simp only [infer] at hi
    split at hi
    · rename_i u d1 e1
      split at hi
      · rename_i hle
        split at hi
        · rename_i v d2 e2
          simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
          simp only [eval]
          exact (IH he hh e1).andThen fun v H1 h1 k1 hh1 hv => IH ((he.more k1).put (x := (false, t.getD u)) (s := .val v) ⟨v, rfl,
              hv.le (Ty.le_sub _ _ _ hle)⟩) hh1 e2
        · simp at hi
      · simp at hi
    · simp at hi
  | new t e b =>
    simp only [infer] at hi
    split at hi
    · rename_i u d1 e1
      split at hi
      · rename_i hle
        simp only [Bool.and_eq_true] at hle
        split at hi
        · rename_i v d2 e2
          simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
          simp only [eval]
          refine (IH he hh e1).andThen fun v H1 h1 k1 hh1 hv => ?_
          have st := Ty.sub_stored fr.st hle.2
          have hv := (hv.le (Ty.le_sub _ _ _ hle.1)).stays st
          have := IH (((he.more k1).more (Grows.push H1 _)).put (x := (true, (t.getD u).forget)) (s := .loc h1.length) ⟨hle.2, _, rfl,
              by simp [← hh1.len]⟩) (hh1.push st hv) e2
          obtain ⟨H2, a, b⟩ := this
          exact ⟨H2, (Grows.push H1 _).trans a, b⟩
        · simp at hi
      · simp at hi
    · simp at hi
  | set x e =>
    simp only [infer] at hi
    split at hi
    · rename_i t u d1 e0 e1
      split at hi
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨s, a, st, l, rfl, b⟩ := he.has x _ e0
        simp only [eval, a]
        refine ((IH he hh e1).andThen (T' := .int) (d' := {}) fun v H1 h1 k1 hh1 hv => ?_).same (Ty.le_refl _) (by simp [Did.with])
        exact .done (hh1.put (k1 _ _ b) ((hv.le (Ty.le_sub _ _ _ hle)).stays (Ty.sub_stored fr.st st))) .num
      · simp at hi
    · simp at hi
  | ite q a b =>
    simp only [infer] at hi
    split at hi
    · rename_i d1 t d2 u d3 e1 e2 e3
      split at hi
      · rename_i v ej
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨j1, j2⟩ := join_le ej
        simp only [eval]
        refine ((IH he hh e1).andThen (T' := v) (d' := d2.with d3) fun w H1 h1 k1 hh1 hv => ?_).same (Ty.le_refl _) (by simp [Did.with])
        cases hv
        dsimp only
        split
        · exact (IH (he.more k1) hh1 e3).right d2 j2
        · exact (IH (he.more k1) hh1 e2).left d3 j1
      · simp at hi
    · simp at hi
  | name f =>
    simp only [infer] at hi
    split at hi
    · rename_i G e1
      split at hi
      · rename_i pl
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨_, _, _, pn, pf, c1, c2, c3, c4⟩ := Fn.plain_iff pl
        have cf : ∀ D, close D G.fails = close [] G.fails := by
          intro D
          have : ∀ L : List Ty, (∀ t ∈ L, t.closed = true) → close D L = close [] L := by
            intro L hL
            induction L with
            | nil => rfl
            | cons t l ihl =>
              have a := hL t (by simp)
              simp only [close, List.flatMap_cons, Ty.sub_closed a] at *
              rw [ihl fun t ht => hL t (by simp [ht])]
          exact this _ c4
        refine .done hh ?_
        simp only [Ty.sub, Ty.sub_closed c1, Ty.sub_closed c2, Ty.sub_closed c3]
        refine .name e1 pl ⟨.inl ⟨.inr (.atoms pn), within_refl _⟩, .inl ⟨.inr fun t ht => ?_, fun t ht => by rw [close_all, cf]; exact ht⟩⟩
        obtain ⟨x, hx, ht⟩ := List.mem_flatMap.1 ht
        exact Ty.stored_known (Ty.errs_stored (Ty.sub_stored (by simp) (pf x hx)) _ ht)
      · simp at hi
    · simp at hi
  | clos p q v b =>
    simp only [infer] at hi
    split at hi
    · rename_i t d1 e1
      split at hi
      · rename_i k
        simp only [real, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at k
        obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        refine .done hh (.clos fr he.upTo e1 k1 k2 k3 k4 k5 (fun x t h => ?_) (fun x t h => ?_) (fun x t v h k => ?_)
          ⟨.inl ⟨.inl rfl, within_refl _⟩, .inl ⟨.inl rfl, fun t ht => by rw [close_all]; exact ht⟩⟩)
        · obtain ⟨s, a, b, l, rfl, z⟩ := he.has x _ h; exact ⟨b, l, a, z⟩
        · obtain ⟨s, a, v, rfl, z⟩ := he.has x _ h; exact ⟨v, a⟩
        · obtain ⟨s, a, v', rfl, z⟩ := he.has x _ h
          obtain rfl : v' = v := by simpa [k] using a.symm
          exact z
      · simp at hi
    · simp at hi
  | app f a b =>
    simp only [infer] at hi
    split at hi
    · rename_i t d1 u d2 v d3 e1 e2 e3
      split at hi
      · rename_i k p q w fs ns et
        split at hi
        · rename_i hle
          have hle : u.le true p = true ∧ v.le true q = true := Bool.and_eq_true_iff.1 hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
          simp only [eval]
          refine ((IH he hh e1).andThen fun x H1 h1 k1 hh1 hx => (IH (he.more k1) hh1 e2).andThen fun y H2 h2 k2 hh2 hy =>
            (IH ((he.more k1).more k2) hh2 e3).andThen (T' := w) (d' := { fs := fs.errs, ns := ns }) fun z H3 h3 k3 hh3 hz => ?_).same (Ty.le_refl _) (by
                simp [Did.with])
          have hx := ((hx.more k2).more k3).peel
          rw [Ty.peel_sub, et] at hx
          obtain ⟨H4, h4, i, o, x1, x2, x3, x4, x5, x6⟩ := apply_ok hP ih hh3 hx ((hy.more k3).le (Ty.le_sub _ _ _ hle.1)) (hz.le (Ty.le_sub _ _ _ hle.2))
          rw [x1]
          refine ⟨H4, x2, x3, x4, x5, ?_⟩
          cases o with
          | ok y => exact x6 _ _
          | err y => rw [Ty.errs_sub] at x6; exact x6
          | ret => exact x6.elim
          | stuck => exact x6.elim
          | more => trivial
        · simp at hi
      · simp at hi
    · simp at hi
  | call f ts a b =>
    simp only [infer] at hi
    split at hi
    · rename_i G eG
      split at hi
      · rename_i t d1 u d2 e1 e2
        split at hi
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨ht, hp1⟩, hp2⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
          have ok := ok_fn hP eG
          have hs : ∀ x ∈ ts, x.stored = true := by
            simp only [typesOk, Bool.and_eq_true, List.all_eq_true] at ht; exact ht.1.2
          simp only [eval, eG]
          obtain ⟨t0, g1, q1, l1⟩ := given_ok ih fr he hh e1
          refine (g1.andThen (T' := G.ret.sub ts)
            (d' := d2.with { fs := failsOf P F G ts t u, ns := needsOf real P F G ts t u }) fun v H1 h1 k1 hh1 hv => ?_).same (Ty.le_refl _) (by simp [Did.with])
          obtain ⟨u0, g2, q2, l2⟩ := given_ok ih fr (he.more k1) hh1 e2
          refine g2.andThen fun w H2 h2 k2 hh2 hw => ?_
          have fr' : Frame P ⟨f, ts.map (·.sub c.d), v, w⟩ G := typesOk_frame ht fr eG v w
          have s0 := slot_ok (p := 0) (c' := ⟨f, ts.map (·.sub c.d), v, w⟩) (a := a) (env := env) ok eG (by decide) fr rfl hs rfl (k1.trans k2) (hv.more k2)
              q1 l1 hp1
          have s1 := slot_ok (p := 1) (c' := ⟨f, ts.map (·.sub c.d), v, w⟩) (a := b) (env := env) ok eG (by decide) fr rfl hs rfl k2 hw q2 l2 hp2
          obtain ⟨H3, h3, i, o, x1, x2, x3, x4, x5, x6⟩ := enter_ok hP ih fr' hh2 s0 s1
          rw [show enter P (eval P n) ⟨f, ts.map (·.sub c.d), v, w⟩ ((place G.p.lent env a).getD (.val v)) ((place G.q.lent env b).getD (.val w)) h2 = _
              from x1]
          obtain ⟨fn, ff⟩ := call_fills hP (H := H3) fr fr' rfl ht (fun l => ⟨hp1, q1 l ▸ (hv.more k2).more x2⟩) (fun l => ⟨hp2, q2 l ▸ hw.more x2⟩)
          refine ⟨H3, x2, x3, x4, ⟨.inl (x5.through fn x4.1), trivial⟩, ?_⟩
          cases o with
          | ok y => rw [show G.ret.sub (ts.map (·.sub c.d)) = _ from (Ty.sub_comp _ _ _).symm] at x6; exact x6 _ _
          | err y => exact (Fail.through ff x4.1 x6).mono (fun _ h => h) fun _ h => .inr (.inl h)
          | ret => exact x6.elim
          | stuck => exact x6.elim
          | more => trivial
        · simp at hi
      · simp at hi
    · simp at hi
  | dyn i e =>
    simp only [infer] at hi
    split at hi
    · rename_i k d' e1
      split at hi
      · rename_i him
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        simp only [eval]
        refine (IH he hh e1).andThen fun v H' h' _ hh hv => ?_
        cases hv
        exact (Fine.done (T := .dyn i) hh (.dyn him)).wider (Ty.le_refl _) (by simp) (by simp) (by simp)
      · simp at hi
    · simp at hi
  | meth i ts a b =>
    simp only [infer] at hi
    split at hi
    · rename_i I t d1 u d2 hI e1 e2
      split at hi
      · rename_i ns fs ho
        split at hi
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
          obtain ⟨⟨hl, hs⟩, hp⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
          simp only [eval]
          refine ((IH he hh e1).andThen fun v H1 h1 k1 hh1 hv => (IH (he.more k1) hh1 e2).andThen fun w H2 h2 k2 hh2 hw =>
            meth_ok hP ih hI fr hh2 ho (hv.more k2) hw hl hs hp).same (Ty.le_refl _) (by simp [Did.with])
        · simp at hi
      · simp at hi
    · simp at hi
  | fail e =>
    simp only [infer] at hi
    split at hi
    · rename_i t d' e1
      split at hi
      · rename_i st
        simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        simp only [eval]
        refine (IH he hh e1).andThen fun v H' h' _ hh hv => ⟨H', .refl _, hh, trivial, trivial, ?_⟩
        obtain ⟨x, hx, hv⟩ := (hv.le (Ty.le_sub _ _ _ (Ty.le_forget _))).errs
        have := Ty.errs_stored (Ty.sub_stored fr.st st) x hx
        exact .inl ⟨x, by rw [← Ty.errs_sub]; exact hx, this, hv.stays this⟩
      · simp at hi
    · simp at hi
  | ret e =>
    simp only [infer] at hi
    split at hi
    · rename_i t d' e1
      simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
      simp only [eval]
      exact (IH he hh e1).andThen fun v H' h' _ hh hv => ⟨H', .refl _, hh, trivial, trivial, t, by simp, hv⟩
    · simp at hi
  | «catch» e k a b =>
    simp only [infer] at hi
    split at hi
    · rename_i t d1 e1
      split at hi
      · rename_i w ea
        split at hi
        · rename_i u d2 v d3 e2 e3
          split at hi
          · rename_i x j1
            split at hi
            · rename_i y j2
              simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
              obtain ⟨j1, j1'⟩ := join_le j1
              obtain ⟨j2, j2'⟩ := join_le j2
              simp only [eval]
              have h1 := IH he hh e1
              split
              · rename_i v' eo
                obtain ⟨H1, a1, b1, f1, g1, z1⟩ := h1
                simp only [Ends, eo] at z1
                obtain ⟨m, v1, rfl, y1, _⟩ := caught ea z1
                dsimp only
                split
                · rename_i em
                  have := (IH ((he.more a1).put (x := (false, w)) (s := .val v1) ⟨v1, rfl, y1 em _ _⟩) b1 e2)
                  refine (Fine.after (d := ⟨[], d1.ns, d1.rets⟩) a1 f1 g1 (T := y) (d' := d2.with d3) ?_).same (Ty.le_refl _) (by simp [Did.with])
                  obtain ⟨H2, a, b, f, g, z⟩ := (this.left d3 j1').same j2 rfl
                  exact ⟨H2, a, b, f, g, z⟩
                · refine (Fine.after (d := ⟨[], d1.ns, d1.rets⟩) a1 f1 g1 (T := y) (d' := d2.with d3) ?_).same (Ty.le_refl _) (by simp [Did.with])
                  exact (IH (he.more a1) b1 e3).right d2 j2'
              · rename_i no
                obtain ⟨H1, a1, b1, f1, g1, z1⟩ := h1
                have : Fine P c H t ⟨[], d1.ns, d1.rets⟩ (eval P n c env h e) := ⟨H1, a1, b1, f1, g1, by
                  unfold Ends at *; split <;> simp_all⟩
                exact ((this.left d2 j1).left d3 j2)
            · simp at hi
          · simp at hi
        · simp at hi
      · simp at hi
    · simp at hi
  | only e k a =>
    simp only [infer] at hi
    split at hi
    · rename_i t d1 e1
      split at hi
      · rename_i w ea
        split at hi
        · rename_i u d2 e2
          split at hi
          · rename_i x j1
            simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
            obtain ⟨j1, j1'⟩ := join_le j1
            simp only [eval]
            have h1 := IH he hh e1
            split
            · rename_i v' eo
              obtain ⟨H1, a1, b1, f1, g1, z1⟩ := h1
              simp only [Ends, eo] at z1
              obtain ⟨m, v1, rfl, y1, y2⟩ := caught ea z1
              obtain rfl := y2 rfl
              dsimp only
              rw [ite_eq_left rfl]
              exact Fine.after a1 f1 g1 ((IH ((he.more a1).put (x := (false, w)) (s := .val v1) ⟨v1, rfl, y1 rfl _ _⟩) b1 e2).same j1' rfl)
            · rename_i no
              obtain ⟨H1, a1, b1, f1, g1, z1⟩ := h1
              have : Fine P c H t ⟨[], d1.ns, d1.rets⟩ (eval P n c env h e) := ⟨H1, a1, b1, f1, g1, by
                unfold Ends at *; split <;> simp_all⟩
              exact this.left d2 j1
          · simp at hi
        · simp at hi
      · simp at hi
    · simp at hi

/-! ## The theorems -/

/-- Function 0 is a `main` that is given nothing. -/
def Prog.starts (P : Prog) (F : Fn) : Prop := P.fns[0]? = some F ∧ F.bounds = [] ∧ F.p = {} ∧ F.q = {}

theorem run_ok {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) (n : Nat) :
    ∃ H i o h, P.run n = ⟨.call (.fn ⟨0, [], .num 0, .num 0⟩) o i .nil, o, h⟩ ∧ Faithful P H (P.run n).tr ∧ Left P (F.ret.sub []) (fun _ => True) o := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  have fr : Frame P ⟨0, [], .num 0, .num 0⟩ F := ⟨h0, by simp, by simp [h1], by simp⟩
  have fits : ∀ p, F.par p = {} → Fits P [] ⟨0, [], .num 0, .num 0⟩ (F.inside p) (.val (.num 0)) := by
    intro p hp; simp only [Fn.inside, hp]; exact ⟨_, rfl, .num⟩
  obtain ⟨H, h, i, o, e, _, _, x, _, y⟩ := enter_ok hP (sound hP n) fr (h := []) ⟨rfl, by simp⟩ (fits 0 h2) (fits 1 h3)
  exact ⟨H, i, o, h, e, by rw [show P.run n = _ from e]; exact x, y.imp fun _ _ _ => trivial⟩

/-- **A function never does more than its signature says.** In every run of an accepted program, however long it is watched,
each call of a function does only what its `needs` allows and fails only with what its `fails` allows, both filled in with
what that call was given. -/
theorem honest {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) (n : Nat) : Honest P (P.run n).tr := by
  obtain ⟨_, _, _, _, _, h, _⟩ := run_ok hP hs n
  exact h.honest

/-- No value is ever something else than its type says. -/
theorem never_stuck {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) (n : Nat) : (P.run n).out ≠ .stuck := by
  obtain ⟨_, _, o, _, e, _, h⟩ := run_ok hP hs n
  rw [e]; intro k; cases k; exact h

/-- Somewhere in the run is this call. -/
def Tr.holds : Tr → Who → Out → Tr → Prop
  | .nil, _, _, _ => False | .act _ t, w, o, i => t.holds w o i
  | .call w' o' i' t, w, o, i => (w' = w ∧ o' = o ∧ i' = i) ∨ i'.holds w o i ∨ t.holds w o i
theorem Honest.call {P c o i} : ∀ {t}, Honest P t → t.holds (.fn c) o i →
    ∃ F, P.fns[c.f]? = some F ∧ Allowed P c F.needs i ∧ ∀ v, o = .err v → Raised P (·.fits ·) c F.fails i v
  | .act _ t, h, k => Honest.call (t := t) h k
  | .call _ _ _ _, h, k => by
    rcases k with ⟨rfl, rfl, rfl⟩ | k | k
    · exact h.2.2
    · exact Honest.call h.1 k
    · exact Honest.call h.2.1 k

/-- A function waits only if its clause has `suspend`, or an `await`. -/
theorem waits_are_declared {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) {n c o i G} (h : (P.run n).tr.holds (.fn c) o i)
    (hG : P.fns[c.f]? = some G) (hw : ∀ m ∈ G.needs, m.waits = false) : pause ∉ i.acts := by
  obtain ⟨_, a, b, _⟩ := (honest hP hs n).call h
  obtain rfl := Option.some.inj (hG.symm.trans a)
  exact Tr.still.acts (b.still hw)
/-- A clause that names no parameter and no method lists every effect of the call. -/
theorem effects_are_declared {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) {n c o i G} (h : (P.run n).tr.holds (.fn c) o i)
    (hG : P.fns[c.f]? = some G) (hn : ∀ m ∈ G.needs, m.isAtom = true) : ∀ a ∈ i.acts, .atom a ∈ G.needs := by
  obtain ⟨_, a, b, _⟩ := (honest hP hs n).call h
  obtain rfl := Option.some.inj (hG.symm.trans a)
  exact b.acts hn
/-- And one with types alone lists every failure. -/
theorem failures_are_declared {P : Prog} {F} (hP : P.ok real = true) (hs : P.starts F) {n c v i G} (h : (P.run n).tr.holds (.fn c) (.err v) i)
    (hG : P.fns[c.f]? = some G) (hf : ∀ t ∈ G.fails, t.stored = true) : ∃ t ∈ G.fails, v.fits (t.sub c.d) = true := by
  obtain ⟨_, a, _, b⟩ := (honest hP hs n).call h
  obtain rfl := Option.some.inj (hG.symm.trans a)
  rcases b v rfl with ⟨t, x, _, y⟩ | ⟨p, x, _⟩ | ⟨s, m, _, _, _, _, _, x, _⟩
  · exact ⟨t, x, y⟩
  · exact absurd (hf _ x) (by simp [Ty.stored])
  · exact absurd (hf _ x) (by simp [Ty.stored])

#print axioms honest
#print axioms never_stuck
#print axioms waits_are_declared
#print axioms effects_are_declared
#print axioms failures_are_declared
end Signs
