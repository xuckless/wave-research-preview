import Signs
import Tasks
/-! Judges programs of the cores of `proofs/Signs.lean` and `proofs/Tasks.lean`, one to a line that starts with `signs` or
`tasks`, for `core.py`. The answer to each is a line with 0 or 1 for
all rules, then the same for each rule switched off alone in the order of `off`, and what a run does. -/
open Signs

inductive Tree where
  | leaf (s : String) | node (l : List Tree)
deriving Inhabited

/-- Reads `(a (b c))`, where a space stands around every word and parenthesis. -/
def Tree.read : List String → List (List Tree) → Except String Tree
  | [], [[t]] => .ok t
  | "(" :: ws, stack => read ws ([] :: stack)
  | ")" :: ws, a :: b :: stack => read ws ((.node a.reverse :: b) :: stack)
  | w :: ws, a :: stack => read ws ((.leaf w :: a) :: stack)
  | _, _ => .error "parentheses"

abbrev Read := Except String
def bad {α} (what : String) : Tree → Read α
  | .leaf s => .error s!"{what}: {s}"
  | .node (.leaf s :: l) => .error s!"{what}: ({s} … {l.length})"
  | .node _ => .error what
def nat : Tree → Read Nat
  | .leaf s => match s.toNat? with | some n => .ok n | none => .error s!"number: {s}"
  | t => bad "number" t
def flag (t : Tree) : Read Bool := (· != 0) <$> nat t
def list {α} (f : Tree → Read α) : Tree → Read (List α)
  | .node l => l.mapM f
  | t => bad "list" t

def need : Tree → Read Need
  | .node [.leaf "atom", a] => .atom <$> nat a
  | .node [.leaf "par", p, w] => .par <$> nat p <*> flag w
  | .node [.leaf "meth", s, m, w] => .meth <$> nat s <*> nat m <*> flag w
  | t => bad "need" t
partial def ty : Tree → Read Ty
  | .leaf "int" => .ok .int
  | .leaf "never" => .ok .never
  | .node [.leaf "data", n] => .data <$> nat n
  | .node [.leaf "dyn", i] => .dyn <$> nat i
  | .node [.leaf "tag", n, t] => .tag <$> nat n <*> ty t
  | .node [.leaf "tv", s] => .tv <$> nat s
  | .node [.leaf "pair", a, b] => .pair <$> ty a <*> ty b
  | .node [.leaf "box", a] => .box <$> ty a
  | .node [.leaf "fn", k, p, q, r, fs, ns] => return .fn (← flag k) (← ty p) (← ty q) (← ty r) (.all (← list ty fs)) (← list need ns)
  | .node [.leaf "lk", p] => .lk <$> nat p
  | .node [.leaf "lm", s, m] => .lm <$> nat s <*> nat m
  | t => bad "type" t
def maybe {α} (f : Tree → Read α) : Tree → Read (Option α)
  | .leaf "none" => .ok none
  | t => some <$> f t
partial def expr : Tree → Read E
  | .node (.leaf k :: l) => match k, l with
    | "num", [n] => .num <$> nat n
    | "var", [x] => .var <$> nat x
    | "data", [n] => .data <$> nat n
    | "act", [a] => .act <$> nat a
    | "tag", [n, e] => .tag <$> nat n <*> expr e
    | "pair", [a, b] => .pair <$> expr a <*> expr b
    | "fst", [e] => .fst <$> expr e
    | "snd", [e] => .snd <$> expr e
    | "box", [e] => .box <$> expr e
    | "bind", [t, e, b] => .bind <$> maybe ty t <*> expr e <*> expr b
    | "new", [t, e, b] => .new <$> maybe ty t <*> expr e <*> expr b
    | "set", [x, e] => .set <$> nat x <*> expr e
    | "ite", [c, a, b] => .ite <$> expr c <*> expr a <*> expr b
    | "name", [f] => .name <$> nat f
    | "clos", [p, q, r, b] => .clos <$> ty p <*> ty q <*> maybe ty r <*> expr b
    | "call", [f, ts, a, b] => .call <$> nat f <*> list ty ts <*> expr a <*> expr b
    | "app", [f, a, b] => .app <$> expr f <*> expr a <*> expr b
    | "dyn", [i, e] => .dyn <$> nat i <*> expr e
    | "meth", [i, ts, a, b] => .meth <$> nat i <*> list ty ts <*> expr a <*> expr b
    | "fail", [e] => .fail <$> expr e
    | "ret", [e] => .ret <$> expr e
    | "catch", [e, n, a, b] => .catch <$> expr e <*> nat n <*> expr a <*> expr b
    | "only", [e, n, a] => .only <$> expr e <*> nat n <*> expr a
    | _, _ => .error s!"expression: {k}"
  | t => bad "expression" t

def param : Tree → Read Param
  | .node [l, t, o] => return { lent := ← flag l, ty := ← ty t, open_ := ← flag o }
  | t => bad "parameter" t
def fn : Tree → Read Fn
  | .node [bs, p, q, r, fs, ns, b] =>
    return { bounds := ← list (list nat) bs, p := ← param p, q := ← param q, ret := ← ty r, fails := ← list ty fs, needs := ← list need ns, body := ← expr b }
  | t => bad "function" t
def iface : Tree → Read Iface
  | .node [m, n, q, r, fs, ns] =>
    return { name := ← nat m, tvs := ← nat n, q := ← param q, ret := ← ty r, fails := ← list ty fs, needs := ← list need ns }
  | t => bad "interface" t
def impl : Tree → Read ((Key × Nat) × Nat)
  | .node [d, n, i, g] => do
    let n ← nat n
    return ((if ← flag d then .dyn n else .data n, ← nat i), ← nat g)
  | t => bad "impl" t
def prog : Tree → Read Prog
  | .node [fs, is, ms] => return ⟨← list fn fs, ← list iface is, ← list impl ms⟩
  | t => bad "program" t

def off : List Rules :=
  [{ handed := false }, { written := false }, { boxed := false }, { moved := false }, { branch := false }, { exact := false }, { early := false },
   { handedM := false }, { oneName := false }, { decided := false }, { noDyn := false }, { oneTag := false }, { openTag := false },
   { allTags := false }, { asked := false }]
def bit (b : Bool) : String := if b then "1" else "0"
def judge (P : Prog) : String :=
  let r := P.run 40
  let end_ := match r.out with | .ok _ => "ends" | .err _ => "fails" | .ret _ => "returns" | .stuck => "stuck" | .more => "goes on"
  " ".intercalate [bit (P.ok real), String.join (off.map fun r => bit (P.ok r)), if lies P r.tr then "lies" else end_]

namespace Tasked
open Tasks (Item St)

def item : Tree → Read Item
  | .node [.leaf "one", a] => .one <$> nat a
  | .node [.leaf "par", i, w] => .par <$> nat i <*> flag w
  | t => bad "item" t
partial def ty : Tree → Read Tasks.Ty
  | .leaf "int" => .ok .int
  | .node [.leaf "fn", r, fs, ns] => return .fn (← ty r) (← list item ns) (← list item fs)
  | t => bad "type" t
partial def expr : Tree → Read Tasks.E
  | .node (.leaf k :: l) => match k, l with
    | "num", [] => return .num
    | "name", [f] => .name <$> nat f
    | "var", [x] => .var <$> nat x
    | "act", [a] => .act <$> nat a
    | "clos", [r, b] => .clos <$> ty r <*> expr b
    | "bind", [t, e, b] => .bind <$> maybe ty t <*> expr e <*> expr b
    | "new", [t, e, b] => .new <$> maybe ty t <*> expr e <*> expr b
    | "get", [x] => .get <$> expr x
    | "set", [x, e] => .set <$> expr x <*> expr e
    | "ite", [a, b] => .ite <$> expr a <*> expr b
    | "call", [f, a, b] => .call <$> nat f <*> expr a <*> expr b
    | "app", [f] => .app <$> expr f
    | "fail", [n] => (.fail · []) <$> nat n
    | "ret", [e] => .ret <$> expr e
    | "catch", [e, n, a, b] => .catch <$> expr e <*> nat n <*> expr a <*> expr b
    | "defer", [c, a, b] => .defer <$> flag c <*> expr a <*> expr b
    | "nurs", [d, b] => .nurs <$> flag d <*> expr b
    | "spawn", [j, c] => .spawn <$> nat j <*> expr c
    | _, _ => .error s!"expression: {k}"
  | t => bad "expression" t
def param : Tree → Read Tasks.Param
  | .node [t, o] => return { ty := ← ty t, open_ := ← flag o }
  | t => bad "parameter" t
def fn : Tree → Read Tasks.Fn
  | .node [p, q, r, fs, ns, b] => return { p := ← param p, q := ← param q, ret := ← ty r, fails := ← list item fs, needs := ← list item ns, body := ← expr b }
  | t => bad "function" t

def off : List Tasks.Rules :=
  [{ tasks := false }, { fails := false }, { named := false }, { timeout := false }, { holds := false }, { block := false }, { cleanup := false },
   { deferred := false }, { sets := false }, { waits := false }, { hands := false }, { outside := false }, { returns := false }]

/-- Tries the runs, each a little further in turn, and says whether one of the first `n` states is wrong. -/
def search (P : Tasks.Prog) : Nat → List (St × Tasks.E) → List (St × Tasks.E) → String
  | 0, _, _ => "goes on"
  | _, [], [] => "ends"
  | n + 1, [], later => search P n later.reverse []
  | n + 1, (s, e) :: l, later =>
    let steps := Tasks.next P s e
    if steps.any (Tasks.lies P ·.1) then "lies"
    else if steps.isEmpty && !e.over then "stuck"
    else search P n l (steps.foldl (fun l x => x.2 :: l) later)

def judge (P : Tasks.Prog) : String :=
  let ok := Tasks.accepted {} P
  " ".intercalate [bit ok, String.join (off.map fun r => bit (Tasks.accepted r P)), if ok then "is right" else search P 3000 [({}, Tasks.start)] []]
end Tasked

partial def loop (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let words := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let judged := match words with
    | "signs" :: ws => return judge (← prog (← Tree.read ws [[]]))
    | "tasks" :: ws => return Tasked.judge (← list Tasked.fn (← Tree.read ws [[]]))
    | _ => Except.error "which core?"
  output.putStrLn <| match judged with
    | .ok s => s
    | .error e => s!"error {e}"
  output.flush
  loop input output
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
