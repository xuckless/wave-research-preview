import Roots
import tree
/-! Judges programs of the core of `proofs/Roots.lean`, one to a line, for `roots.py`. A program is its functions, each with
its modes, its `from` and its body, and then what runs first. The answer is 1 where `accepts` takes it, which
`accepts_safe` says has no fault, and else 0 with the function that is refused. -/
open Roots

def path : Tree → Read (List Bool) := list flag
def arg : Tree → Read Place
  | .node [x, p, m] => return ⟨← nat x, ← path p, ← flag m⟩
  | t => bad "argument" t
partial def ty : Tree → Read Ty
  | .leaf "plain" => .ok .plain
  | .leaf "view" => .ok .view
  | .node [.leaf "node", a, b] => .node <$> ty a <*> ty b
  | t => bad "type" t
partial def expr : Tree → Read Expr
  | .node (.leaf k :: l) => match k, l with
    | "refs", [xs] => .refs <$> list arg xs
    | "lit", [] => pure .lit
    | "read", [x, p] => .read <$> nat x <*> path p
    | "write", [x, p] => .write <$> nat x <*> path p
    | "var", [x] => .var <$> nat x
    | "pair", [x, y] => .pair <$> nat x <*> nat y
    | "inl", [x, b] => .inl <$> nat x <*> ty b
    | "inr", [a, y] => .inr <$> ty a <*> nat y
    | "fst", [x] => .fst <$> nat x
    | "snd", [x] => .snd <$> nat x
    | "seq", [a, b] => .seq <$> expr a <*> expr b
    | "let", [a, b] => .letE <$> expr a <*> expr b
    | "own", [b] => .own <$> expr b
    | "parts", [x, p, m, b] => .parts <$> nat x <*> path p <*> flag m <*> expr b
    | "copies", [x, p, b] => .copies <$> nat x <*> path p <*> expr b
    | "choice", [a, b] => .choice <$> expr a <*> expr b
    | "call", [f, xs] => .call <$> nat f <*> list arg xs
    | _, _ => .error s!"expression: {k}"
  | t => bad "expression" t
def fn : Tree → Read (Sig × Expr)
  | .node [ms, frm, ret, b] => return (⟨← list flag ms, ← list arg frm, ← ty ret⟩, ← expr b)
  | t => bad "function" t
def judge : Tree → Read String
  | .node [fs, e] => do
    let fs ← list fn fs
    let e ← expr e
    return if accepts real fs e then "1" else
      match (List.range fs.length).find? (!fnOkB real (sigs fs) (bodies fs) ·) with
      | some f => s!"0 {f}"
      | none => "0 main"
  | t => bad "program" t

def main : IO Unit := serve judge
