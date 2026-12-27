import Roots
import tree
/-! Judges programs of the core of `proofs/Roots.lean`, one to a line, for `roots.py`. A program is its functions, each with
its modes, its `from` and its body, and then what runs first. The answer is 1 where `accepts` takes it, which
`accepts_safe` says has no fault, and else 0 with the function that is refused. -/
open Roots

def arg : Tree → Read (Nat × Bool)
  | .node [x, m] => return (← nat x, ← flag m)
  | t => bad "argument" t
partial def expr : Tree → Read Expr
  | .node (.leaf k :: l) => match k, l with
    | "refs", [xs] => .refs <$> list arg xs
    | "read", [x] => .read <$> nat x
    | "write", [x] => .write <$> nat x
    | "seq", [a, b] => .seq <$> expr a <*> expr b
    | "let", [a, b] => .letE <$> expr a <*> expr b
    | "own", [b] => .own <$> expr b
    | "parts", [x, m, b] => .parts <$> nat x <*> flag m <*> expr b
    | "choice", [a, b] => .choice <$> expr a <*> expr b
    | "call", [f, xs] => .call <$> nat f <*> list arg xs
    | _, _ => .error s!"expression: {k}"
  | t => bad "expression" t
def fn : Tree → Read (Sig × Expr)
  | .node [ms, frm, b] => return (⟨← list flag ms, ← list arg frm⟩, ← expr b)
  | t => bad "function" t
def judge : Tree → Read String
  | .node [fs, e] => do
    let fs ← list fn fs
    let e ← expr e
    return if accepts fs e then "1" else
      match (List.range fs.length).find? (!fnOkB (sigs fs) (bodies fs) ·) with
      | some f => s!"0 {f}"
      | none => "0 main"
  | t => bad "program" t

def main : IO Unit := serve judge
