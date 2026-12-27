/-! What `judge.lean` and `roots.lean` read programs with: a line is one program as `(a (b c))`, and each gets a line back. -/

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

partial def serve (answer : Tree → Read String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    output.putStrLn <| match Tree.read words [[]] >>= answer with
      | .ok s => s
      | .error e => s!"error {e}"
    output.flush
