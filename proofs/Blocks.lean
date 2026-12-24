/-
  Blocks.lean: a block of additions may be checked once instead of at every step.

  `sum_block` in experiments/perf/kernels.c adds up to 1,024 numbers with wrapping arithmetic when
  every number is within 2^52 and the running total is within 2^62. These theorems say the check on
  every step would then have passed at every step, and the wrapped total is the true one.
-/
namespace Blocks

def fits (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

/-- Checked addition: `none` is a trap. -/
def checked : Int → List Int → Option Int
  | t, [] => some t
  | t, x :: xs => if -2^63 ≤ t + x ∧ t + x < 2^63 then checked (t + x) xs else none

def wrap (x : Int) : Int := (x + 2^63) % 2^64 - 2^63
def wrapped : Int → List Int → Int
  | t, [] => t
  | t, x :: xs => wrapped (wrap (t + x)) xs

theorem wrap_id {x} (h : fits x) : wrap x = x := by unfold fits at h; unfold wrap; omega

theorem run (xs : List Int) : ∀ t : Int, (∀ x ∈ xs, -2^52 ≤ x ∧ x ≤ 2^52) →
    -2^63 + xs.length * 2^52 ≤ t → t + xs.length * 2^52 < 2^63 →
    checked t xs = some (wrapped t xs) := by
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro t hx lo hi
    have h := hx x (by simp)
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at lo hi
    have f : -2^63 ≤ t + x ∧ t + x < 2^63 := by omega
    simp only [checked, wrapped, if_pos f, wrap_id f]
    exact ih _ (fun y hy => hx y (by simp [hy])) (by omega) (by omega)

/-- The case the compiler uses: at most 1,024 numbers, and a total within 2^62. -/
theorem block_ok (xs : List Int) (t : Int) (n : xs.length ≤ 1024)
    (hx : ∀ x ∈ xs, -2^52 ≤ x ∧ x ≤ 2^52) (ht : -2^62 ≤ t ∧ t < 2^62) :
    checked t xs = some (wrapped t xs) := run xs t hx (by omega) (by omega)

end Blocks
#print axioms Blocks.block_ok
