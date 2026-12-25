/-
  Blocks.lean: a block of additions may be checked once instead of at every step.

  `sum_block` in experiments/perf/kernels.c adds up to 1,024 numbers with wrapping arithmetic when
  every number is within 2^52 and the running total is within 2^62. `wave_adds` in src/runtime.h does
  the same, or adds up a size of each number instead. These theorems say the check on every step would
  then have passed at every step, and the wrapped total is the true one.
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

/-- `c` gives each number a size that it does not exceed, and the sizes together stay in range. -/
theorem run (c : Int → Int) (xs : List Int) : ∀ t : Int, (∀ x ∈ xs, -c x ≤ x ∧ x ≤ c x) →
    -2^63 ≤ t - (xs.map c).sum → t + (xs.map c).sum < 2^63 →
    checked t xs = some (wrapped t xs) := by
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro t hx lo hi
    have h := hx x (by simp)
    have rest : ∀ ys : List Int, (∀ y ∈ ys, -c y ≤ y ∧ y ≤ c y) → 0 ≤ (ys.map c).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys more =>
        intro hy
        have := hy y (by simp)
        have := more (fun z hz => hy z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons]; omega
    have r := rest xs (fun y hy => hx y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons] at lo hi
    have f : -2^63 ≤ t + x ∧ t + x < 2^63 := by omega
    simp only [checked, wrapped, if_pos f, wrap_id f]
    exact ih _ (fun y hy => hx y (by simp [hy])) (by omega) (by omega)

/-- The case the compiler uses: at most 1,024 numbers, and a total within 2^62. -/
theorem block_ok (xs : List Int) (t : Int) (n : xs.length ≤ 1024)
    (hx : ∀ x ∈ xs, -2^52 ≤ x ∧ x ≤ 2^52) (ht : -2^62 ≤ t ∧ t < 2^62) :
    checked t xs = some (wrapped t xs) := by
  have all : ∀ ys : List Int, (ys.map fun _ => (2:Int)^52).sum = ys.length * 2^52 := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have := all xs
  exact run (fun _ => 2^52) xs t hx (by omega) (by omega)

/-- What `sqrdmlah` adds for a number with the upper half `h`: twice its square, without the lower 32 bits, rounded. -/
def size (x : Int) : Int := (2 * ((x / 2^32) * (x / 2^32)) + 2^31) / 2^32

/-- A square is at least the line that touches it at 2^20, so the sizes limit the numbers themselves. -/
theorem size_ok (x : Int) : -(size x * 2^42 + 2^51 + 2^41 + 2^32) ≤ x ∧ x ≤ size x * 2^42 + 2^51 + 2^41 + 2^32 := by
  unfold size
  generalize e : x / 2^32 = h
  have up : 0 ≤ (h - 2^20) * (h - 2^20) := by
    rcases Int.le_total 0 (h - 2^20) with p | p
    · exact Int.mul_nonneg p p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos p p
  have down : 0 ≤ (h + 2^20) * (h + 2^20) := by
    rcases Int.le_total 0 (h + 2^20) with p | p
    · exact Int.mul_nonneg p p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos p p
  have a : (h - 2^20) * (h - 2^20) = h * h - 2^21 * h + 2^40 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have b : (h + 2^20) * (h + 2^20) = h * h + 2^21 * h + 2^40 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  generalize h * h = s at *
  omega

/-- The same with sizes that are added up: at most 1,024 numbers, whose sizes come to less than 2^19 - 512. -/
theorem sizes_ok (xs : List Int) (t : Int) (n : xs.length ≤ 1024)
    (hx : (xs.map size).sum < 2^19 - 512) (ht : -2^62 ≤ t ∧ t < 2^62) :
    checked t xs = some (wrapped t xs) := by
  have all : ∀ ys : List Int, (ys.map fun x => size x * 2^42 + 2^51 + 2^41 + 2^32).sum
      = (ys.map size).sum * 2^42 + ys.length * (2^51 + 2^41 + 2^32) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have := all xs
  exact run _ xs t (fun x _ => size_ok x) (by omega) (by omega)

end Blocks
#print axioms Blocks.block_ok
#print axioms Blocks.sizes_ok
