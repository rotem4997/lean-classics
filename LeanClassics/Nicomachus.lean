import Mathlib

/-!
# Nicomachus's theorem (sum of cubes is the square of the sum)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Complex

namespace Nicomachus

open Finset

/-- **Nicomachus's theorem**: `1³ + 2³ + ⋯ + n³ = (1 + 2 + ⋯ + n)²`. -/
theorem sum_range_pow_three (n : ℕ) :
    ∑ i ∈ range (n + 1), i ^ 3 = (∑ i ∈ range (n + 1), i) ^ 2 := by
  have hgauss : ∀ m, (∑ i ∈ range (m + 1), i) * 2 = (m + 1) * m := fun m => by
    rw [sum_range_id_mul_two]; simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => i ^ 3), ih, sum_range_succ (fun i => i) (n + 1)]
    have h2 : (∑ i ∈ range (n + 1), (i : ℤ)) * 2 = (n + 1) * n := by
      have := congrArg (fun m : ℕ => (m : ℤ)) (hgauss n)
      push_cast at this
      exact this
    zify
    linear_combination -((n : ℤ) + 1) * h2

end Nicomachus
