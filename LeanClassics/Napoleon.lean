import Mathlib

/-!
# Napoleon's theorem (equilateral triangles on the sides of a triangle)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Complex

namespace Napoleon

/-- Centre of the equilateral triangle with side `x y` and third vertex `x + ζ (y - x)`. -/
noncomputable def triCenter (ζ x y : ℂ) : ℂ := (2 * x + y + ζ * (y - x)) / 3

/-- **Napoleon's theorem.** Let `ζ` be a primitive sixth root of unity (`ζ² - ζ + 1 = 0`, i.e.
`ζ = e^{± iπ/3}`). If equilateral triangles are erected on the sides of any triangle `abc`, all
with the same orientation, then their centres form an equilateral triangle. -/
theorem equilateral (a b c ζ : ℂ) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    dist (triCenter ζ a b) (triCenter ζ b c) = dist (triCenter ζ b c) (triCenter ζ c a) ∧
      dist (triCenter ζ b c) (triCenter ζ c a) = dist (triCenter ζ c a) (triCenter ζ a b) := by
  set u := triCenter ζ a b
  set v := triCenter ζ b c
  set w := triCenter ζ c a
  have key : w - u = (1 - ζ) * (v - u) := by
    simp only [u, v, w, triCenter]
    linear_combination (a - 2 * b + c) / 3 * hζ
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  have hζn : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have h1ζ : ‖1 - ζ‖ = 1 := by
    have h : (1 - ζ) ^ 3 = -1 := by linear_combination 3 * hζ - h3
    have : ‖1 - ζ‖ ^ 3 = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hwv : w - v = -ζ * (v - u) := by linear_combination key
  simp only [dist_eq_norm]
  constructor
  · rw [show v - w = -(w - v) by ring, norm_neg, hwv, norm_mul, norm_neg, hζn, one_mul,
      ← norm_neg (u - v), neg_sub]
  · rw [show v - w = -(w - v) by ring, norm_neg, hwv, norm_mul, norm_neg, hζn, one_mul,
      show w - u = (1 - ζ) * (v - u) from key, norm_mul, h1ζ, one_mul]

/-- `ζ = e^{iπ/3}` satisfies `ζ² - ζ + 1 = 0`. -/
lemma exp_pi_div_three :
    (exp (↑(Real.pi / 3) * I)) ^ 2 - exp (↑(Real.pi / 3) * I) + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [sq] <;> nlinarith [h3]

end Napoleon
