import Mathlib

/-!
# Van Aubel's theorem (quadrilateral with squares on its sides)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Complex

namespace VanAubel

/-- Centre of the square erected on the side from `x` to `y` (on the right of `x → y`). -/
noncomputable def sqCenter (x y : ℂ) : ℂ := ((1 + I) * x + (1 - I) * y) / 2

/-- **Van Aubel's theorem.** For squares erected on the four sides of a quadrilateral `abcd`, the
segments joining the centres of opposite squares are perpendicular and of equal length: the
second is the first rotated by a right angle. -/
theorem sub_eq_I_mul (a b c d : ℂ) :
    sqCenter d a - sqCenter b c = I * (sqCenter c d - sqCenter a b) := by
  unfold sqCenter
  linear_combination (a - b - c + d) / 2 * I_sq

theorem norm_eq (a b c d : ℂ) :
    ‖sqCenter d a - sqCenter b c‖ = ‖sqCenter c d - sqCenter a b‖ := by
  rw [sub_eq_I_mul, norm_mul, norm_I, one_mul]

end VanAubel
