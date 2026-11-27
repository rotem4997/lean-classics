import Mathlib

/-!
# The intercept theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace Intercept

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The intercept theorem** (Thales). Two rays from `O = 0` with independent directions `u, v`
are cut by the lines `AC` and `BD`, where `A = a u`, `B = b u`, `C = c v`, `D = d v` and
`a ≠ 0`. The lines are parallel (`BD ∥ AC`) iff `OA : OB = OC : OD`, i.e. `a d = b c`. -/
theorem parallel_iff {u v : V} (huv : LinearIndependent ℝ ![u, v]) {a b c d : ℝ} (ha : a ≠ 0) :
    (∃ t : ℝ, d • v - b • u = t • (c • v - a • u)) ↔ a * d = b * c := by
  have hind := LinearIndependent.pair_iff.mp huv
  constructor
  · rintro ⟨t, ht⟩
    have h : (t * a - b) • u + (d - t * c) • v = 0 := by
      rw [sub_smul, sub_smul, mul_smul, mul_smul]
      have : t • (c • v - a • u) = t • c • v - t • a • u := by rw [smul_sub]
      rw [← sub_eq_zero] at ht
      rw [this] at ht
      rw [← ht]; abel
    obtain ⟨h1, h2⟩ := hind _ _ h
    have e1 : b = t * a := by linarith
    have e2 : d = t * c := by linarith
    rw [e1, e2]; ring
  · intro h
    refine ⟨b / a, ?_⟩
    have hd : d = b / a * c := by field_simp; linarith
    rw [smul_sub, smul_smul, smul_smul, ← hd, div_mul_cancel₀ b ha]

end Intercept
