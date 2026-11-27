import Mathlib

/-!
# Euler's rotation theorem (every rotation of ℝ³ fixes an axis)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Complex

namespace EulerRotation

open Matrix

/-- **Euler's rotation theorem**: every rotation of `ℝ³` fixes a nonzero vector (an axis). -/
theorem exists_fixed_axis (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ∃ v ≠ 0, A *ᵥ v = v := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hA
  obtain ⟨horth, hdet⟩ := hA
  have hdet0 : (A - 1).det = 0 := by
    have h1 : A - 1 = A * (1 - Aᵀ) := by rw [mul_sub, mul_one, horth]
    have h2 : (A - 1).det = (1 - A).det := by
      rw [h1, det_mul, hdet, one_mul, ← det_transpose]
      simp [transpose_sub]
    have h3 : (1 - A).det = -(A - 1).det := by
      rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - A = -(A - 1) by abel, det_neg, Fintype.card_fin]
      ring
    linarith
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hAv
  exact hAv

end EulerRotation
