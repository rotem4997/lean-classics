import Mathlib

/-!
# The Gauss–Markov theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace GaussMarkov

open Matrix

/-- **The Gauss–Markov theorem**, in its covariance form. In the linear model `y = Xβ + ε` with
`Cov ε = σ² I`, the covariance of a linear estimator `C y` is `σ² C Cᵀ`. If `XᵀX` is invertible,
the least-squares estimator `B = (XᵀX)⁻¹Xᵀ` is unbiased (`B X = 1`). For every other linear
unbiased estimator `C` (`C X = 1`), the matrix `C Cᵀ - B Bᵀ` is positive semidefinite: least
squares is the best linear unbiased estimator. -/
theorem posSemidef_sub {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (X : Matrix n k ℝ) (hX : IsUnit (Xᵀ * X).det) (C : Matrix k n ℝ) (hC : C * X = 1) :
    ((Xᵀ * X)⁻¹ * Xᵀ) * X = 1 ∧
      (C * Cᵀ - ((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ).PosSemidef := by
  set B := (Xᵀ * X)⁻¹ * Xᵀ with hB
  have hBX : B * X = 1 := by rw [hB, Matrix.mul_assoc, nonsing_inv_mul _ hX]
  refine ⟨hBX, ?_⟩
  set D := C - B with hD
  have hDX : D * X = 0 := by rw [hD, Matrix.sub_mul, hC, hBX, sub_self]
  have hsymm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hBD : B * Dᵀ = 0 := by
    rw [hB, Matrix.mul_assoc, ← transpose_mul, hDX, transpose_zero, Matrix.mul_zero]
  have hDB : D * Bᵀ = 0 := by
    rw [← transpose_transpose (D * Bᵀ), transpose_mul, transpose_transpose, hBD, transpose_zero]
  have hCB : C = B + D := by rw [hD]; abel
  have key : C * Cᵀ - B * Bᵀ = D * Dᵀ := by
    rw [hCB, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hBD, hDB]
    abel
  rw [key]
  have := posSemidef_self_mul_conjTranspose D
  simpa [conjTranspose_eq_transpose_of_trivial] using this

end GaussMarkov
