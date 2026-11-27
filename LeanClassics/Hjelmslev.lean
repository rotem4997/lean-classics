import Mathlib

/-!
# Hjelmslev's theorem (midpoints of isometric images are collinear)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace Hjelmslev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hjelmslev's theorem.** If `f` is an isometry of a real normed space, then for any collinear
points `P`, the midpoints of the segments `P f(P)` are collinear. -/
theorem collinear_midpoints (f : E ≃ᵢ E) {s : Set E} (hs : Collinear ℝ s) :
    Collinear ℝ ((fun p => midpoint ℝ p (f p)) '' s) := by
  -- by Mazur–Ulam, `f` is affine, so `p ↦ midpoint p (f p)` is affine too
  let F : E →ᵃ[ℝ] E := f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let g : E →ᵃ[ℝ] E := (2⁻¹ : ℝ) • (AffineMap.id ℝ E + F)
  have hg : (fun p => midpoint ℝ p (f p)) = g := by
    funext p
    simp [g, F, midpoint_eq_smul_add, invOf_eq_inv]
  rw [hg]
  -- affine maps preserve collinearity
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨g p₀, g.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [AffineMap.map_vadd, LinearMap.map_smul]⟩

end Hjelmslev
