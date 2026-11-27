import Mathlib

/-!
# Monge's three-circle theorem (external homothety centres are collinear)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace Monge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The external centre of similitude of the circles `(O₁, r₁)` and `(O₂, r₂)` (`r₁ ≠ r₂`): the
point `H` with `r₂ (H - O₁) = r₁ (H - O₂)`. -/
noncomputable def extCenter (O₁ O₂ : V) (r₁ r₂ : ℝ) : V := (r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂)

lemma extCenter_spec {O₁ O₂ : V} {r₁ r₂ : ℝ} (h : r₁ ≠ r₂) :
    (r₂ - r₁) • extCenter O₁ O₂ r₁ r₂ = r₂ • O₁ - r₁ • O₂ := by
  rw [extCenter, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), one_smul]

/-- **Monge's theorem.** For three circles with pairwise distinct radii, the three external
centres of similitude are collinear. -/
theorem collinear_extCenter (O₁ O₂ O₃ : V) {r₁ r₂ r₃ : ℝ} (h₃ : r₃ ≠ 0) (h₁₂ : r₁ ≠ r₂)
    (h₂₃ : r₂ ≠ r₃) (h₃₁ : r₃ ≠ r₁) :
    Collinear ℝ {extCenter O₁ O₂ r₁ r₂, extCenter O₂ O₃ r₂ r₃, extCenter O₃ O₁ r₃ r₁} := by
  set H₁₂ := extCenter O₁ O₂ r₁ r₂
  set H₂₃ := extCenter O₂ O₃ r₂ r₃
  set H₃₁ := extCenter O₃ O₁ r₃ r₁
  have e₁ := extCenter_spec (O₁ := O₁) (O₂ := O₂) h₁₂
  have e₂ := extCenter_spec (O₁ := O₂) (O₂ := O₃) h₂₃
  have e₃ := extCenter_spec (O₁ := O₃) (O₂ := O₁) h₃₁
  -- the linear relation `r₃ (r₂ - r₁) H₁₂ + r₁ (r₃ - r₂) H₂₃ + r₂ (r₁ - r₃) H₃₁ = 0`
  have hrel : (r₃ * (r₂ - r₁)) • H₁₂ = (-(r₁ * (r₃ - r₂))) • H₂₃ + (-(r₂ * (r₁ - r₃))) • H₃₁ := by
    rw [mul_smul, e₁, neg_smul, neg_smul, mul_smul, mul_smul, e₂, e₃]
    simp only [smul_sub, smul_smul]
    module
  have ha : r₃ * (r₂ - r₁) ≠ 0 := mul_ne_zero h₃ (sub_ne_zero.mpr h₁₂.symm)
  set t := -(r₁ * (r₃ - r₂)) / (r₃ * (r₂ - r₁)) with ht
  have hH : H₁₂ = AffineMap.lineMap H₃₁ H₂₃ t := by
    rw [AffineMap.lineMap_apply_module]
    apply smul_right_injective V ha
    simp only
    rw [hrel, smul_add, smul_smul, smul_smul, ht]
    have h1 : r₃ * (r₂ - r₁) * (1 - -(r₁ * (r₃ - r₂)) / (r₃ * (r₂ - r₁))) =
        -(r₂ * (r₁ - r₃)) := by field_simp; ring
    have h2 : r₃ * (r₂ - r₁) * (-(r₁ * (r₃ - r₂)) / (r₃ * (r₂ - r₁))) = -(r₁ * (r₃ - r₂)) := by
      field_simp
    rw [h1, h2, add_comm]
  rw [hH]
  exact collinear_insert_of_mem_affineSpan_pair (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    |>.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto)

end Monge
