import Mathlib

/-!
# Lami's theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open EuclideanGeometry

namespace Lami

open InnerProductGeometry RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Lami's theorem.** If three forces `F₁, F₂, F₃` are in equilibrium (`F₁ + F₂ + F₃ = 0`), each
is proportional to the sine of the angle between the other two:
`‖F₁‖ / sin(F₂, F₃) = ‖F₂‖ / sin(F₃, F₁) = ‖F₃‖ / sin(F₁, F₂)`, stated here without division. -/
theorem norm_mul_sin {F₁ F₂ F₃ : V} (h : F₁ + F₂ + F₃ = 0) :
    ‖F₁‖ * Real.sin (angle F₃ F₁) * ‖F₃‖ = ‖F₂‖ * Real.sin (angle F₂ F₃) * ‖F₃‖ ∧
      ‖F₂‖ * Real.sin (angle F₁ F₂) * ‖F₁‖ = ‖F₃‖ * Real.sin (angle F₃ F₁) * ‖F₁‖ := by
  have hF₃ : F₃ = -(F₁ + F₂) := eq_neg_of_add_eq_zero_right h
  -- all three Gram determinants agree
  have g := fun x y : V => sin_angle_mul_norm_mul_norm x y
  have e23 := g F₂ F₃
  have e31 := g F₃ F₁
  have e12 := g F₁ F₂
  have hgram1 : ⟪F₂, F₂⟫ * ⟪F₃, F₃⟫ - ⟪F₂, F₃⟫ * ⟪F₂, F₃⟫ =
      ⟪F₃, F₃⟫ * ⟪F₁, F₁⟫ - ⟪F₃, F₁⟫ * ⟪F₃, F₁⟫ := by
    rw [hF₃]
    simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
      real_inner_comm F₁ F₂]
    ring
  have hgram2 : ⟪F₁, F₁⟫ * ⟪F₂, F₂⟫ - ⟪F₁, F₂⟫ * ⟪F₁, F₂⟫ =
      ⟪F₃, F₃⟫ * ⟪F₁, F₁⟫ - ⟪F₃, F₁⟫ * ⟪F₃, F₁⟫ := by
    rw [hF₃]
    simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
      real_inner_comm F₁ F₂]
    ring
  constructor
  · have := e23.trans (congrArg Real.sqrt hgram1) |>.trans e31.symm
    linarith [this]
  · have := e12.trans (congrArg Real.sqrt hgram2) |>.trans e31.symm
    linarith [this]

end Lami
