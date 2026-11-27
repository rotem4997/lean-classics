import Mathlib

/-!
# The angle bisector theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open EuclideanGeometry

namespace AngleBisector

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **The angle bisector theorem.** If `D` lies strictly between `B` and `C` and `AD` bisects the
angle `BAC` of a nondegenerate triangle, then `BD : DC = AB : AC`. -/
theorem dist_mul_eq {A B C D : P} (hABC : ¬ Collinear ℝ {A, B, C}) (hD : Sbtw ℝ B D C)
    (hbis : ∠ B A D = ∠ D A C) : dist B D * dist A C = dist D C * dist A B := by
  -- law of sines in the triangles `ABD` and `ADC`
  have s1 := sin_angle_mul_dist_eq_sin_angle_mul_dist D A B
  have s2 := sin_angle_mul_dist_eq_sin_angle_mul_dist D A C
  -- the angles at `D` are supplementary
  have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi A hD.angle₁₂₃_eq_pi
  have hsin : Real.sin (∠ B D A) = Real.sin (∠ C D A) := by
    rw [angle_comm B D A, angle_comm C D A, show ∠ A D B = Real.pi - ∠ A D C by linarith,
      Real.sin_pi_sub]
  -- the half angle has nonzero sine, since `A` is off the line `BC`
  have hθ : Real.sin (∠ B A D) ≠ 0 := by
    intro h0
    apply hABC
    have hcol : Collinear ℝ ({B, A, D} : Set P) :=
      collinear_iff_eq_or_eq_or_sin_eq_zero.mpr (Or.inr (Or.inr h0))
    have hDB : D ≠ B := hD.ne_left
    have hC : C ∈ line[ℝ, B, D] :=
      (collinear_insert_of_mem_affineSpan_pair hD.wbtw.mem_affineSpan).mem_affineSpan_of_mem_of_ne
        (by simp) (by simp) (by simp) hDB.symm
    have hC' : C ∈ affineSpan ℝ ({B, A, D} : Set P) :=
      affineSpan_mono ℝ (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto) hC
    have := (collinear_insert_iff_of_mem_affineSpan hC').mpr hcol
    exact this.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  rw [angle_comm D A B] at s1
  rw [← hbis] at s2
  rw [dist_comm A B] at s1
  rw [dist_comm A C] at s2
  -- `AB sin θ = BD sin φ` and `AC sin θ = CD sin φ`
  apply mul_left_cancel₀ hθ
  rw [dist_comm D C]
  have e1 : Real.sin (∠ B A D) * dist B A = Real.sin (∠ B D A) * dist B D := by linarith [s1]
  have e2 : Real.sin (∠ B A D) * dist C A = Real.sin (∠ C D A) * dist C D := by linarith [s2]
  rw [dist_comm A C, dist_comm A B]
  calc Real.sin (∠ B A D) * (dist B D * dist C A)
      = dist B D * (Real.sin (∠ B A D) * dist C A) := by ring
    _ = dist B D * (Real.sin (∠ C D A) * dist C D) := by rw [e2]
    _ = dist C D * (Real.sin (∠ B D A) * dist B D) := by rw [hsin]; ring
    _ = dist C D * (Real.sin (∠ B A D) * dist B A) := by rw [e1]
    _ = Real.sin (∠ B A D) * (dist C D * dist B A) := by ring

end AngleBisector
