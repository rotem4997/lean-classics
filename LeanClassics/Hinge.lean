import Mathlib

/-!
# The hinge theorem (SAS inequality)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open EuclideanGeometry

namespace Hinge

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **The hinge theorem** (Euclid I.24). If two sides of one triangle equal two sides of another,
and the included angle of the first is larger, then the third side of the first is longer. -/
theorem dist_lt_dist {A B C D E F : P} (hB : A ≠ B) (hC : A ≠ C) (hAB : dist A B = dist D E)
    (hAC : dist A C = dist D F) (hang : ∠ E D F < ∠ B A C) : dist E F < dist B C := by
  have l1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B A C
  have l2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle E D F
  have hcos : Real.cos (∠ B A C) < Real.cos (∠ E D F) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hang
  have hb : 0 < dist B A := dist_pos.mpr hB.symm
  have hc : 0 < dist C A := dist_pos.mpr hC.symm
  rw [dist_comm B A, hAB] at l1 hb
  rw [dist_comm C A, hAC] at l1 hc
  rw [dist_comm E D, dist_comm F D] at l2
  have hsq : dist E F * dist E F < dist B C * dist B C := by
    rw [l1, l2]
    nlinarith [mul_pos hb hc]
  nlinarith [dist_nonneg (x := E) (y := F), dist_nonneg (x := B) (y := C)]

end Hinge
