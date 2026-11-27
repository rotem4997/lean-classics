import Mathlib

/-!
# Van Schooten's theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open EuclideanGeometry

namespace VanSchooten

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Van Schooten's theorem.** Let `ABC` be an equilateral triangle and `P` a point of its
circumcircle on the arc `BC` not containing `A` (so the chords `AQ` and `BC` cross, at `X`).
Then `QA = QB + QC`. -/
theorem dist_eq_add {A B C Q X : P} (hAB : A ≠ B) (h1 : dist A B = dist B C)
    (h2 : dist B C = dist C A) (hcos : Cospherical ({A, B, Q, C} : Set P))
    (hAXP : ∠ A X Q = Real.pi) (hBXC : ∠ B X C = Real.pi) :
    dist Q A = dist Q B + dist Q C := by
  have hpt := mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcos hAXP hBXC
  have hs : 0 < dist A B := dist_pos.mpr hAB
  rw [dist_comm A Q, dist_comm B Q, dist_comm Q C, ← h2, ← h1] at hpt
  rw [dist_comm C Q] at hpt
  apply mul_right_cancel₀ hs.ne'
  linarith [hpt]

end VanSchooten
