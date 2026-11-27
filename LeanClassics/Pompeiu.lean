import Mathlib

/-!
# Pompeiu's theorem (distances from a point to the vertices of an equilateral triangle)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Complex

namespace Pompeiu

/-- **Pompeiu's theorem.** For an equilateral triangle `ABC` and any point `X`, the distances
`XA, XB, XC` satisfy the triangle inequalities, so they are the sides of a (possibly degenerate)
triangle. -/
theorem triangle_inequalities {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {A B C X : P} (hAB : A ≠ B)
    (h1 : dist A B = dist B C) (h2 : dist B C = dist C A) :
    dist X A ≤ dist X B + dist X C ∧ dist X B ≤ dist X C + dist X A ∧
      dist X C ≤ dist X A + dist X B := by
  have hs0 : 0 < dist A B := dist_pos.mpr hAB
  have p1 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist X B A C
  have p2 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist X C B A
  have p3 := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist X A C B
  rw [dist_comm B A, dist_comm A C, ← h2, ← h1] at p1
  rw [dist_comm C B, dist_comm B A, ← h2, ← h1] at p2
  rw [dist_comm A C, dist_comm C B, ← h2, ← h1] at p3
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_mul_le_mul_right (by linarith) hs0
  · exact le_of_mul_le_mul_right (by linarith) hs0
  · exact le_of_mul_le_mul_right (by linarith) hs0

end Pompeiu
