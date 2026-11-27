import Mathlib

/-!
# The Stolz–Cesàro theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace StolzCesaro

open Filter Topology

/-- **The Stolz–Cesàro theorem** (`·/∞` case). If `b` is strictly increasing and unbounded and
`(aₙ₊₁ - aₙ) / (bₙ₊₁ - bₙ) → L`, then `aₙ / bₙ → L`. -/
theorem tendsto_div {a b : ℕ → ℝ} {L : ℝ} (hb : StrictMono b) (hbt : Tendsto b atTop atTop)
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hbt) 1)
  set N := max N₁ N₂
  have hbpos : ∀ n ≥ N, 0 < b n := fun n hn =>
    lt_of_lt_of_le one_pos (hN₂ n (le_trans (le_max_right _ _) hn))
  -- telescoping: `|a n - a N - L (b n - b N)| ≤ ε/2 (b n - b N)` for `n ≥ N`
  have htel : ∀ k, |a (N + k) - a N - L * (b (N + k) - b N)| ≤ ε / 2 * (b (N + k) - b N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : 0 < b (N + k + 1) - b (N + k) := sub_pos.mpr (hb (by omega))
      have hstep := hN₁ (N + k) (le_trans (le_max_left N₁ N₂) (show N ≤ N + k by omega))
      rw [Real.dist_eq, div_sub' hd.ne', abs_div, abs_of_pos hd, div_lt_iff₀ hd] at hstep
      rw [show N + (k + 1) = N + k + 1 by omega]
      calc |a (N + k + 1) - a N - L * (b (N + k + 1) - b N)|
          = |(a (N + k) - a N - L * (b (N + k) - b N)) +
              (a (N + k + 1) - a (N + k) - L * (b (N + k + 1) - b (N + k)))| := by ring_nf
        _ ≤ |a (N + k) - a N - L * (b (N + k) - b N)| +
              |a (N + k + 1) - a (N + k) - L * (b (N + k + 1) - b (N + k))| := abs_add_le _ _
        _ ≤ ε / 2 * (b (N + k) - b N) + ε / 2 * (b (N + k + 1) - b (N + k)) := by
            gcongr
            · have : a (N + k + 1) - a (N + k) - L * (b (N + k + 1) - b (N + k)) =
                  a (N + k + 1) - a (N + k) - (b (N + k + 1) - b (N + k)) * L := by ring
              rw [this]; exact hstep.le
        _ = ε / 2 * (b (N + k + 1) - b N) := by ring
  -- the fixed part `(a N - L b N) / b n` tends to `0`
  have hfix : Tendsto (fun n => (a N - L * b N) / b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hbt
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hfix) (ε / 2) (by linarith)
  refine ⟨max N M, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbn := hbpos n hnN
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have hfixn := hM (N + k) (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero] at hfixn
  have hbN := hbpos N le_rfl
  have hkey := htel k
  rw [Real.dist_eq]
  have hsplit : a (N + k) / b (N + k) - L =
      (a N - L * b N) / b (N + k) + (a (N + k) - a N - L * (b (N + k) - b N)) / b (N + k) := by
    field_simp; ring
  rw [hsplit]
  calc |(a N - L * b N) / b (N + k) + (a (N + k) - a N - L * (b (N + k) - b N)) / b (N + k)|
      ≤ |(a N - L * b N) / b (N + k)| + |(a (N + k) - a N - L * (b (N + k) - b N)) / b (N + k)| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le hfixn
        rw [abs_div, abs_of_pos hbn, div_le_iff₀ hbn]
        nlinarith
    _ = ε := by ring

end StolzCesaro
