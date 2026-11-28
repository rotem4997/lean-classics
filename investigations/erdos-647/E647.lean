import FormalConjectures.ErdosProblems.«647»

/-!
# Erdős Problem 647: structure of hypothetical solutions

If `n > 24` and `m + τ(m) ≤ n + 2` for all `m < n`, then `24 ∣ n`, and `n - 2 = 2p` for a prime `p`.
Here `τ = σ 0`.
-/

namespace Erdos647Structure

open ArithmeticFunction ArithmeticFunction.sigma

/-- A list of distinct divisors of `m ≠ 0` bounds `τ(m)` from below. -/
theorem card_le_tau {m : ℕ} (hm : m ≠ 0) (l : List ℕ) (hl : l.Nodup) (h : ∀ d ∈ l, d ∣ m) :
    l.length ≤ σ 0 m := by
  rw [sigma_zero_apply, ← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun d hd => Nat.mem_divisors.2 ⟨h d (List.mem_toFinset.1 hd), hm⟩

theorem structure_of_solution {n : ℕ} (hn : 24 < n) (H : ∀ m < n, m + σ 0 m ≤ n + 2) :
    24 ∣ n ∧ Nat.Prime ((n - 2) / 2) := by
  have H1 := H (n - 1) (by omega)
  have H2 := H (n - 2) (by omega)
  have H4 := H (n - 4) (by omega)
  -- Step A: `n` is even
  have hA : n % 2 = 0 := by
    by_contra hodd
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = 2 * k := ⟨(n - 1) / 2, by omega⟩
    have := card_le_tau (m := n - 1) (by omega) [1, 2, k, 2 * k]
      (by simp; omega) (by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl <;>
        simp [hk])
    simp at this; omega
  -- Step B: `n - 2 = 2k` with `k` odd and prime
  obtain ⟨k, hk⟩ : ∃ k, n - 2 = 2 * k := ⟨(n - 2) / 2, by omega⟩
  have hkodd : k % 2 = 1 := by
    by_contra hev
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have := card_le_tau (m := n - 2) (by omega) [1, 2, 4, k, 2 * k]
      (by simp; omega) (by
        intro d hd; simp at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact ⟨k, hk⟩
        · exact ⟨j, by rw [hk, hj]; ring⟩
        · exact ⟨2, by rw [hk]; ring⟩
        · exact ⟨1, by rw [hk]; ring⟩)
    simp at this; omega
  have hkprime : Nat.Prime k := by
    rw [Nat.prime_def]
    refine ⟨by omega, fun a ha => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨b, hb⟩ := ha
    have ha0 : a ≠ 0 := by rintro rfl; omega
    have hb1 : b ≠ 1 := by rintro rfl; simp at hb; exact hne.2 hb.symm
    have hb0 : b ≠ 0 := by rintro rfl; omega
    have hak : a < k := by
      rcases Nat.lt_or_ge a k with h | h
      · exact h
      · exfalso; have : 2 ≤ b := by omega
        have hk0 : 0 < k := by omega
        nlinarith
    have ha2 : a ≠ 2 := by rintro rfl; omega
    have := card_le_tau (m := n - 2) (by omega) [1, 2, a, k, 2 * k]
      (by simp; omega) (by
        intro d hd; simp at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact ⟨k, hk⟩
        · exact ⟨2 * b, by rw [hk, hb]; ring⟩
        · exact ⟨2, by rw [hk]; ring⟩
        · exact ⟨1, by rw [hk]; ring⟩)
    simp at this; omega
  -- Step C: `3 ∣ n`
  have h3a : (n - 1) % 3 ≠ 0 := by
    intro h3
    obtain ⟨j, hj⟩ : ∃ j, n - 1 = 3 * j := ⟨(n - 1) / 3, by omega⟩
    have := card_le_tau (m := n - 1) (by omega) [1, 3, j, 3 * j]
      (by simp; omega) (by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl <;>
        simp [hj])
    simp at this; omega
  have h3b : (n - 2) % 3 ≠ 0 := by
    intro h3
    have : 3 ∣ k := by
      have : 3 ∣ 2 * k := by rw [← hk]; exact Nat.dvd_of_mod_eq_zero h3
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) this)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hkprime).1 this
    omega
  -- Step E: `n - 4 = 4j` with `j` odd
  obtain ⟨j, hj⟩ : ∃ j, n - 4 = 4 * j := ⟨(n - 4) / 4, by omega⟩
  have hjodd : j % 2 = 1 := by
    by_contra hev
    obtain ⟨i, hi⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    -- `n - 4 = 8i`, and `3 ∤ n - 4`, so `i` is coprime to 6 and at least 3
    by_cases hi8 : i = 4
    · -- `n = 36`, but `n - 1 = 35` has the four divisors `1, 5, 7, 35`
      subst hi8
      have hn36 : n = 36 := by omega
      subst hn36
      have := card_le_tau (m := 36 - 1) (by norm_num) [1, 5, 7, 35] (by decide)
        (by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> norm_num)
      simp at this; norm_num at H1; omega
    · have := card_le_tau (m := n - 4) (by omega) [1, 2, 4, 8, j, 2 * j, 4 * j]
        (by simp; omega) (by
          intro d hd; simp at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact one_dvd _
          · exact ⟨2 * j, by rw [hj]; ring⟩
          · exact ⟨j, by rw [hj]⟩
          · exact ⟨i, by rw [hj, hi]; ring⟩
          · exact ⟨4, by rw [hj]; ring⟩
          · exact ⟨2, by rw [hj]; ring⟩
          · exact ⟨1, by rw [hj]; ring⟩)
      simp at this; omega
  refine ⟨?_, by rw [show (n - 2) / 2 = k by omega]; exact hkprime⟩
  have h8 : n % 8 = 0 := by omega
  have h3 : n % 3 = 0 := by
    by_contra h
    have : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h' | h'
    · exact h3a (by omega)
    · exact h3b (by omega)
  omega

/-- Any witness to `Erdos647.erdos_647`, in the exact form of the official statement, is divisible by
`24` and has `(n - 2)/2` prime. -/
theorem witness_structure {n : ℕ} (hn : n > 24) (h : ⨆ m : Fin n, m + σ 0 m ≤ n + 2) :
    24 ∣ n ∧ Nat.Prime ((n - 2) / 2) := by
  refine structure_of_solution hn fun m hm => ?_
  have hb : BddAbove (Set.range fun m : Fin n => (m : ℕ) + σ 0 m) := Set.finite_range _ |>.bddAbove
  exact le_trans (le_ciSup hb ⟨m, hm⟩) h

end Erdos647Structure

#print axioms Erdos647Structure.witness_structure
