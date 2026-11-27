import Mathlib

/-!
# Midy's theorem (halves of repeating decimals sum to 9s)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace Midy

/-- **Midy's theorem.** Let `p` be a prime and `b ≥ 2` a base whose multiplicative order modulo
`p` is even, `2k`. For `0 < a < p` the repetend of `a / p` in base `b` is `N = a (b^{2k} - 1) / p`.
Splitting it into two halves of `k` digits, `N = A bᵏ + B`, gives `A + B = bᵏ - 1`: the halves
add up to a string of `(b - 1)`-digits. -/
theorem halves_add {b p k a : ℕ} (hp : p.Prime) (hk : orderOf (b : ZMod p) = 2 * k)
    (ha : 0 < a) (hap : a < p) :
    a * (b ^ (2 * k) - 1) / p / b ^ k + a * (b ^ (2 * k) - 1) / p % b ^ k = b ^ k - 1 := by
  have := Fact.mk hp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  -- `bᵏ ≡ -1 (mod p)`
  have hx : ((b : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hk]; exact pow_orderOf_eq_one _
  have hx1 : (b : ZMod p) ^ k ≠ 1 := by
    intro h
    have := orderOf_le_of_pow_eq_one hk0 h
    omega
  have hneg : (b : ZMod p) ^ k = -1 := by
    have : ((b : ZMod p) ^ k - 1) * ((b : ZMod p) ^ k + 1) = 0 := by
      linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hx1
    · exact eq_neg_of_add_eq_zero_left h
  have hdvd : p ∣ b ^ k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hneg]; ring
  obtain ⟨c', hc'⟩ := hdvd
  set c := a * c' with hc
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have h1 : p ∣ 1 := ⟨c', by simpa [zero_pow hk0.ne'] using hc'⟩
      exact absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
    · exact hb
  have hbk : 1 ≤ b ^ k := Nat.one_le_pow _ _ hb0
  -- `p c = a (bᵏ + 1)`, so `1 ≤ c ≤ bᵏ`
  have hpc : p * c = a * (b ^ k + 1) := by rw [hc, hc']; ring
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hpc; nlinarith
    · exact h
  have hcle : c ≤ b ^ k := by
    by_contra h
    have : p * (b ^ k + 1) ≤ p * c := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  -- `N = c (bᵏ - 1) = (c - 1) bᵏ + (bᵏ - c)`
  have hN : a * (b ^ (2 * k) - 1) / p = (c - 1) * b ^ k + (b ^ k - c) := by
    have h2 : b ^ (2 * k) - 1 = (b ^ k + 1) * (b ^ k - 1) := by
      rw [show 2 * k = k + k by ring, pow_add]
      zify [hbk, show 1 ≤ b ^ k * b ^ k from Nat.one_le_iff_ne_zero.mpr (by positivity)]
      ring
    rw [h2, ← mul_assoc, ← hpc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    zify [hc1, hcle, hbk]
    ring
  have e : (c - 1) * b ^ k + (b ^ k - c) = (b ^ k - c) + b ^ k * (c - 1) := by ring
  rw [hN, e, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end Midy
