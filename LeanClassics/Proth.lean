import Mathlib

/-!
# Proth's theorem

**Proth's theorem** (1878): let `N = k·2ⁿ + 1` with `k` odd and `k < 2ⁿ`. If
`a ^ ((N - 1) / 2) ≡ -1 (mod N)` for some `a`, then `N` is prime.

Proof: let `q` be the least prime factor of `N`. Modulo `q`, `b = a ^ k` has order exactly `2ⁿ`,
so `2ⁿ ∣ q - 1` and `q > 2ⁿ`. Then `q² > k·2ⁿ + 1 = N`, so `N` is prime.

Reference: F. Proth, *Théorèmes sur les nombres premiers*, C. R. Acad. Sci. Paris 87 (1878), 926.
-/

namespace Proth

/-- **Proth's theorem** (1878). Let `N = k 2ⁿ + 1` with `k` odd and `k < 2ⁿ`. If some `a`
satisfies `a ^ ((N - 1) / 2) ≡ -1 (mod N)`, then `N` is prime. -/
theorem prime_of_dvd {k n a : ℕ} (hk : Odd k) (hkn : k < 2 ^ n)
    (ha : k * 2 ^ n + 1 ∣ a ^ ((k * 2 ^ n + 1 - 1) / 2) + 1) : (k * 2 ^ n + 1).Prime := by
  set N := k * 2 ^ n + 1 with hN
  have hk1 : 1 ≤ k := hk.pos
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp at hkn
    omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have he : (N - 1) / 2 = k * 2 ^ (n - 1) := by
    rw [hN, Nat.add_sub_cancel, hpow, show k * (2 * 2 ^ (n - 1)) = 2 * (k * 2 ^ (n - 1)) by ring]
    simp
  rw [he] at ha
  by_contra hNp
  set q := N.minFac with hq_def
  have hN1 : N ≠ 1 := by have := Nat.one_le_two_pow (n := n); rw [hN]; nlinarith
  have hq : q.Prime := Nat.minFac_prime hN1
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  -- `q` is odd, since `N` is odd
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqN
    have : 2 ∣ k * 2 ^ n := ⟨k * 2 ^ (n - 1), by rw [hpow]; ring⟩
    omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  -- `b = a ^ k` has order exactly `2 ^ n` modulo `q`
  set b : ZMod q := (a : ZMod q) ^ k with hb
  have hb1 : b ^ 2 ^ (n - 1) = -1 := by
    have : ((a ^ (k * 2 ^ (n - 1)) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hqN.trans ha)
    push_cast at this
    rw [hb, ← pow_mul]
    exact eq_neg_of_add_eq_zero_left this
  have hb2 : b ^ 2 ^ (n - 1 + 1) = 1 := by
    rw [pow_succ, pow_mul, hb1]; norm_num
  have hord : orderOf b = 2 ^ (n - 1 + 1) :=
    orderOf_eq_prime_pow (by rw [hb1]; exact ZMod.neg_one_ne_one) hb2
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hb2
    exact zero_ne_one hb2
  have hdvd : 2 ^ n ∣ q - 1 := by
    have := ZMod.orderOf_dvd_card_sub_one hb0
    rwa [hord, show n - 1 + 1 = n by omega] at this
  have hqge : 2 ^ n + 1 ≤ q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
    omega
  -- but then `q ^ 2 > N`
  have : N < q ^ 2 := by
    have h1 : k * 2 ^ n + 1 < (2 ^ n + 1) ^ 2 := by nlinarith
    calc N = k * 2 ^ n + 1 := rfl
      _ < (2 ^ n + 1) ^ 2 := h1
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hqge 2
  omega

/-- Proth's theorem with the hypothesis written in `ZMod N`. -/
theorem prime_of_pow_eq_neg_one {k n : ℕ} (hk : Odd k) (hkn : k < 2 ^ n)
    {a : ZMod (k * 2 ^ n + 1)} (ha : a ^ ((k * 2 ^ n + 1 - 1) / 2) = -1) :
    (k * 2 ^ n + 1).Prime := by
  refine prime_of_dvd (a := a.val) hk hkn ?_
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp only [Nat.add_sub_cancel] at ha
  rw [ha, neg_add_cancel]

example : (13 : ℕ).Prime := prime_of_dvd (k := 3) (n := 2) (a := 2) (by decide) (by decide) (by decide)

end Proth
