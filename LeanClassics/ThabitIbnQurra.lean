import Mathlib

/-!
# Thābit ibn Qurra's rule for amicable numbers

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

namespace ThabitIbnQurra

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at this
  rw [this]; ring

lemma sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (k + 1)]
    omega

/-- **Thābit ibn Qurra's theorem** (9th century). For `n ≥ 2` let `p = 3·2ⁿ⁻¹ - 1`,
`q = 3·2ⁿ - 1` and `r = 9·2²ⁿ⁻¹ - 1`. If `p`, `q` and `r` are prime, then `2ⁿ p q` and `2ⁿ r` are
amicable: each one's sum of divisors equals the sum of the two numbers. -/
theorem amicable {n : ℕ} (hn : 2 ≤ n) (hp : (3 * 2 ^ (n - 1) - 1).Prime)
    (hq : (3 * 2 ^ n - 1).Prime) (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    σ 1 (2 ^ n * (3 * 2 ^ (n - 1) - 1) * (3 * 2 ^ n - 1)) =
        2 ^ n * (3 * 2 ^ (n - 1) - 1) * (3 * 2 ^ n - 1) + 2 ^ n * (9 * 2 ^ (2 * n - 1) - 1) ∧
      σ 1 (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) =
        2 ^ n * (3 * 2 ^ (n - 1) - 1) * (3 * 2 ^ n - 1) + 2 ^ n * (9 * 2 ^ (2 * n - 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp hq hr ⊢
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hr ⊢
  set x := 2 ^ m with hx
  have hx2 : 2 ≤ x := by
    rw [hx]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (m + 1) = 2 * x := by rw [pow_succ]; ring
  have e2 : 2 ^ (2 * m + 1) = 2 * x ^ 2 := by rw [pow_succ, pow_mul']; ring
  have e3 : 2 ^ (m + 1 + 1) = 4 * x := by rw [pow_succ, pow_succ]; ring
  rw [e1] at hq ⊢
  rw [e2] at hr ⊢
  -- the three primes are odd and distinct
  have hodd : ∀ {a : ℕ}, a.Prime → 2 < a → Nat.Coprime (2 * x) a := by
    intro a ha ha2
    have hcop2 : Nat.Coprime 2 a := (Nat.coprime_primes Nat.prime_two ha).mpr (by omega)
    rw [hx, ← pow_succ']
    exact Nat.Coprime.pow_left _ hcop2
  have hp2 : 2 < 3 * x - 1 := by omega
  have hq2 : 2 < 3 * (2 * x) - 1 := by omega
  have hx4 : 4 ≤ x ^ 2 := by nlinarith
  have hr2 : 2 < 9 * (2 * x ^ 2) - 1 := by omega
  have hpq : Nat.Coprime (3 * x - 1) (3 * (2 * x) - 1) :=
    (Nat.coprime_primes hp hq).mpr (by omega)
  have hσ2 : σ 1 (2 * x) = 4 * x - 1 := by rw [← e1, sigma_two_pow, e3]
  have hM : σ 1 (2 * x * (3 * x - 1) * (3 * (2 * x) - 1)) =
      (4 * x - 1) * (3 * x - 1 + 1) * (3 * (2 * x) - 1 + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left (hodd hq hq2) hpq),
      isMultiplicative_sigma.map_mul_of_coprime (hodd hp hp2), hσ2, sigma_prime hp, sigma_prime hq]
  have hN : σ 1 (2 * x * (9 * (2 * x ^ 2) - 1)) = (4 * x - 1) * (9 * (2 * x ^ 2) - 1 + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hodd hr hr2), hσ2, sigma_prime hr]
  rw [hM, hN]
  have h1 : 1 ≤ 3 * x := by omega
  have h2 : 1 ≤ 3 * (2 * x) := by omega
  have h3 : 1 ≤ 4 * x := by omega
  have h4 : 1 ≤ 9 * (2 * x ^ 2) := by omega
  constructor <;> zify [h1, h2, h3, h4] <;> ring

end ThabitIbnQurra
