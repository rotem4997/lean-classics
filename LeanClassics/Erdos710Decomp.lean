import Mathlib

/-!
# Erdős Problem 710: the large-prime decomposition

The problem asks for the least `f(n)` such that there are distinct `a₁, …, aₙ` in `(n, n + f)`
with `k ∣ a_k`. This file proves the *decomposition lemma* behind our certificates.

Take a window `(n, n + L]` and `z` with `n + L ≤ z²`. Call `x` *`z`-smooth* if all its prime
factors are `≤ z`. A full assignment exists as soon as:

* the `z`-smooth `k ∈ [1, n]` are assigned to distinct `z`-smooth multiples in the window; and
* for every prime `p > z`, the indices `r` with `r * p ≤ n` are assigned to distinct `m` with
  `r ∣ m` and `p * m` in the window. This is the original problem at scale `n / p`.

The two kinds of target cannot collide. A target divisible by a prime `p > z` is not `z`-smooth,
and a target `t ≤ z²` cannot be divisible by two different primes `> z`.

With this lemma, a computer search certifies `f(10⁷) = 26110551` (see
`investigations/erdos-710`). It is also the rigorous form of the "self-similarity" heuristic for
primes `p > √(n + L)`.
-/

namespace Erdos710

/-- `x` is `z`-smooth: every prime factor of `x` is at most `z`. -/
def Smooth (z x : ℕ) : Prop := ∀ q, q.Prime → q ∣ x → q ≤ z

/-- A number `t` with `0 < t ≤ z²` has at most one prime factor exceeding `z`. -/
theorem prime_eq_of_large {z t p q : ℕ} (ht0 : 0 < t) (ht : t ≤ z * z)
    (hp : p.Prime) (hq : q.Prime) (hzp : z < p) (hzq : z < q) (hpt : p ∣ t) (hqt : q ∣ t) :
    p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have hpq : p * q ∣ t := hcop.mul_dvd_of_dvd_of_dvd hpt hqt
  have h1 : p * q ≤ t := Nat.le_of_dvd ht0 hpq
  have h2 : z * z < p * q := Nat.mul_lt_mul'' hzp hzq
  omega

/-- **Decomposition lemma.** Smooth assignments plus assignments for each scaled instance
`p > z` give a full assignment for all `k ∈ [1, n]`. -/
theorem decomposition (n L z : ℕ) (hz : n + L ≤ z * z)
    (a₀ : ℕ → ℕ)
    (ha₀ : ∀ k ∈ Finset.Icc 1 n, Smooth z k →
      k ∣ a₀ k ∧ n < a₀ k ∧ a₀ k ≤ n + L ∧ Smooth z (a₀ k))
    (ha₀inj : ∀ k₁ ∈ Finset.Icc 1 n, ∀ k₂ ∈ Finset.Icc 1 n, Smooth z k₁ → Smooth z k₂ →
      a₀ k₁ = a₀ k₂ → k₁ = k₂)
    (b : ℕ → ℕ → ℕ)
    (hb : ∀ p, p.Prime → z < p → ∀ r, 1 ≤ r → r * p ≤ n →
      r ∣ b p r ∧ n < p * b p r ∧ p * b p r ≤ n + L)
    (hbinj : ∀ p, p.Prime → z < p → ∀ r₁ r₂, 1 ≤ r₁ → 1 ≤ r₂ → r₁ * p ≤ n → r₂ * p ≤ n →
      b p r₁ = b p r₂ → r₁ = r₂) :
    ∃ a : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, k ∣ a k ∧ n < a k ∧ a k ≤ n + L) ∧
      Set.InjOn a (Finset.Icc 1 n : Set ℕ) := by
  classical
  -- a non-smooth `k` has a prime factor `> z`
  have hex : ∀ k, ¬ Smooth z k → ∃ p, p.Prime ∧ p ∣ k ∧ z < p := by
    intro k hk
    unfold Smooth at hk
    push Not at hk
    obtain ⟨q, hq, hqk, hzq⟩ := hk
    exact ⟨q, hq, hqk, hzq⟩
  let P : ℕ → ℕ := fun k => if h : Smooth z k then 0 else Classical.choose (hex k h)
  have hP : ∀ k, ¬ Smooth z k → (P k).Prime ∧ P k ∣ k ∧ z < P k := by
    intro k hk
    simp only [P, dif_neg hk]
    exact Classical.choose_spec (hex k hk)
  let a : ℕ → ℕ := fun k => if Smooth z k then a₀ k else P k * b (P k) (k / P k)
  -- facts about the non-smooth branch
  have hns : ∀ k ∈ Finset.Icc 1 n, ¬ Smooth z k →
      1 ≤ k / P k ∧ k / P k * P k ≤ n ∧ k = P k * (k / P k) := by
    intro k hk hsk
    obtain ⟨hp, hpk, -⟩ := hP k hsk
    rw [Finset.mem_Icc] at hk
    have hkeq : k = P k * (k / P k) := (Nat.mul_div_cancel' hpk).symm
    refine ⟨?_, ?_, hkeq⟩
    · rcases Nat.eq_zero_or_pos (k / P k) with h0 | h0
      · rw [h0, mul_zero] at hkeq; omega
      · omega
    · rw [mul_comm]; omega
  refine ⟨a, ?_, ?_⟩
  · intro k hk
    by_cases hsk : Smooth z k
    · simp only [a, if_pos hsk]
      obtain ⟨h1, h2, h3, -⟩ := ha₀ k hk hsk
      exact ⟨h1, h2, h3⟩
    · simp only [a, if_neg hsk]
      obtain ⟨hp, -, hzp⟩ := hP k hsk
      obtain ⟨hr1, hrn, hkeq⟩ := hns k hk hsk
      obtain ⟨hd, hlo, hhi⟩ := hb (P k) hp hzp (k / P k) hr1 hrn
      refine ⟨?_, hlo, hhi⟩
      conv_lhs => rw [hkeq]
      exact Nat.mul_dvd_mul_left _ hd
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
    have hk₁' : k₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.2 hk₁
    have hk₂' : k₂ ∈ Finset.Icc 1 n := Finset.mem_Icc.2 hk₂
    -- a target from the non-smooth branch is not smooth
    have notsm : ∀ k ∈ Finset.Icc 1 n, ¬ Smooth z k →
        ¬ Smooth z (P k * b (P k) (k / P k)) := by
      intro k _ hsk hs
      obtain ⟨hp, -, hzp⟩ := hP k hsk
      have := hs (P k) hp (dvd_mul_right _ _)
      omega
    by_cases h₁ : Smooth z k₁ <;> by_cases h₂ : Smooth z k₂
    · simp only [a, if_pos h₁, if_pos h₂] at heq
      exact ha₀inj k₁ hk₁' k₂ hk₂' h₁ h₂ heq
    · simp only [a, if_pos h₁, if_neg h₂] at heq
      exact absurd (heq ▸ (ha₀ k₁ hk₁' h₁).2.2.2) (notsm k₂ hk₂' h₂)
    · simp only [a, if_neg h₁, if_pos h₂] at heq
      exact absurd (heq.symm ▸ (ha₀ k₂ hk₂' h₂).2.2.2) (notsm k₁ hk₁' h₁)
    · simp only [a, if_neg h₁, if_neg h₂] at heq
      obtain ⟨hp₁, -, hz₁⟩ := hP k₁ h₁
      obtain ⟨hp₂, -, hz₂⟩ := hP k₂ h₂
      obtain ⟨hr₁, hn₁, he₁⟩ := hns k₁ hk₁' h₁
      obtain ⟨hr₂, hn₂, he₂⟩ := hns k₂ hk₂' h₂
      obtain ⟨-, hlo₁, hhi₁⟩ := hb (P k₁) hp₁ hz₁ (k₁ / P k₁) hr₁ hn₁
      -- both primes divide the common target `t ≤ z²`, hence they are equal
      have hPP : P k₁ = P k₂ := by
        refine prime_eq_of_large (t := P k₁ * b (P k₁) (k₁ / P k₁)) (z := z)
          (by omega) (by omega) hp₁ hp₂ hz₁ hz₂ (dvd_mul_right _ _) ?_
        rw [heq]; exact dvd_mul_right _ _
      rw [← hPP] at heq hn₂ hr₂ he₂
      have hpos : 0 < P k₁ := hp₁.pos
      have hbeq : b (P k₁) (k₁ / P k₁) = b (P k₁) (k₂ / P k₁) :=
        Nat.eq_of_mul_eq_mul_left hpos heq
      have := hbinj (P k₁) hp₁ hz₁ _ _ hr₁ hr₂ hn₁ hn₂ hbeq
      rw [he₁, he₂, this]

end Erdos710
