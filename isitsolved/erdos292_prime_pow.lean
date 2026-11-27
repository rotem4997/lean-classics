import FormalConjectures.ErdosProblems.«292»

/-!
# Erdős Problem 292: three closure properties of `A`

Proof by Rotem Ashkenazi, written with Claude.
-/

namespace Erdos292

open Finset

/-- Straus: `A` is closed under multiplication. Replace the term `1/m` of a representation
of `1` by `1/m` times a representation of `1` ending in `n`. -/
theorem mul_mem {m n : ℕ} (hm : m ∈ A) (hn : n ∈ A) : m * n ∈ A := by
  obtain ⟨S, hS, hmS, hsumS⟩ := hm
  obtain ⟨T, hT, hnT, hsumT⟩ := hn
  have hm1 : 1 ≤ m := (mem_Icc.1 (hS hmS)).1
  have hn1 : 1 ≤ n := (mem_Icc.1 (hT hnT)).1
  have hinj : Set.InjOn (fun t => m * t) (T : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  have hdisj : Disjoint (S.erase m) (T.image (fun t => m * t)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx'
    have h1 := (mem_Icc.1 (hS (mem_of_mem_erase hx))).2
    have h2 := (mem_Icc.1 (hT ht)).1
    have h3 := ne_of_mem_erase hx
    have : m ≤ m * t := Nat.le_mul_of_pos_right m h2
    omega
  refine ⟨S.erase m ∪ T.image (fun t => m * t), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := mem_Icc.1 (hS (mem_of_mem_erase hx))
      exact mem_Icc.2 ⟨this.1, this.2.trans (Nat.le_mul_of_pos_right m hn1)⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (hT ht)
      exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
        Nat.mul_le_mul_left m this.2⟩
  · exact mem_union_right _ (mem_image_of_mem _ hnT)
  · rw [sum_union hdisj, sum_image hinj]
    have e1 : ∑ x ∈ S.erase m, (1 : ℚ) / x = 1 - 1 / m := by
      have := add_sum_erase S (fun x : ℕ => (1 : ℚ) / x) hmS
      rw [hsumS] at this; linarith
    have e2 : ∑ x ∈ T, (1 : ℚ) / ↑(m * x) = (1 / m) * ∑ x ∈ T, (1 : ℚ) / x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      push_cast; rw [one_div_mul_one_div]
    rw [e1, e2, hsumT]; ring

/-- van Doorn: if `n ∈ A` and `n > 1` then `2n ∈ A`, using `1 = 1/2 + ∑ 1/(2mᵢ)`. -/
theorem two_mul_mem {n : ℕ} (hn : n ∈ A) (hn1 : 1 < n) : 2 * n ∈ A := by
  obtain ⟨S, hS, hnS, hsum⟩ := hn
  have hpos : ∀ x ∈ S, 1 ≤ x := fun x hx => (mem_Icc.1 (hS hx)).1
  have h1S : 1 ∉ S := by
    intro h1
    have hne : n ≠ 1 := by omega
    have hsub : ({1, n} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
      (f := fun x : ℕ => (1 : ℚ) / x)
    rw [sum_pair (Ne.symm hne), hsum] at this
    have hn0 : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℚ) < 1 / n := by positivity
    push_cast at *; linarith
  have hinj : Set.InjOn (fun t => 2 * t) (S : Set ℕ) := fun a _ b _ h => by simpa using h
  have h2 : 2 ∉ S.image (fun t => 2 * t) := by
    intro h; obtain ⟨t, ht, h⟩ := mem_image.1 h
    have : t = 1 := by omega
    exact h1S (this ▸ ht)
  refine ⟨insert 2 (S.image (fun t => 2 * t)), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_Icc.2 ⟨by norm_num, by omega⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (hS ht); exact mem_Icc.2 ⟨by omega, by omega⟩
  · exact mem_insert_of_mem (mem_image_of_mem _ hnS)
  · rw [sum_insert h2, sum_image hinj]
    have : ∑ x ∈ S, (1 : ℚ) / ↑(2 * x) = (1 / 2) * ∑ x ∈ S, (1 : ℚ) / x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      push_cast; rw [one_div_mul_one_div]
    rw [this, hsum]; norm_num

/-- Valuation bound: a finite sum of positive rationals, each with `p`-adic valuation `> v`, has
valuation `> v`. -/
theorem lt_padicValRat_sum {p : ℕ} [Fact p.Prime] {v : ℤ} (T : Finset ℕ) (hT : T.Nonempty)
    (hpos : ∀ m ∈ T, 1 ≤ m) (hv : ∀ m ∈ T, v < padicValRat p (1 / (m : ℚ))) :
    v < padicValRat p (∑ m ∈ T, (1 : ℚ) / m) := by
  induction hT using Nonempty.cons_induction with
  | singleton k => simpa using hv k (by simp)
  | cons a s ha hs ih =>
    rw [cons_eq_insert, sum_insert ha]
    have hpa : (0 : ℚ) < 1 / a := by
      have : (1 : ℚ) ≤ a := by exact_mod_cast hpos a (by simp)
      positivity
    have hps : (0 : ℚ) < ∑ m ∈ s, (1 : ℚ) / m := by
      refine sum_pos (fun m hm => ?_) hs
      have : (1 : ℚ) ≤ m := by exact_mod_cast hpos m (by simp [hm])
      positivity
    refine lt_of_lt_of_le (lt_min (hv a (by simp)) ?_)
      (padicValRat.min_le_padicValRat_add (by positivity))
    exact ih (fun m hm => hpos m (by simp [hm])) (fun m hm => hv m (by simp [hm]))

/-- `A` contains no prime power: the term `1/pᵏ` has strictly smaller `p`-adic valuation than
every other term, so the sum cannot be `1`. -/
theorem not_isPrimePow_of_mem {n : ℕ} (hn : n ∈ A) : ¬ IsPrimePow n := by
  rintro ⟨p, k, hp, hk, rfl⟩
  have hp' := hp.nat_prime
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨S, hS, hnS, hsum⟩ := hn
  have hval : ∀ m : ℕ, m ≠ 0 → padicValRat p (1 / (m : ℚ)) = -(padicValNat p m : ℤ) := by
    intro m hm
    rw [one_div, padicValRat.inv, ← padicValRat_of_nat]
  have hn0 : p ^ k ≠ 0 := pow_ne_zero _ hp'.ne_zero
  have hvn : padicValRat p (1 / ((p ^ k : ℕ) : ℚ)) = -k := by
    rw [hval _ hn0, padicValNat.prime_pow]
  rw [← add_sum_erase S _ hnS] at hsum
  by_cases hT : (S.erase (p ^ k)).Nonempty
  · have hlt : -(k : ℤ) < padicValRat p (∑ m ∈ S.erase (p ^ k), (1 : ℚ) / m) := by
      refine lt_padicValRat_sum _ hT (fun m hm => (mem_Icc.1 (hS (mem_of_mem_erase hm))).1)
        (fun m hm => ?_)
      have hm1 := mem_Icc.1 (hS (mem_of_mem_erase hm))
      have hmne := ne_of_mem_erase hm
      rw [hval m (by omega), neg_lt_neg_iff, Nat.cast_lt]
      by_contra hle
      push Not at hle
      have hdvd : p ^ k ∣ m := (pow_dvd_pow p hle).trans pow_padicValNat_dvd
      exact hmne (le_antisymm hm1.2 (Nat.le_of_dvd (by omega) hdvd))
    have hne0 : (1 : ℚ) / ((p ^ k : ℕ) : ℚ) ≠ 0 := by positivity
    have hsum0 : ∑ m ∈ S.erase (p ^ k), (1 : ℚ) / m ≠ 0 := by
      refine (sum_pos (fun m hm => ?_) hT).ne'
      have : (1 : ℚ) ≤ m := by exact_mod_cast (mem_Icc.1 (hS (mem_of_mem_erase hm))).1
      positivity
    have := padicValRat.add_eq_of_lt (p := p) (by rw [hsum]; norm_num) hne0 hsum0 (by rw [hvn]; exact hlt)
    rw [hsum, hvn, padicValRat.one] at this
    omega
  · rw [not_nonempty_iff_eq_empty] at hT
    rw [hT, sum_empty, add_zero] at hsum
    have : ((p ^ k : ℕ) : ℚ) = 1 := by
      field_simp at hsum; exact_mod_cast hsum.symm
    have : p ^ k = 1 := by exact_mod_cast this
    exact (Nat.one_lt_pow (by omega) hp'.one_lt).ne' this

theorem solution : ∀ n ∈ A, ¬ IsPrimePow n := fun _ hn => not_isPrimePow_of_mem hn

end Erdos292
