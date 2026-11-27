import Mathlib

/-!
# The Mirsky–Newman theorem (no exact covering system with distinct moduli)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Finset PowerSeries

namespace MirskyNewman

/-- The power series `∑_{n ∣ m} Xᵐ = 1 / (1 - Xⁿ)`. -/
noncomputable def geom (n : ℕ) : ℂ⟦X⟧ := PowerSeries.mk fun m => if n ∣ m then 1 else 0

lemma one_sub_X_pow_mul_geom {n : ℕ} (hn : 1 ≤ n) : (1 - X ^ n) * geom n = 1 := by
  ext m
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', geom, coeff_mk, coeff_one]
  by_cases hm : m = 0
  · subst hm; simp [show ¬ n ≤ 0 by omega]
  · by_cases hnm : n ≤ m
    · have e : m = (m - n) + n := by omega
      have hiff : n ∣ m ↔ n ∣ m - n := by
        conv_lhs => rw [e]
        exact Nat.dvd_add_self_right
      simp only [hnm, if_true, hm, if_false, hiff]
      split_ifs <;> simp
    · have hnd : ¬ n ∣ m := fun h => hnm (Nat.le_of_dvd (by omega) h)
      simp [hnm, hm, hnd]

/-- The generating-function identity of a disjoint covering system:
`∑ᵢ X^{aᵢ} / (1 - X^{nᵢ}) = 1 / (1 - X)`. -/
lemma sum_eq_geom_one {ι : Type*} [Fintype ι] (n a : ι → ℕ) (ha : ∀ i, a i < n i)
    (hcov : ∀ m : ℕ, ∃! i, m % n i = a i) : ∑ i, X ^ a i * geom (n i) = geom 1 := by
  classical
  ext m
  simp only [map_sum, coeff_X_pow_mul', geom, coeff_mk, one_dvd, if_true]
  have hterm : ∀ i, (if a i ≤ m then (if n i ∣ m - a i then (1 : ℂ) else 0) else 0) =
      if m % n i = a i then 1 else 0 := by
    intro i
    have hai := ha i
    by_cases h1 : a i ≤ m
    · have hiff : n i ∣ m - a i ↔ m % n i = a i := by
        constructor
        · intro hd
          obtain ⟨t, ht⟩ := hd
          rw [show m = a i + n i * t by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hai]
        · intro hmod
          refine ⟨m / n i, ?_⟩
          have := Nat.div_add_mod m (n i)
          omega
      simp only [h1, if_true, hiff]
    · have : m % n i ≠ a i := fun h => h1 (h ▸ Nat.mod_le m (n i))
      simp [h1, this]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_boole]
  obtain ⟨i, hi, huniq⟩ := hcov m
  have : (univ.filter fun j => m % n j = a j) = {i} := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => huniq j h, fun h => h ▸ hi⟩
  simp [this]

/-- **The Mirsky–Newman theorem** (Davenport–Mirsky–Newman–Radó). A disjoint covering system
`x ≡ aᵢ (mod nᵢ)` with at least two congruences cannot have pairwise distinct moduli: the largest
modulus occurs at least twice. -/
theorem not_injective {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n a : ι → ℕ)
    (ha : ∀ i, a i < n i) (hcov : ∀ m : ℕ, ∃! i, m % n i = a i) : ¬ Function.Injective n := by
  classical
  intro hinj
  have hι0 : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image univ n univ_nonempty
  set N := n i₀ with hN
  have hn1 : ∀ i, 1 ≤ n i := fun i => by have := ha i; omega
  have hlt : ∀ j, j ≠ i₀ → n j < N := fun j hj =>
    lt_of_le_of_ne (hmax j (mem_univ _)) (fun h => hj (hinj h))
  have hN2 : 2 ≤ N := by
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ := by
      by_contra h
      push Not at h
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
      omega
    have := hlt j hj
    have := hn1 j
    omega
  -- the polynomial identity `(1 - X) ∑ᵢ X^{aᵢ} ∏_{j ≠ i} (1 - X^{nⱼ}) = ∏ⱼ (1 - X^{nⱼ})`
  let Q : ι → Polynomial ℂ := fun i => ∏ j ∈ univ.erase i, (1 - Polynomial.X ^ n j)
  let P : Polynomial ℂ := ∏ j, (1 - Polynomial.X ^ n j)
  have hpoly : (1 - Polynomial.X) * ∑ i, Polynomial.X ^ a i * Q i = P := by
    apply Polynomial.coe_injective
    have hφ := fun p : Polynomial ℂ => (Polynomial.coeToPowerSeries.ringHom_apply (φ := p)).symm
    rw [hφ, hφ]
    simp only [map_mul, map_sum, map_prod, map_sub, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Q, P]
    have hQ : ∀ i, (∏ j ∈ univ.erase i, (1 - X ^ n j) : ℂ⟦X⟧) =
        geom (n i) * ∏ j, (1 - X ^ n j) := by
      intro i
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← mul_assoc, mul_comm (geom (n i)),
        one_sub_X_pow_mul_geom (hn1 i), one_mul]
    simp_rw [hQ, ← mul_assoc, ← Finset.sum_mul, Finset.sum_congr rfl fun i _ =>
      (mul_comm (X ^ a i) (geom (n i)))]
    rw [show ∑ i, geom (n i) * (X : ℂ⟦X⟧) ^ a i = ∑ i, X ^ a i * geom (n i) from
      Finset.sum_congr rfl fun i _ => mul_comm _ _, sum_eq_geom_one n a ha hcov, ← mul_assoc,
      show (1 : ℂ⟦X⟧) - X = 1 - X ^ 1 by rw [pow_one], one_sub_X_pow_mul_geom le_rfl, one_mul]
  -- evaluate at a primitive `N`-th root of unity
  have hζ := Complex.isPrimitiveRoot_exp N (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hev := congrArg (Polynomial.eval ζ) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Q, P] at hev
  rw [Finset.prod_eq_zero (mem_univ i₀) (by rw [hζ.pow_eq_one, sub_self])] at hev
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨fun h => hi h.symm, mem_univ i₀⟩)
        (by rw [hζ.pow_eq_one, sub_self]), mul_zero])
    (by simp)] at hev
  -- but every factor of the surviving term is nonzero
  have hζ1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hζ.pow_ne_one_of_pos_of_lt one_ne_zero (by omega : 1 < N)
    rw [pow_one] at this; exact this h.symm)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hprod : ∏ j ∈ univ.erase i₀, (1 - ζ ^ n j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj' := (mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h => hζ.pow_ne_one_of_pos_of_lt (by have := hn1 j; omega)
      (hlt j hj') h.symm)
  exact mul_ne_zero hζ1 (mul_ne_zero (pow_ne_zero _ hζ0) hprod) hev

end MirskyNewman
