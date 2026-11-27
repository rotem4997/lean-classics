import Mathlib

/-!
# Wolstenholme's theorem

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Finset

namespace Wolstenholme

/-- Sums over `range p` of a function of `k : ZMod p` are sums over `ZMod p`. -/
lemma sum_range_eq_sum_zmod {p : ℕ} [NeZero p] {R : Type*} [AddCommMonoid R] (g : ZMod p → R) :
    ∑ k ∈ range p, g k = ∑ x : ZMod p, g x := by
  refine Finset.sum_nbij (fun k => (k : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k hk l hl h
    have hk' := mem_range.mp hk
    have hl' := mem_range.mp hl
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hl'] at this
    exact this
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- `C(p - 1, j) ≡ (-1)ʲ (mod p)` for `j < p`. -/
lemma choose_pred_cast {p : ℕ} (hp : p.Prime) :
    ∀ j < p, ((p - 1).choose j : ZMod p) = (-1) ^ j := by
  have := Fact.mk hp
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have h := Nat.choose_succ_right_eq (p - 1) j
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hcast
    rw [Nat.cast_sub (by omega), ih (by omega)] at hcast
    have hj1 : ((j : ZMod p) + 1) ≠ 0 := by
      have : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      exact_mod_cast this
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]; ring
    rw [hp1] at hcast
    apply mul_right_cancel₀ hj1
    rw [hcast]
    ring

/-- **Wolstenholme's theorem** (1862): for every prime `p ≥ 5`,
`C(2p - 1, p - 1) ≡ 1 (mod p³)`. -/
theorem choose_modEq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have := Fact.mk hp
  -- `C(p, k) = p mₖ` with `mₖ k = C(p - 1, k - 1)`
  set m : ℕ → ℕ := fun k => p.choose k / p with hm
  have hmk : ∀ k, 1 ≤ k → k < p → p.choose k = p * m k ∧ m k * k = (p - 1).choose (k - 1) := by
    intro k hk1 hkp
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
    have hpm : p.choose k = p * m k := (Nat.mul_div_cancel' hdvd).symm
    refine ⟨hpm, ?_⟩
    have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hk1, hpm] at h
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [h]; ring
  -- `p ∣ ∑ mₖ²`, since `mₖ² ≡ k⁻² = k^(p-3)` and `∑ₓ x^(p-3) = 0` in `ZMod p`
  have hsum : p ∣ ∑ i ∈ range (p - 1), m (i + 1) ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hterm : ∀ i ∈ range (p - 1), ((m (i + 1) : ℕ) : ZMod p) ^ 2 = ((i + 1 : ℕ) : ZMod p) ^ (p - 3) := by
      intro i hi
      have hi' := mem_range.mp hi
      obtain ⟨-, h2⟩ := hmk (i + 1) (by omega) (by omega)
      have hc := congrArg (fun n : ℕ => (n : ZMod p)) h2
      push_cast at hc
      rw [choose_pred_cast hp i (by omega)] at hc
      have hk0 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      have hferm : ((i + 1 : ℕ) : ZMod p) ^ 2 * ((i + 1 : ℕ) : ZMod p) ^ (p - 3) = 1 := by
        rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hk0]
      have hsq : ((m (i + 1) : ℕ) : ZMod p) ^ 2 * ((i + 1 : ℕ) : ZMod p) ^ 2 = 1 := by
        push_cast at hk0 hferm ⊢
        rw [← mul_pow, hc, ← pow_mul, mul_comm, pow_mul]; simp
      calc ((m (i + 1) : ℕ) : ZMod p) ^ 2
          = ((m (i + 1) : ℕ) : ZMod p) ^ 2 *
              (((i + 1 : ℕ) : ZMod p) ^ 2 * ((i + 1 : ℕ) : ZMod p) ^ (p - 3)) := by
            rw [hferm, mul_one]
        _ = ((i + 1 : ℕ) : ZMod p) ^ (p - 3) := by rw [← mul_assoc, hsq, one_mul]
    rw [Finset.sum_congr rfl (by simpa using hterm)]
    have hshift : ∑ i ∈ range (p - 1), ((i : ZMod p) + 1) ^ (p - 3) =
        ∑ k ∈ range p, (k : ZMod p) ^ (p - 3) := by
      have h := Finset.sum_range_succ' (fun k : ℕ => (k : ZMod p) ^ (p - 3)) (p - 1)
      simp only [Nat.sub_add_cancel hp.one_le] at h
      rw [h]
      simp [show p - 3 ≠ 0 by omega]
    rw [hshift, sum_range_eq_sum_zmod (fun x : ZMod p => x ^ (p - 3))]
    exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (p - 3) (by rw [ZMod.card]; omega)
  -- `C(2p, p) = ∑ C(p, i)² ≡ 2 (mod p³)`
  have hcentral : (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, show p = p - 1 + 1 by omega, sum_range_succ']
    rw [show p - 1 + 1 = p by omega]
    simp only [Nat.choose_self, Nat.choose_zero_right]
    have hrw : ∑ i ∈ range (p - 1), p.choose (i + 1) ^ 2 = p ^ 2 * ∑ i ∈ range (p - 1), m (i + 1) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [(hmk (i + 1) (by omega) (by have := mem_range.mp hi; omega)).1]
      ring
    rw [hrw]
    obtain ⟨c, hc⟩ := hsum
    rw [hc]
    refine Nat.ModEq.symm (Nat.modEq_iff_dvd' (by omega) |>.mpr ⟨c, by ring_nf; omega⟩)
  -- `C(2p, p) = 2 C(2p - 1, p - 1)`
  have hhalf : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    have h1 : (2 * p).choose p = (2 * p - 1).choose (p - 1) + (2 * p - 1).choose p := by
      rw [show 2 * p = 2 * p - 1 + 1 by omega, show p = p - 1 + 1 by omega, Nat.choose_succ_succ]
      congr 2
    rw [h1, Nat.choose_symm_of_eq_add (show 2 * p - 1 = (p - 1) + p by omega)]
    ring
  rw [hhalf] at hcentral
  refine Nat.ModEq.cancel_left_of_coprime (c := 2) ?_ (by simpa using hcentral)
  rw [Nat.gcd_comm, Nat.Coprime.gcd_eq_one]
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))

end Wolstenholme
