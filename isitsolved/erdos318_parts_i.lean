import FormalConjectures.ErdosProblems.«318»

/-!
# Erdős Problem 318 (i): a set of positive density without property `P₁`

The odd numbers together with `2` have density `1/2`, and since `2` is their only positive even
element they fail `P₁`: give `2` the sign `+1` and every odd number `-1`. A vanishing signed sum
would give `1/2 = ∑ 1/nᵢ` over odd `nᵢ`, and multiplying by `∏ nᵢ` would make `2` divide an odd
number.

Proof by Rotem Ashkenazi, written with Claude.
-/

open Set Real Filter Topology

namespace Erdos318

private lemma odd_prod_of_odd (T : Finset ℕ) (h : ∀ n ∈ T, Odd n) : Odd (∏ n ∈ T, n) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a T)).mul (ih fun n hn => h n (Finset.mem_insert_of_mem hn))

private lemma two_not_dvd_of_sum {T : Finset ℕ} (hT : ∀ n ∈ T, Odd n)
    (h : ∑ n ∈ T, (1 : ℝ) / n = 1 / 2) : False := by
  classical
  set P := ∏ n ∈ T, n
  have hT0 : ∀ n ∈ T, n ≠ 0 := fun n hn h0 => by have := hT n hn; rw [h0] at this; simp at this
  have key : ∑ n ∈ T, (P : ℝ) / n = ∑ n ∈ T, ((∏ m ∈ T.erase n, m : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hT0 n hn
    rw [div_eq_iff hn0, ← Nat.cast_mul, Finset.prod_erase_mul T (fun x => x) hn]
  have hP : (P : ℝ) / 2 = ((∑ n ∈ T, ∏ m ∈ T.erase n, m : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← key]
    simp_rw [div_eq_mul_one_div (P : ℝ)]
    rw [← Finset.mul_sum, h]
  rw [div_eq_iff (by norm_num)] at hP
  have : P = (∑ n ∈ T, ∏ m ∈ T.erase n, m) * 2 := by exact_mod_cast hP
  have hodd := odd_prod_of_odd T hT
  rw [← Nat.not_even_iff_odd] at hodd
  exact hodd ⟨_, this.trans (by ring)⟩

/-- The odd numbers together with `2`. -/
def A₀ : Set ℕ := {n | Odd n} ∪ {2}

theorem not_P₁_A₀ : ¬ P₁ A₀ := by
  classical
  intro hP
  obtain ⟨S, hSne, hSA, hsum⟩ := hP (fun n => if n = 2 then 1 else -1)
    (fun h => by
      have := congr_fun h ⟨1, Or.inl odd_one, by simp⟩
      simp at this; norm_num at this)
    (fun h => by
      have := congr_fun h ⟨2, Or.inr rfl, by simp⟩
      simp at this; norm_num at this)
    (by rintro _ ⟨n, rfl⟩; by_cases hn : n = 2 <;> simp [hn])
  have hpos : ∀ n ∈ S, n ≠ 0 := fun n hn => (hSA hn).2
  have hodd : ∀ n ∈ S, n ≠ 2 → Odd n := fun n hn h2 => by
    rcases (hSA hn).1 with h | h
    · exact h
    · exact absurd h h2
  by_cases h2S : 2 ∈ S
  · rw [← Finset.add_sum_erase S _ h2S, if_pos rfl] at hsum
    have hrest : ∑ n ∈ S.erase 2, (if n = 2 then (1 : ℝ) else -1) / n =
        -∑ n ∈ S.erase 2, (1 : ℝ) / n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_neg (Finset.ne_of_mem_erase hn)]; ring
    rw [hrest] at hsum
    exact two_not_dvd_of_sum (fun n hn => hodd n (Finset.mem_of_mem_erase hn)
      (Finset.ne_of_mem_erase hn)) (by push_cast at hsum; linarith)
  · have : ∑ n ∈ S, (if n = 2 then (1 : ℝ) else -1) / n < 0 := by
      refine Finset.sum_neg (fun n hn => ?_) hSne
      have hne : n ≠ 2 := fun h => h2S (h ▸ hn)
      rw [if_neg hne]
      have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hpos n hn)
      exact div_neg_of_neg_of_pos (by norm_num) this
    linarith

theorem hasDensity_A₀ : A₀.HasDensity (1 / 2) := by
  have he := Nat.hasDensity_even
  simp only [HasDensity, partialDensity, inter_univ, univ_inter] at he ⊢
  have hI : ∀ b : ℕ, (Iio b).ncard = b := fun b => by simp
  have hcount : ∀ b : ℕ, 3 ≤ b →
      ((A₀ ∩ Iio b).ncard : ℝ) = b - ({n : ℕ | Even n} ∩ Iio b).ncard + 1 := by
    intro b hb
    have h1 : A₀ ∩ Iio b = ({n : ℕ | Odd n} ∩ Iio b) ∪ {2} := by
      ext n; simp only [A₀, mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_Iio]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact Or.inl ⟨h, hn⟩
        · exact Or.inr h
      · rintro (⟨h, hn⟩ | h)
        · exact ⟨Or.inl h, hn⟩
        · subst h; exact ⟨Or.inr rfl, by omega⟩
    have h2 : ({n : ℕ | Odd n} ∩ Iio b).ncard + ({n : ℕ | Even n} ∩ Iio b).ncard = b := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Iio b) {n : ℕ | Even n} (finite_Iio b)
      rw [hI] at this
      have e1 : Iio b ∩ {n : ℕ | Even n} = {n : ℕ | Even n} ∩ Iio b := inter_comm _ _
      have e2 : Iio b \ {n : ℕ | Even n} = {n : ℕ | Odd n} ∩ Iio b := by
        ext n; simp [Nat.not_even_iff_odd, and_comm]
      rw [e1, e2] at this; omega
    have hdisj : Disjoint ({n : ℕ | Odd n} ∩ Iio b) {2} := by
      rw [disjoint_singleton_right]; rintro ⟨h, -⟩; exact (Nat.not_even_iff_odd.2 h) even_two
    rw [h1, ncard_union_eq hdisj ((finite_Iio b).inter_of_right _) (finite_singleton 2),
      ncard_singleton]
    push_cast
    have : (({n : ℕ | Odd n} ∩ Iio b).ncard : ℝ) + ({n : ℕ | Even n} ∩ Iio b).ncard = b := by
      exact_mod_cast h2
    linarith
  have hlim : Tendsto (fun b : ℕ => 1 - ((({n : ℕ | Even n} ∩ Iio b).ncard : ℝ) /
      ((Iio b).ncard : ℝ)) + 1 / (b : ℝ)) atTop (𝓝 (1 - 1 / 2 + 0)) :=
    (tendsto_const_nhds.sub he).add tendsto_one_div_atTop_nhds_zero_nat
  rw [show (1 : ℝ) - 1 / 2 + 0 = 1 / 2 by norm_num] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨3, fun b hb => ?_⟩)
  show _ = ((A₀ ∩ Iio b).ncard : ℝ) / ((Iio b).ncard : ℝ)
  rw [hI, hcount b hb]
  have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [add_div, sub_div, div_self this]

theorem solution : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A :=
  ⟨A₀, ⟨1 / 2, by norm_num, hasDensity_A₀⟩, not_P₁_A₀⟩

end Erdos318

