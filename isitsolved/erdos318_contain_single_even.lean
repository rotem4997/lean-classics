import FormalConjectures.ErdosProblems.«318»

/-!
# Erdős Problem 318: a set with exactly one positive even element fails `P₁`

Give the even element `e` the sign `+1` and every other element `-1`. A signed sum without `e` is
negative. A signed sum with `e` vanishing would give `1/e = ∑ 1/nᵢ` over odd `nᵢ`; multiplying by the
odd product `∏ nᵢ` makes the right side an integer, so `e` would divide an odd number.

Proof by Rotem Ashkenazi, written with Claude.
-/

open Finset

namespace Erdos318

private lemma odd_prod_of_odd (T : Finset ℕ) (h : ∀ n ∈ T, Odd n) : Odd (∏ n ∈ T, n) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a T)).mul (ih fun n hn => h n (mem_insert_of_mem hn))

/-- If `1/e = ∑_{n ∈ T} 1/n` with all `n ∈ T` positive, then `e ∣ ∏_{n ∈ T} n`. -/
private lemma dvd_prod_of_eq {e : ℕ} (he : e ≠ 0) (T : Finset ℕ) (hT : ∀ n ∈ T, n ≠ 0)
    (h : ∑ n ∈ T, (1 : ℝ) / n = 1 / e) : e ∣ ∏ n ∈ T, n := by
  classical
  set P := ∏ n ∈ T, n
  have key : ∑ n ∈ T, (P : ℝ) / n = ∑ n ∈ T, ((∏ m ∈ T.erase n, m : ℕ) : ℝ) := by
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hT n hn
    rw [div_eq_iff hn0, ← Nat.cast_mul, prod_erase_mul T (fun x => x) hn]
  have hP : (P : ℝ) / e = ((∑ n ∈ T, ∏ m ∈ T.erase n, m : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← key]
    simp_rw [div_eq_mul_one_div (P : ℝ)]
    rw [← mul_sum, h]
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
  rw [div_eq_iff he'] at hP
  exact ⟨_, by exact_mod_cast (hP.trans (mul_comm _ _))⟩

theorem not_P₁ {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A := by
  classical
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hA'
  have heA : e ∈ A \ {0} ∧ Even e := (he ▸ Set.mem_singleton e :)
  have huniq : ∀ n ∈ A \ {0}, Even n → n = e := fun n hn hev => by
    have : n ∈ ({e} : Set ℕ) := he ▸ (⟨hn, hev⟩ : n ∈ {n | n ∈ A \ {0} ∧ Even n})
    exact this
  have he0 : e ≠ 0 := heA.1.2
  obtain ⟨m, hm⟩ := (hA.sdiff (Set.toFinite ({0, e} : Set ℕ))).nonempty
  have hmA : m ∈ A := hm.1
  have hm0 : m ≠ 0 := fun h => hm.2 (by simp [h])
  have hme : m ≠ e := fun h => hm.2 (by simp [h])
  intro hP
  obtain ⟨S, hSne, hSA, hsum⟩ := hP (fun n => if n = e then 1 else -1)
    (fun h => by
      have := congr_fun h ⟨m, hmA, hm0⟩
      simp [hme] at this; norm_num at this)
    (fun h => by
      have := congr_fun h ⟨e, heA.1⟩
      simp at this; norm_num at this)
    (by rintro _ ⟨n, rfl⟩; by_cases hn : n = e <;> simp [hn])
  have hpos : ∀ n ∈ S, n ≠ 0 := fun n hn => (hSA hn).2
  by_cases heS : e ∈ S
  · rw [← add_sum_erase S _ heS, if_pos rfl] at hsum
    set T := S.erase e
    have hT : ∀ n ∈ T, n ≠ 0 := fun n hn => hpos n (mem_of_mem_erase hn)
    have hodd : ∀ n ∈ T, Odd n := fun n hn => by
      have hne := ne_of_mem_erase hn
      have hnA := hSA (mem_of_mem_erase hn)
      exact Nat.not_even_iff_odd.1 fun hev => hne (huniq n hnA hev)
    have hrest : ∑ n ∈ T, (if n = e then (1 : ℝ) else -1) / n = -∑ n ∈ T, (1 : ℝ) / n := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun n hn => ?_
      rw [if_neg (ne_of_mem_erase hn)]; ring
    rw [hrest] at hsum
    have h1 : ∑ n ∈ T, (1 : ℝ) / n = 1 / e := by linarith
    have hdvd := dvd_prod_of_eq he0 T hT h1
    have hodd' := odd_prod_of_odd T hodd
    obtain ⟨k, hk⟩ := hdvd
    exact Nat.not_even_iff_odd.2 hodd' (by rw [hk]; exact heA.2.mul_right k)
  · have : ∑ n ∈ S, (if n = e then (1 : ℝ) else -1) / n < 0 := by
      refine sum_neg (fun n hn => ?_) hSne
      have hne : n ≠ e := fun h => heS (h ▸ hn)
      rw [if_neg hne]
      have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hpos n hn)
      exact div_neg_of_neg_of_pos (by norm_num) this
    linarith

theorem solution {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A :=
  not_P₁ hA hA'

end Erdos318

