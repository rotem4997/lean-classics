import FormalConjectures.ErdosProblems.«151»

/-!
# Erdős Problem 151: two easy bounds on the clique transversal number

A vertex set `S` that contains no maximal clique with at least two vertices has a complement that
meets all of them, so `τ(G) ≤ n - |S|`. Independent sets and open neighbourhoods are such sets.

Proof by Rotem Ashkenazi, written with Claude.
-/

open SimpleGraph Finset

namespace Erdos151

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- If `S` contains no big maximal clique, then `τ(G) ≤ n - |S|`. -/
theorem le_sub_card {S : Finset (Fin n)} (hS : ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ S) :
    cliqueTransversalNumber G ≤ n - S.card := by
  classical
  have hT : G.IsCliqueTransversal (univ \ S) := by
    intro s hs
    by_contra h
    push Not at h
    exact hS s hs fun v hv => by simpa using h v hv
  have : (univ \ S).card = n - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  exact this ▸ Nat.sInf_le ⟨_, hT, rfl⟩

/-- An independent set contains no clique with two vertices. -/
theorem not_subset_of_indep {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ I := by
  intro s hs hsub
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by have := hs.2; omega : 1 < s.card)
  exact hI (hsub ha) (hsub hb) hab (hs.1.1 ha hb hab)

/-- The open neighbourhood of `v` contains no maximal clique: it could be extended by `v`. -/
theorem not_subset_of_nbhd [DecidableRel G.Adj] (v : Fin n) :
    ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ univ.filter (G.Adj v) := by
  intro s hs hsub
  have hadj : ∀ w ∈ s, G.Adj v w := fun w hw => by simpa using hsub hw
  have hcl : G.IsClique ((insert v s : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    exact hs.1.1.insert fun w hw _ => hadj w hw
  have := hs.1.2 hcl (subset_insert v s) (mem_insert_self v s)
  exact G.loopless.irrefl v (hadj v this)

theorem solution_cliqueFree_three (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G ≤ n - H n := by
  have hmem : H n ∈ {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
    apply Nat.sSup_mem ⟨0, fun G _ => ⟨∅, ⟨by simp, by simp⟩⟩⟩
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk ⊥ (by simp)
    rw [← hs.card_eq]; simpa using card_le_univ s
  obtain ⟨I, hI⟩ := hmem G hG
  rw [← hI.card_eq]
  exact le_sub_card G (not_subset_of_indep G hI.isIndepSet)

theorem solution_sqrt_bound : cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  classical
  obtain ⟨I, hI, hmax⟩ := exists_max_image (univ.powerset.filter
    (fun s : Finset (Fin n) => G.IsIndepSet (s : Set (Fin n)))) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset, subset_univ, true_and] at hI hmax
  have hτI := le_sub_card G (not_subset_of_indep G hI)
  by_cases hs : Nat.sqrt n ≤ I.card
  · omega
  push Not at hs
  -- every vertex outside `I` has a neighbour in `I`
  have hdom : ∀ w, w ∉ I → ∃ u ∈ I, G.Adj u w := by
    intro w hw
    by_contra! h
    have hind : G.IsIndepSet ((insert w I : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert]
      refine hI.insert fun u hu _ => ⟨fun h' => h u hu h'.symm, h u hu⟩
    have := hmax _ hind
    rw [card_insert_of_notMem hw] at this
    omega
  obtain ⟨u, hu, hdeg⟩ : ∃ u ∈ I, Nat.sqrt n ≤ (univ.filter (G.Adj u)).card := by
    by_contra! h
    have hcov : univ \ I ⊆ I.biUnion (fun u => univ.filter (G.Adj u)) := by
      intro w hw
      obtain ⟨u, hu, huw⟩ := hdom w (by simpa using hw)
      exact mem_biUnion.2 ⟨u, hu, by simpa using huw⟩
    have h1 := (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ u ∈ I, (univ.filter (G.Adj u)).card ≤ ∑ _u ∈ I, (Nat.sqrt n - 1) :=
      sum_le_sum fun u hu => by have := h u hu; omega
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ I), card_univ,
      Fintype.card_fin] at *
    have h3 := Nat.sqrt_le n
    have h4 : I.card * (Nat.sqrt n - 1) ≤ (Nat.sqrt n - 1) * (Nat.sqrt n - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : (Nat.sqrt n - 1) * (Nat.sqrt n - 1) + (Nat.sqrt n - 1) < Nat.sqrt n * Nat.sqrt n := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h0 | h0
      · omega
      · obtain ⟨t, ht⟩ : ∃ t, Nat.sqrt n = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        rw [ht]; simp only [Nat.add_sub_cancel]; nlinarith
    have : n - I.card ≤ I.card * (Nat.sqrt n - 1) := h1.trans h2
    omega
  have := le_sub_card G (not_subset_of_nbhd G u)
  omega

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G ≤ n - H n :=
  solution_cliqueFree_three G hG

end Erdos151
