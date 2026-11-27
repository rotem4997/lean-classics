import FormalConjectures.Wikipedia.AlonSaksSeymourConjecture

/-!
# The Graham–Pollak theorem

The edges of the complete graph `K_n` cannot be partitioned into fewer than `n - 1` complete
bipartite graphs, and `n - 1` suffice:

  `bp(K_n) = n - 1`  (Graham and Pollak, 1971).

## Proof

* **Upper bound.** For each `i < n - 1`, take the star joining vertex `i` to every later vertex.
* **Lower bound** (Tverberg, 1982). Put a real variable `x u` on each vertex. For a partition into
  bicliques `(Aᵢ, Bᵢ)`, every edge `uv` lies in exactly one of them, so
  `2 ∑ᵢ (∑_{Aᵢ} x)(∑_{Bᵢ} x) = (∑ x)² - ∑ x²`.
  If there were fewer than `n - 1` bicliques, the `k + 1 < n` linear conditions `∑ x = 0` and
  `∑_{Aᵢ} x = 0` would have a nonzero solution `x`. For it the identity gives `∑ x² = 0`, so
  `x = 0`, a contradiction.

The main theorem `GrahamPollak.bicliquePartitionNumber_completeGraph` has exactly the type of
`alon_saks_seymour_conjecture.variants.graham_pollak` in Google DeepMind's formal-conjectures
repository (`FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean`).

## References

* R. L. Graham and H. O. Pollak, *On the addressing problem for loop switching*,
  Bell System Tech. J. 50 (1971), 2495–2519.
* H. Tverberg, *On the decomposition of `K_n` into complete bipartite graphs*,
  J. Graph Theory 6 (1982), 493–494.
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, chapter on three famous theorems on
  finite sets.
-/

open SimpleGraph Finset AlonSaksSeymourConjecture

namespace GrahamPollak

variable {n k : ℕ} {A B : Fin k → Finset (Fin n)}

/-- The ordered pairs covered by the `i`-th biclique. -/
def P (A B : Fin k → Finset (Fin n)) (i : Fin k) : Finset (Fin n × Fin n) :=
  A i ×ˢ B i ∪ B i ×ˢ A i

lemma mem_P {i : Fin k} {p : Fin n × Fin n} : p ∈ P A B i ↔ InBiclique (A i) (B i) p.1 p.2 := by
  simp [P, InBiclique, mem_product]

lemma biUnion_P (h : IsBicliquePartition (completeGraph (Fin n)) k A B) :
    univ.biUnion (P A B) = (univ : Finset (Fin n)).offDiag := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, mem_P, mem_offDiag, ne_eq]
  rw [← h.adj_iff]
  simp

lemma pairwiseDisjoint_P (h : IsBicliquePartition (completeGraph (Fin n)) k A B) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (P A B) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hi hj
  exact hij (h.unique p.1 p.2 i j (mem_P.mp hi) (mem_P.mp hj))

lemma sum_P (h : IsBicliquePartition (completeGraph (Fin n)) k A B) (x : Fin n → ℝ) (i : Fin k) :
    ∑ p ∈ P A B i, x p.1 * x p.2 = 2 * ((∑ u ∈ A i, x u) * (∑ v ∈ B i, x v)) := by
  have hd : Disjoint (A i ×ˢ B i) (B i ×ˢ A i) :=
    Finset.disjoint_product.mpr (Or.inl (h.disjoint i))
  rw [P, sum_union hd, sum_product, sum_product, sum_mul_sum, sum_comm (s := B i), two_mul]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_comm _ _

lemma sum_offDiag (x : Fin n → ℝ) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 * x p.2 = (∑ u, x u) ^ 2 - ∑ u, x u ^ 2 := by
  have h1 : (∑ u, x u) ^ 2 = ∑ p ∈ (univ : Finset (Fin n)) ×ˢ univ, x p.1 * x p.2 := by
    rw [sq, sum_mul_sum, sum_product]
  have h2 : ∑ p ∈ (univ : Finset (Fin n)).diag, x p.1 * x p.2 = ∑ u, x u ^ 2 := by
    rw [diag, sum_map]
    simp [sq]
  rw [h1, ← h2, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  ring

/-- Tverberg's identity. -/
lemma key_identity (h : IsBicliquePartition (completeGraph (Fin n)) k A B) (x : Fin n → ℝ) :
    2 * ∑ i, (∑ u ∈ A i, x u) * (∑ v ∈ B i, x v) = (∑ u, x u) ^ 2 - ∑ u, x u ^ 2 := by
  rw [← sum_offDiag, ← biUnion_P h, sum_biUnion (pairwiseDisjoint_P h), mul_sum]
  exact sum_congr rfl fun i _ => (sum_P h x i).symm

/-- **Graham–Pollak lower bound** (Tverberg's proof): a biclique partition of `K_n` has at
least `n - 1` parts. -/
theorem le_of_isBicliquePartition (h : IsBicliquePartition (completeGraph (Fin n)) k A B) :
    n - 1 ≤ k := by
  by_contra hlt
  -- the `k + 1` linear functionals `x ↦ ∑ x` and `x ↦ ∑_{A i} x`
  let T : Fin (k + 1) → Finset (Fin n) := Fin.cons univ A
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    LinearMap.pi fun j => ∑ u ∈ T j, LinearMap.proj u
  have hL : ∀ x j, L x j = ∑ u ∈ T j, x u := by
    intro x j; simp [L]
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fin_fun]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hx
  have hsum : ∑ u, x u = 0 := by simpa [hL, T] using congrFun hx 0
  have hA : ∀ i, ∑ u ∈ A i, x u = 0 := fun i => by simpa [hL, T] using congrFun hx i.succ
  have hsq : ∑ u, x u ^ 2 = 0 := by
    have := key_identity h x
    simp only [hA, zero_mul, sum_const_zero, mul_zero, hsum] at this
    linarith
  apply hx0
  funext u
  have := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (x u))).mp hsq u (mem_univ u)
  simpa using this

/-- The star partition of `K_n` into `n - 1` bicliques: the `i`-th star joins vertex `i`
to all later vertices. -/
theorem isBicliquePartition_stars (n : ℕ) :
    IsBicliquePartition (completeGraph (Fin n)) (n - 1)
      (fun i => {⟨i, by omega⟩}) (fun i => univ.filter fun v : Fin n => (i : ℕ) < v) where
  disjoint i := by simp
  adj_iff u v := by
    simp only [completeGraph, top_adj, ne_eq, InBiclique, mem_singleton, mem_filter, mem_univ,
      true_and, Fin.ext_iff]
    constructor
    · intro huv
      rcases Nat.lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨u, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨v, by omega⟩, Or.inr ⟨h, rfl⟩⟩
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  unique u v i j := by
    simp only [InBiclique, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff]
    intro hi hj
    omega

/-- **The Graham–Pollak theorem.** -/
theorem bicliquePartitionNumber_completeGraph (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, _, isBicliquePartition_stars n⟩
  · exact le_csInf ⟨_, _, _, isBicliquePartition_stars n⟩ fun k ⟨_, _, h⟩ =>
      le_of_isBicliquePartition h



end GrahamPollak

namespace AlonSaksSeymourConjecture

/-- Submission for isitsolved.com (proof by Rotem Ashkenazi, written with Claude). -/
theorem solution : type_of% @AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak := @GrahamPollak.bicliquePartitionNumber_completeGraph

end AlonSaksSeymourConjecture
