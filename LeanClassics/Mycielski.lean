import Mathlib

/-!
# Mycielski's theorem

**Mycielski's theorem** (1955): there are triangle-free graphs of every chromatic number.

The **Mycielskian** `μ(G)` has a copy of `G`, a shadow `v'` of each vertex `v` (adjacent to the
neighbours of `v`), and an apex `w` adjacent to all shadows.

* `cliqueFree_three`: if `G` is triangle-free, so is `μ(G)`.
* `colorable_succ_iff`: `μ(G)` is `(k + 1)`-colourable iff `G` is `k`-colourable. For the hard
  direction, recolour each vertex that has the apex colour with the colour of its shadow.
* `chromaticNumber_mycielskian`: `χ(μ(G)) = χ(G) + 1` for finite `G`.
* `exists_cliqueFree_three_chromaticNumber_eq`: for every `n` there is a finite triangle-free graph
  with chromatic number exactly `n`.

Reference: J. Mycielski, *Sur le coloriage des graphs*, Colloq. Math. 3 (1955), 161–162.
-/

open Finset

namespace Mycielski

variable {V : Type*} (G : SimpleGraph V)

/-- Adjacency in the Mycielskian `μ(G)` on `Option (V ⊕ V)`: `some (inl v)` is the original vertex
`v`, `some (inr v)` its shadow `v'`, and `none` the apex `w`. -/
def Adj : Option (V ⊕ V) → Option (V ⊕ V) → Prop
  | some (.inl a), some (.inl b) => G.Adj a b
  | some (.inl a), some (.inr b) => G.Adj a b
  | some (.inr a), some (.inl b) => G.Adj a b
  | some (.inr _), none => True
  | none, some (.inr _) => True
  | _, _ => False

/-- The **Mycielskian** `μ(G)`. -/
def mycielskian : SimpleGraph (Option (V ⊕ V)) where
  Adj := Adj G
  symm := ⟨fun x y h => by
    rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;> simp_all [Adj, G.adj_comm]⟩
  loopless := ⟨fun x h => by
    rcases x with _ | (a | a) <;> simp_all [Adj]⟩

variable {G}

@[simp] lemma adj_inl_inl {a b : V} :
    (mycielskian G).Adj (some (.inl a)) (some (.inl b)) ↔ G.Adj a b := Iff.rfl
@[simp] lemma adj_inl_inr {a b : V} :
    (mycielskian G).Adj (some (.inl a)) (some (.inr b)) ↔ G.Adj a b := Iff.rfl
@[simp] lemma adj_inr_inl {a b : V} :
    (mycielskian G).Adj (some (.inr a)) (some (.inl b)) ↔ G.Adj a b := Iff.rfl
@[simp] lemma adj_inr_inr {a b : V} :
    ¬ (mycielskian G).Adj (some (.inr a)) (some (.inr b)) := id
@[simp] lemma adj_inr_none {a : V} : (mycielskian G).Adj (some (.inr a)) none := trivial
@[simp] lemma adj_none_inr {a : V} : (mycielskian G).Adj none (some (.inr a)) := trivial
@[simp] lemma adj_inl_none {a : V} : ¬ (mycielskian G).Adj (some (.inl a)) none := id
@[simp] lemma adj_none_inl {a : V} : ¬ (mycielskian G).Adj none (some (.inl a)) := id

/-- A `k`-colouring of `G` gives a `(k + 1)`-colouring of `μ(G)`. -/
lemma colorable_succ {k : ℕ} (h : G.Colorable k) : (mycielskian G).Colorable (k + 1) := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => match x with
      | some (.inl v) => (c v).castSucc
      | some (.inr v) => (c v).castSucc
      | none => Fin.last k) ?_⟩
  intro x y hxy
  rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;>
    simp_all [Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, c.valid]

/-- A `(k + 1)`-colouring of `μ(G)` gives a `k`-colouring of `G`: recolour every vertex that has
the apex colour `a` with the colour of its shadow. -/
lemma colorable_of_succ {k : ℕ} (h : (mycielskian G).Colorable (k + 1)) : G.Colorable k := by
  obtain ⟨c⟩ := h
  set a := c none with ha
  have hshadow : ∀ v, c (some (.inr v)) ≠ a := fun v => c.valid adj_inr_none
  let d : V → {x : Fin (k + 1) // x ≠ a} := fun v =>
    if hv : c (some (.inl v)) = a then ⟨c (some (.inr v)), hshadow v⟩
    else ⟨c (some (.inl v)), hv⟩
  have hd : ∀ u v, G.Adj u v → d u ≠ d v := by
    intro u v huv hduv
    have huv' : c (some (.inl u)) ≠ c (some (.inl v)) := c.valid (adj_inl_inl.mpr huv)
    simp only [d] at hduv
    by_cases hu : c (some (.inl u)) = a <;> by_cases hv : c (some (.inl v)) = a <;>
      simp only [hu, hv, dif_pos, dif_neg, not_false_eq_true, Subtype.mk.injEq] at hduv
    · exact huv' (hu.trans hv.symm)
    · exact c.valid (adj_inr_inl.mpr huv) hduv
    · exact c.valid (adj_inl_inr.mpr huv) hduv
    · exact huv' hduv
  have := (SimpleGraph.Coloring.mk d fun {u v} huv => hd u v huv).colorable
  simpa [Fintype.card_subtype_compl, Fintype.card_fin] using this

/-- `μ(G)` is `(k + 1)`-colourable iff `G` is `k`-colourable. -/
lemma colorable_succ_iff {k : ℕ} : (mycielskian G).Colorable (k + 1) ↔ G.Colorable k :=
  ⟨colorable_of_succ, colorable_succ⟩

/-- The Mycielskian of a triangle-free graph is triangle-free. -/
lemma cliqueFree_three (h : G.CliqueFree 3) : (mycielskian G).CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := ht
  have tri : ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c h1 h2 h3 =>
    h {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;> rcases z with _ | (c | c) <;>
    (try simp only [adj_inl_inl, adj_inl_inr, adj_inr_inl, adj_inr_inr, adj_inr_none,
      adj_none_inr, adj_inl_none, adj_none_inl] at hxy hxz hyz) <;>
    first
    | exact hxy.elim | exact hxz.elim | exact hyz.elim
    | exact (mycielskian G).loopless.irrefl _ hxy
    | exact tri _ _ _ hxy hxz hyz

open SimpleGraph in
/-- **Mycielski**: `χ(μ(G)) = χ(G) + 1` for every finite graph `G`. -/
theorem chromaticNumber_mycielskian [Finite V] :
    (mycielskian G).chromaticNumber = G.chromaticNumber + 1 := by
  have := Fintype.ofFinite V
  obtain ⟨m, hm⟩ := chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩ |>
    ENat.ne_top_iff_exists.mp
  rw [← hm]
  rcases m with _ | m
  · have hc : G.Colorable 0 := chromaticNumber_le_iff_colorable.mp (by rw [← hm])
    rw [show ((0 : ℕ) : ℕ∞) + 1 = (0 : ℕ) + 1 by simp, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨colorable_succ hc, fun h => (colorable_zero_iff.mp h).false none⟩
  · have hG : G.chromaticNumber = m + 1 := by rw [← hm]; push_cast; rfl
    rw [chromaticNumber_eq_iff_colorable_not_colorable] at hG
    rw [show ((m + 1 : ℕ) : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) + 1 from rfl,
      chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨colorable_succ_iff.mpr hG.1, fun h => hG.2 (colorable_succ_iff.mp h)⟩

/-- **Mycielski's theorem** (1955): for every `n` there is a finite triangle-free graph with
chromatic number exactly `n`. -/
theorem exists_cliqueFree_three_chromaticNumber_eq (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ G.chromaticNumber = n := by
  induction n with
  | zero =>
    exact ⟨Empty, inferInstance, ⊥, fun t ht => by
      have := ht.card_eq; simp [Finset.eq_empty_of_isEmpty t] at this,
      SimpleGraph.chromaticNumber_eq_zero_of_isEmpty⟩
  | succ n ih =>
    obtain ⟨V, _, G, hG, hχ⟩ := ih
    exact ⟨Option (V ⊕ V), inferInstance, mycielskian G, cliqueFree_three hG, by
      rw [chromaticNumber_mycielskian, hχ]; push_cast; rfl⟩

end Mycielski
