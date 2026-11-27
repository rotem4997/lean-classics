import Mathlib

/-!
# Kőnig's theorem (max matching = min vertex cover in bipartite graphs)

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Finset

namespace Konig

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (r : α → β → Prop) [DecidableRel r]

/-- `M` is a matching of the bipartite relation `r`: its pairs are edges and no two share an
endpoint. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  (∀ e ∈ M, r e.1 e.2) ∧ (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧
    ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e'

/-- `(A, B)` is a vertex cover of `r`: every edge has an endpoint in `A` or in `B`. -/
def IsCover (A : Finset α) (B : Finset β) : Prop := ∀ a b, r a b → a ∈ A ∨ b ∈ B

variable {r}

/-- Weak duality: a matching is never larger than a vertex cover. -/
theorem card_le_of_isMatching_of_isCover {M : Finset (α × β)} {A : Finset α} {B : Finset β}
    (hM : IsMatching r M) (hC : IsCover r A B) : M.card ≤ A.card + B.card := by
  rw [← card_filter_add_card_filter_not (s := M) (fun e : α × β => e.1 ∈ A)]
  gcongr
  · exact card_le_card_of_injOn Prod.fst (fun e he => (mem_filter.mp he).2)
      fun e he e' he' h => hM.2.1 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
  · refine card_le_card_of_injOn Prod.snd (fun e he => ?_)
      fun e he e' he' h => hM.2.2 e (mem_filter.mp he).1 e' (mem_filter.mp he').1 h
    obtain ⟨he, hA⟩ := mem_filter.mp he
    exact (hC e.1 e.2 (hM.1 e he)).resolve_left hA

/-- **Kőnig's theorem** (Kőnig–Egerváry). In a finite bipartite graph, the maximum size of a
matching equals the minimum size of a vertex cover: there are a matching and a cover of the same
size. -/
theorem exists_isMatching_isCover_card_eq :
    ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
      IsMatching r M ∧ IsCover r A B ∧ M.card = A.card + B.card := by
  classical
  -- the neighbourhood of a set of left vertices
  let N : Finset α → Finset β := fun S => univ.filter fun b => ∃ a ∈ S, r a b
  -- a set of maximum deficiency `|S| - |N(S)|`
  obtain ⟨S₀, -, hS₀⟩ := exists_max_image (univ : Finset (Finset α))
    (fun S => (S.card : ℤ) - (N S).card) ⟨∅, mem_univ _⟩
  set d : ℕ := ((S₀.card : ℤ) - (N S₀).card).toNat with hd
  have hd0 : (0 : ℤ) ≤ (S₀.card : ℤ) - (N S₀).card := by
    have := hS₀ ∅ (mem_univ _); simpa [N] using this
  have hdeq : (d : ℤ) = (S₀.card : ℤ) - (N S₀).card := Int.toNat_of_nonneg hd0
  -- the cover `(α \ S₀, N(S₀))`
  have hcover : IsCover r (univ \ S₀) (N S₀) := by
    intro a b hab
    by_cases ha : a ∈ S₀
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, a, ha, hab⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _, ha⟩)
  -- Hall's theorem after adding `d` universal right vertices
  let t : α → Finset (β ⊕ Fin d) := fun a => (univ.filter (r a)).disjSum univ
  have hall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    have hsub : (N s).disjSum (univ : Finset (Fin d)) ⊆ s.biUnion t := by
      intro x hx
      rcases x with b | i
      · have hb : b ∈ N s := by simpa using hx
        obtain ⟨-, a, ha, hab⟩ := mem_filter.mp hb
        exact mem_biUnion.mpr ⟨a, ha, by simp [t, hab]⟩
      · exact mem_biUnion.mpr ⟨a₀, ha₀, by simp [t]⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 := hS₀ s (mem_univ _)
    omega
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  -- the matching: the pairs `(a, b)` with `f a = inl b`
  let M : Finset (α × β) := univ.biUnion fun a =>
    match f a with
    | .inl b => {(a, b)}
    | .inr _ => ∅
  have hmemM : ∀ e : α × β, e ∈ M ↔ f e.1 = .inl e.2 := by
    intro e
    simp only [M, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      rcases hfa : f a with b | i <;> rw [hfa] at ha
      · simp only [mem_singleton] at ha; subst ha; exact hfa
      · simp at ha
    · intro h
      exact ⟨e.1, by rw [h]; simp⟩
  have hM : IsMatching r M := by
    refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun e he e' he' h => ?_⟩
    · have := hft e.1
      rw [(hmemM e).mp he] at this
      simpa [t] using this
    · have h1 := (hmemM e).mp he
      have h2 := (hmemM e').mp he'
      rw [h] at h1
      rw [h1] at h2
      exact Prod.ext h (Sum.inl_injective h2)
    · have h1 := (hmemM e).mp he
      have h2 := (hmemM e').mp he'
      rw [h] at h1
      exact Prod.ext (hf (h1.trans h2.symm)) h
  -- `|M| ≥ |α| - d`
  let L := univ.filter fun a : α => (f a).isLeft = true
  have hML : L.card ≤ M.card := by
    refine card_le_card_of_surjOn Prod.fst fun a ha => ?_
    obtain ⟨-, hL⟩ := mem_filter.mp ha
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp hL
    exact ⟨(a, b), (hmemM _).mpr hb, rfl⟩
  have hLc : (univ.filter fun a : α => ¬ (f a).isLeft = true).card ≤ d := by
    have := card_le_card_of_injOn f (s := univ.filter fun a : α => ¬ (f a).isLeft = true)
      (t := (univ : Finset (Fin d)).map (Function.Embedding.inr : Fin d ↪ β ⊕ Fin d))
      (fun a ha => by
        obtain ⟨-, hL⟩ := mem_filter.mp ha
        obtain ⟨i, hi⟩ := Sum.isRight_iff.mp (by simpa using hL)
        simp [hi])
      (fun a _ a' _ h => hf h)
    simpa using this
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset α))
    (fun a : α => (f a).isLeft = true)
  have hcov : (univ \ S₀).card + (N S₀).card = Fintype.card α - d := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ S₀)
    rw [card_univ] at h1
    omega
  refine ⟨M, univ \ S₀, N S₀, hM, hcover, le_antisymm
    (card_le_of_isMatching_of_isCover hM hcover) ?_⟩
  have hsplit' : L.card + (univ.filter fun a : α => ¬ (f a).isLeft = true).card =
      Fintype.card α := by rw [← card_univ]; exact hsplit
  rw [hcov]
  omega

end Konig
