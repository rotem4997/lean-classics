import Mathlib

/-!
# Bondy's theorem on induced subsets

**Bondy's theorem** (1972): if `A₁, …, Aₙ` are distinct subsets of an `n`-element set `X`, then
some element of `X` can be deleted so that the sets stay distinct. Equivalently, there is an
`(n - 1)`-subset `S ⊆ X` with all `Aᵢ ∩ S` distinct.

Proof (a graph-free induction): call `x` *critical* if two members of the family differ exactly in
`x`. A nonempty family has more members than critical elements. To see this, split the family
by a critical `x`. Every other critical element stays critical in one of the two halves, and
induction applies to both halves.

Reference: J. A. Bondy, *Induced subsets*, J. Combin. Theory Ser. B 12 (1972), 201–202.
-/

open Finset

namespace BondySets

variable {α : Type*} [DecidableEq α]

/-- `x` is critical for the family `F` if two members of `F` differ exactly in `x`. -/
def IsCrit (F : Finset (Finset α)) (x : α) : Prop := ∃ A ∈ F, ∃ B ∈ F, symmDiff A B = {x}

/-- If every element of `L` is critical for the nonempty family `F`, then `|F| ≥ |L| + 1`. -/
theorem card_add_one_le (F : Finset (Finset α)) (hF : F.Nonempty) (L : Finset α)
    (hL : ∀ x ∈ L, IsCrit F x) : L.card + 1 ≤ F.card := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F L with
  | _ n IH =>
  subst hn
  rcases L.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa using hF.card_pos
  -- split `F` according to whether the sets contain `x`
  set F₀ := F.filter (fun A => x ∉ A) with hF₀
  set F₁ := F.filter (fun A => x ∈ A) with hF₁
  obtain ⟨A, hA, B, hB, hAB⟩ := hL x hx
  have hxAB : x ∈ symmDiff A B := by rw [hAB]; exact mem_singleton_self x
  rw [mem_symmDiff] at hxAB
  have hne : F₀.Nonempty ∧ F₁.Nonempty := by
    rcases hxAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨B, mem_filter.mpr ⟨hB, h2⟩⟩, ⟨A, mem_filter.mpr ⟨hA, h1⟩⟩⟩
    · exact ⟨⟨A, mem_filter.mpr ⟨hA, h2⟩⟩, ⟨B, mem_filter.mpr ⟨hB, h1⟩⟩⟩
  have hcard : F₁.card + F₀.card = F.card := by
    rw [hF₀, hF₁]; exact card_filter_add_card_filter_not _
  -- every other critical element is critical inside `F₀` or inside `F₁`
  set L₀ := (L.erase x).filter (IsCrit F₀)
  set L₁ := (L.erase x).filter (IsCrit F₁)
  have hsplit : L.erase x ⊆ L₀ ∪ L₁ := by
    intro y hy
    have hyx : y ≠ x := ne_of_mem_erase hy
    obtain ⟨C, hC, D, hD, hCD⟩ := hL y (mem_of_mem_erase hy)
    have hxCD : x ∉ symmDiff C D := by rw [hCD]; simpa using hyx.symm
    rw [mem_symmDiff] at hxCD
    push Not at hxCD
    by_cases hxC : x ∈ C
    · have hxD : x ∈ D := by tauto
      exact mem_union_right _ (mem_filter.mpr ⟨hy, C, mem_filter.mpr ⟨hC, hxC⟩, D,
        mem_filter.mpr ⟨hD, hxD⟩, hCD⟩)
    · have hxD : x ∉ D := by tauto
      exact mem_union_left _ (mem_filter.mpr ⟨hy, C, mem_filter.mpr ⟨hC, hxC⟩, D,
        mem_filter.mpr ⟨hD, hxD⟩, hCD⟩)
  have h₀ := IH F₀.card (by have := hne.2.card_pos; omega) F₀ hne.1 L₀
    (fun y hy => (mem_filter.mp hy).2) rfl
  have h₁ := IH F₁.card (by have := hne.1.card_pos; omega) F₁ hne.2 L₁
    (fun y hy => (mem_filter.mp hy).2) rfl
  have hle := (card_le_card hsplit).trans (card_union_le L₀ L₁)
  have hLx := card_erase_add_one hx
  omega

/-- **Bondy's theorem** (1972). If `F` is a family of at most `|X|` distinct subsets of a
nonempty finite set `X`, then some `x ∈ X` can be deleted from all of them and they stay
distinct. -/
theorem exists_injOn_erase {X : Finset α} (hX : X.Nonempty) {F : Finset (Finset α)}
    (hFX : F.card ≤ X.card) : ∃ x ∈ X, Set.InjOn (fun A : Finset α => A.erase x) F := by
  by_contra hcon
  push Not at hcon
  have hcrit : ∀ x ∈ X, IsCrit F x := by
    intro x hx
    have h := hcon x hx
    simp only [Set.InjOn, not_forall, exists_prop, mem_coe] at h
    obtain ⟨A, hA, B, hB, hAB, hne⟩ := h
    refine ⟨A, hA, B, hB, ?_⟩
    ext y
    simp only [mem_symmDiff, mem_singleton]
    by_cases hyx : y = x
    · subst hyx
      constructor
      · intro _; rfl
      · intro _
        by_contra h
        push Not at h
        apply hne
        ext z
        by_cases hz : z = y
        · subst hz; tauto
        · have := congrArg (z ∈ ·) hAB
          simp only [mem_erase, ne_eq, hz, not_false_eq_true, true_and] at this
          exact Iff.of_eq this
    · have := congrArg (y ∈ ·) hAB
      simp only [mem_erase, ne_eq, hyx, not_false_eq_true, true_and] at this
      simp only [hyx, iff_false]
      tauto
  have hF : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hX
    exact hcon x hx (by simp [h])
  have := card_add_one_le F hF X hcrit
  omega

/-- **Bondy's theorem**, in the original form: for `n ≥ 1` distinct subsets `A₁, …, Aₙ` of an
`n`-element set `X`, there is `S ⊆ X` with `n - 1` elements such that the traces `Aᵢ ∩ S` are
still distinct. -/
theorem exists_subset_card_injOn_inter {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ A ∈ F, A ⊆ X) (hcard : F.card = X.card) (hX : X.Nonempty) :
    ∃ S ⊆ X, S.card = X.card - 1 ∧ Set.InjOn (fun A : Finset α => A ∩ S) F := by
  obtain ⟨x, hx, hinj⟩ := exists_injOn_erase hX hcard.le
  refine ⟨X.erase x, erase_subset x X, card_erase_of_mem hx, fun A hA B hB hAB => ?_⟩
  apply hinj hA hB
  have key : ∀ C ∈ F, C ∩ X.erase x = C.erase x := fun C hC => by
    ext z; simp only [mem_inter, mem_erase]; constructor
    · rintro ⟨hz, hzx, -⟩; exact ⟨hzx, hz⟩
    · rintro ⟨hzx, hz⟩; exact ⟨hz, hzx, hsub C hC hz⟩
  simp only at hAB ⊢
  rw [← key A hA, ← key B hB]
  exact hAB

end BondySets
