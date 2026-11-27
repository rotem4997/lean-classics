import Mathlib

/-!
# Rédei's theorem

**Rédei's theorem** (1934): every finite tournament has a Hamiltonian path. (Rédei also proved
that the number of such paths is odd; that stronger statement is not formalized here.)

Proof: insert the vertices one at a time. A new vertex `v` goes in front of the first vertex it
beats, or at the end of the path if it beats none.

Reference: L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Szeged 7 (1934), 39–43.
-/

namespace Redei

variable {V : Type*} (T : V → V → Prop)

/-- Insert a new vertex `v` into a `T`-chain: the result is again a `T`-chain on the same
vertices, and it starts either with `v` or with the old first vertex. -/
lemma insert_chain (htot : ∀ u w, u ≠ w → T u w ∨ T w u) (v : V) :
    ∀ l : List V, l.IsChain T → v ∉ l →
      ∃ l' : List V, l'.IsChain T ∧ l'.Perm (v :: l) ∧
        ∀ x, l'.head? = some x → x = v ∨ l.head? = some x := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[v], .singleton v, List.Perm.refl _, by simp⟩
  | cons a t ih =>
    intro hl hv
    have hva : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
    by_cases hT : T v a
    · exact ⟨v :: a :: t, .cons_cons hT hl, List.Perm.refl _, by simp⟩
    · have hav : T a v := (htot v a hva).resolve_left hT
      have ht : t.IsChain T := hl.tail
      obtain ⟨t', ht', hperm, hhead⟩ := ih ht (fun h => hv (List.mem_cons_of_mem a h))
      refine ⟨a :: t', ?_, ?_, by simp⟩
      · rcases ht'' : t' with _ | ⟨b, s⟩
        · exact .singleton a
        · rw [ht''] at ht' hhead
          refine .cons_cons ?_ ht'
          rcases hhead b (by simp) with rfl | hb
          · exact hav
          · cases t with
            | nil => simp at hb
            | cons c u =>
              simp only [List.head?_cons, Option.some.injEq] at hb
              subst hb
              exact (List.isChain_cons_cons.mp hl).1
      · exact (hperm.cons a).trans (List.Perm.swap v a t)

/-- **Rédei's theorem** (1934): every finite tournament has a Hamiltonian path. Here `T u w`
means that `u` beats `w`, and for distinct `u, w` at least one of `T u w`, `T w u` holds. -/
theorem exists_hamiltonian_path [Fintype V] (htot : ∀ u w, u ≠ w → T u w ∨ T w u) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧ l.IsChain T := by
  classical
  suffices h : ∀ S : Finset V, ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ l.IsChain T by
    obtain ⟨l, hnd, hS, hc⟩ := h Finset.univ
    exact ⟨l, hnd, fun v => by rw [← List.mem_toFinset, hS]; exact Finset.mem_univ v, hc⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], List.nodup_nil, rfl, .nil⟩
  | insert v S hv ih =>
    obtain ⟨l, hnd, hS, hc⟩ := ih
    have hvl : v ∉ l := by rw [← List.mem_toFinset, hS]; exact hv
    obtain ⟨l', hc', hperm, -⟩ := insert_chain T htot v l hc hvl
    refine ⟨l', hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hvl, hnd⟩), ?_, hc'⟩
    rw [List.toFinset_eq_of_perm _ _ hperm, List.toFinset_cons, hS]

end Redei
