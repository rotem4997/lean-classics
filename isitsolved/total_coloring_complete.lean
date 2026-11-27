import FormalConjectures.Wikipedia.TotalColoringConjecture

/-!
# Total colouring conjecture for complete graphs

`χ''(Kₙ) ≤ Δ(Kₙ) + 2`, via the explicit colouring by `2v` on vertices and `u + v` on edges modulo
the odd number `2⌊n/2⌋ + 1`. Proof by Rotem Ashkenazi, written with Claude.
-/

open SimpleGraph

namespace TotalColoringConjecture

/-- In `ℤ/mℤ` with `m` odd, `x ↦ 2x` is injective on `[0, m)`. -/
private lemma eq_of_two_mul_mod {m a b : ℕ} (hm : Odd m) (ha : a < m) (hb : b < m)
    (h : (2 * a) % m = (2 * b) % m) : a = b := by
  have h2 : Nat.ModEq m (2 * a) (2 * b) := h
  have hc : Nat.Coprime m 2 := (Nat.coprime_two_left.2 hm).symm
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hc h2) ha hb

private lemma eq_of_add_mod {m a b c : ℕ} (ha : a < m) (hb : b < m)
    (h : (c + a) % m = (c + b) % m) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' c h) ha hb

/-- The colour of an edge `{a, b}`: `a + b mod m`. -/
private def edgeColour (n m : ℕ) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b : Fin n => ((a : ℕ) + b) % m, fun a b => by simp only [add_comm]⟩ e

private lemma edgeColour_lt (n m : ℕ) (hm : 0 < m) (e : Sym2 (Fin n)) : edgeColour n m e < m := by
  induction e using Sym2.ind with
  | _ a b => exact Nat.mod_lt _ hm

/-- **Total colouring of `Kₙ`.** With `m = 2⌊n/2⌋ + 1` (odd, `n ≤ m ≤ n + 1`), colour vertex `v` by
`2v mod m` and edge `{u, v}` by `u + v mod m`. -/
private lemma totalColorable (n : ℕ) :
    (completeGraph (Fin n)).TotalColorable (2 * (n / 2) + 1) := by
  set m := 2 * (n / 2) + 1 with hmdef
  have hm : Odd m := ⟨n / 2, rfl⟩
  have hnm : n ≤ m := by omega
  have hmpos : 0 < m := by omega
  refine ⟨Sum.elim (fun v => ⟨(2 * (v : ℕ)) % m, Nat.mod_lt _ hmpos⟩)
    (fun e => ⟨edgeColour n m e.1, edgeColour_lt n m hmpos e.1⟩), ?_, ?_, ?_⟩
  · intro u v huv h
    simp only [Sum.elim_inl, Fin.mk.injEq] at h
    exact huv.ne (Fin.ext (eq_of_two_mul_mod hm (by omega) (by omega) h))
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ h
    simp only [Sum.elim_inr, Fin.mk.injEq] at h
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hvf
    simp only [edgeColour, Sym2.lift_mk] at h
    have hab : a = b := Fin.ext (eq_of_add_mod (by omega) (by omega) h)
    exact hef (by subst hab; rfl)
  · rintro v ⟨e, he⟩ hve h
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
    simp only [edgeColour, Sym2.lift_mk] at h
    have hva : v ≠ a := by simpa [SimpleGraph.mem_edgeSet] using he
    rw [two_mul] at h
    exact hva (Fin.ext (eq_of_add_mod (by omega) (by omega) h))

theorem solution (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  have h1 : (completeGraph (Fin n)).totalChromaticNumber ≤ 2 * (n / 2) + 1 :=
    Nat.sInf_le (totalColorable n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have hdeg : (completeGraph (Fin n)).degree ⟨0, hn⟩ ≤ (completeGraph (Fin n)).maxDegree :=
      (completeGraph (Fin n)).degree_le_maxDegree _
    have : (completeGraph (Fin n)).degree ⟨0, hn⟩ = n - 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have : Finset.univ.filter ((completeGraph (Fin n)).Adj ⟨0, hn⟩) =
          Finset.univ.erase ⟨0, hn⟩ := by
        ext x; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

end TotalColoringConjecture
