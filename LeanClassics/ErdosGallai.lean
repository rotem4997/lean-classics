import Mathlib

/-!
# The Erdős–Gallai theorem

A non-increasing sequence `d₀ ≥ ⋯ ≥ dₙ₋₁` of natural numbers is the degree sequence of a simple
graph on `n` vertices iff `∑ dᵢ` is even and, for every `k ≤ n`,
`∑_{i < k} dᵢ ≤ k (k - 1) + ∑_{i ≥ k} min dᵢ k` (`ErdosGallai.erdos_gallai`, and
`ErdosGallai.erdos_gallai'` phrased with `SimpleGraph.degree`).

* Necessity (`egCond_deg`) is double counting the edges leaving the first `k` vertices.
* Sufficiency follows Tripathi, Venugopalan and West, *A short constructive proof of the
  Erdős–Gallai characterization of graphic lists*, Discrete Math. 310 (2010). Start from the empty
  graph and keep a *subrealization* (every degree at most `dᵢ`) whose first `r` vertices have their
  exact degree. While vertex `r` is deficient, one of seven local edge swaps (`op0`, `op1a`, `op1b`,
  `op3i`, `op3a`, `op3b`, `op4`) raises its degree without breaking the invariant; if none applies,
  the first `r + 1` vertices form a clique that is saturated from outside, contradicting the
  inequality at `k = r + 1` (`step`).

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Finset

namespace ErdosGallai

open Classical in
/-- Degree of `v` in a graph on `Fin n` (classical decidability). -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (univ.filter (G.Adj v)).card

variable {n : ℕ}

/-- `1` if `v` is an endpoint of the pair `{x, y}`. -/
def ind (v x y : Fin n) : ℕ := if (v : ℕ) = x ∨ (v : ℕ) = y then 1 else 0

/-- Add the edge `xy`. -/
def add (G : SimpleGraph (Fin n)) (x y : Fin n) : SimpleGraph (Fin n) := G ⊔ SimpleGraph.edge x y

/-- Delete the edge `xy`. -/
def del (G : SimpleGraph (Fin n)) (x y : Fin n) : SimpleGraph (Fin n) := G.deleteEdges {s(x, y)}

theorem add_adj {G : SimpleGraph (Fin n)} {x y a b : Fin n} (hxy : x ≠ y) :
    (add G x y).Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y ∨ a = y ∧ b = x) := by
  simp only [add, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩) <;> tauto
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]

theorem del_adj {G : SimpleGraph (Fin n)} {x y a b : Fin n} :
    (del G x y).Adj a b ↔ G.Adj a b ∧ ¬ (a = x ∧ b = y ∨ a = y ∧ b = x) := by
  simp [del, SimpleGraph.deleteEdges_adj]

open Classical in
theorem deg_add (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (v : Fin n) : deg (add G x y) v = deg G v + ind v x y := by
  unfold deg ind
  by_cases hvx : v = x
  · subst hvx
    rw [if_pos (Or.inl rfl)]
    have : univ.filter ((add G v y).Adj v) = insert y (univ.filter (G.Adj v)) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, add_adj hxy]
      constructor
      · rintro (h | ⟨-, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
      · rintro (rfl | h) <;> tauto
    rw [this, card_insert_of_notMem (by simpa using hn)]
  by_cases hvy : v = y
  · subst hvy
    rw [if_pos (Or.inr rfl)]
    have : univ.filter ((add G x v).Adj v) = insert x (univ.filter (G.Adj v)) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, add_adj hxy]
      constructor
      · rintro (h | ⟨rfl, rfl⟩ | ⟨-, rfl⟩) <;> tauto
      · rintro (rfl | h) <;> tauto
    rw [this, card_insert_of_notMem (by simpa [G.adj_comm] using hn)]
  · rw [if_neg (by rw [Fin.val_inj, Fin.val_inj]; tauto), add_zero]
    congr 1; ext w
    simp only [mem_filter, mem_univ, true_and, add_adj hxy]
    tauto

open Classical in
theorem deg_del (G : SimpleGraph (Fin n)) {x y : Fin n} (h : G.Adj x y) (v : Fin n) :
    deg (del G x y) v + ind v x y = deg G v := by
  unfold deg ind
  by_cases hvx : v = x
  · subst hvx
    rw [if_pos (Or.inl rfl)]
    have : univ.filter (G.Adj v) = insert y (univ.filter ((del G v y).Adj v)) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, del_adj]
      constructor
      · intro hw; by_cases hwy : w = y
        · exact Or.inl hwy
        · right; refine ⟨hw, ?_⟩; rintro (⟨-, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hwy rfl; exact G.loopless.irrefl _ hw]
      · rintro (rfl | ⟨hw, -⟩) <;> assumption
    rw [this, card_insert_of_notMem (by simp [del_adj])]
  by_cases hvy : v = y
  · subst hvy
    rw [if_pos (Or.inr rfl)]
    have : univ.filter (G.Adj v) = insert x (univ.filter ((del G x v).Adj v)) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, del_adj]
      constructor
      · intro hw; by_cases hwx : w = x
        · exact Or.inl hwx
        · right; refine ⟨hw, ?_⟩; rintro (⟨rfl, rfl⟩ | ⟨-, rfl⟩) <;> [exact G.loopless.irrefl _ hw; exact hwx rfl]
      · rintro (rfl | ⟨hw, -⟩)
        · exact h.symm
        · exact hw
    rw [this, card_insert_of_notMem (by simp [del_adj])]
  · rw [if_neg (by rw [Fin.val_inj, Fin.val_inj]; tauto), add_zero]
    congr 1; ext w
    simp only [mem_filter, mem_univ, true_and, del_adj]
    tauto

theorem key_da (G : SimpleGraph (Fin n)) {x y a b : Fin n} (hxy : G.Adj x y) (hab : a ≠ b)
    (h1 : ¬ (del G x y).Adj a b) (v : Fin n) :
    deg (add (del G x y) a b) v + ind v x y = deg G v + ind v a b := by
  rw [deg_add _ hab h1]; have := deg_del G hxy v; omega

theorem key_daa (G : SimpleGraph (Fin n)) {x y a b c e : Fin n} (hxy : G.Adj x y) (hab : a ≠ b)
    (h1 : ¬ (del G x y).Adj a b) (hce : c ≠ e) (h2 : ¬ (add (del G x y) a b).Adj c e)
    (v : Fin n) :
    deg (add (add (del G x y) a b) c e) v + ind v x y = deg G v + ind v a b + ind v c e := by
  rw [deg_add _ hce h2, deg_add _ hab h1]; have := deg_del G hxy v; omega

theorem key_ddaa (G : SimpleGraph (Fin n)) {x y p q a b c e : Fin n} (hxy : G.Adj x y)
    (hpq : (del G x y).Adj p q) (hab : a ≠ b) (h1 : ¬ (del (del G x y) p q).Adj a b)
    (hce : c ≠ e) (h2 : ¬ (add (del (del G x y) p q) a b).Adj c e) (v : Fin n) :
    deg (add (add (del (del G x y) p q) a b) c e) v + ind v x y + ind v p q =
      deg G v + ind v a b + ind v c e := by
  rw [deg_add _ hce h2, deg_add _ hab h1]
  have := deg_del G hxy v; have := deg_del _ hpq v; omega

/-- A neighbour of `x` outside the closed neighbourhood of `r`. -/
theorem exists_nbr_out (G : SimpleGraph (Fin n)) {x r : Fin n} (hxr : G.Adj x r)
    (hlt : deg G r < deg G x) : ∃ y, G.Adj x y ∧ y ≠ r ∧ ¬ G.Adj r y := by
  classical
  by_contra! h
  have hsub : (univ.filter (G.Adj x)).erase r ⊆ (univ.filter (G.Adj r)).erase x := by
    intro y hy
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨fun hyx => G.loopless.irrefl x (hyx ▸ hy.2), h y hy.2 hy.1⟩
  have := card_le_card hsub
  rw [card_erase_of_mem (by simpa using hxr), card_erase_of_mem (by simpa using hxr.symm)] at this
  have h1 : deg G x = (univ.filter (G.Adj x)).card := by unfold deg; congr
  have h2 : deg G r = (univ.filter (G.Adj r)).card := by unfold deg; congr
  have : 0 < (univ.filter (G.Adj r)).card := card_pos.2 ⟨x, by simpa using hxr.symm⟩
  omega

theorem exists_nbr_not (G : SimpleGraph (Fin n)) {i r : Fin n} (hlt : deg G r < deg G i) :
    ∃ u, G.Adj i u ∧ ¬ G.Adj r u := by
  classical
  by_contra! h
  have : (univ.filter (G.Adj i)).card ≤ (univ.filter (G.Adj r)).card :=
    card_le_card fun u hu => by simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact h u hu
  have h1 : deg G i = (univ.filter (G.Adj i)).card := by unfold deg; congr
  have h2 : deg G r = (univ.filter (G.Adj r)).card := by unfold deg; congr
  omega

theorem vfact {P : Fin n → Prop} {x : Fin n} (h : P x) (v : Fin n) (hv : (v : ℕ) = x) : P v :=
  (Fin.ext hv) ▸ h

variable (d : Fin n → ℕ)

/-- `G` is a subrealization of `d`. -/
def Sub (G : SimpleGraph (Fin n)) : Prop := ∀ v, deg G v ≤ d v

/-- The first `r` vertices have their prescribed degree. -/
def Pre (G : SimpleGraph (Fin n)) (r : ℕ) : Prop := ∀ v : Fin n, (v : ℕ) < r → deg G v = d v

/-- `G` can be improved at the critical vertex `r`. -/
def Improves (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∃ G', Sub d G' ∧ Pre d G' r ∧ deg G r < deg G' r

variable {d}

section Ops

variable {G : SimpleGraph (Fin n)} {r : Fin n} (hsub : Sub d G) (hpre : Pre d G r)
  (hdef : deg G r < d r)
include hsub hpre hdef

/-- Case 0: join `r` to a deficient non-neighbour. -/
theorem op0 {k : Fin n} (hkr : k ≠ r) (hk : deg G k < d k) (hadj : ¬ G.Adj r k) :
    Improves d G r := by
  have hrk : (r : ℕ) ≠ k := fun h => hkr (Fin.ext h).symm
  have hk' : ¬ (k : ℕ) < r := fun h => by have := hpre k h; omega
  have key := deg_add G (Ne.symm hkr) hadj
  refine ⟨add G r k, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v < d v) hdef v
    have f2 := vfact (P := fun v => deg G v < d v) hk v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

omit hdef in
/-- Case 1a. -/
theorem op1a {i u : Fin n} (hi : (i : ℕ) < r) (hri : ¬ G.Adj r i) (hiu : G.Adj i u)
    (hru : ¬ G.Adj r u) (h2 : deg G r + 2 ≤ d r) : Improves d G r := by
  have hir : i ≠ r := fun h => by rw [h] at hi; omega
  have hur : u ≠ r := fun h => hri (h ▸ hiu.symm)
  have hiu' : i ≠ u := hiu.ne
  have key := key_daa G hiu (Ne.symm hir) (by simp [del_adj, hri]) (Ne.symm hur)
    (by simp [add_adj (Ne.symm hir), del_adj, hru, hiu'.symm, hir.symm]) 
  have v1 : (i : ℕ) ≠ u := fun h => hiu' (Fin.ext h)
  have v2 : (u : ℕ) ≠ r := fun h => hur (Fin.ext h)
  refine ⟨add (add (del G i u) r i) r u, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v + 2 ≤ d v) h2 v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

omit hdef in
/-- Case 1b. -/
theorem op1b {i u k : Fin n} (hi : (i : ℕ) < r) (hri : ¬ G.Adj r i) (hiu : G.Adj i u)
    (hru : ¬ G.Adj r u) (h1 : deg G r + 1 = d r) (hkr : (r : ℕ) < k) (hrk : G.Adj r k) :
    Improves d G r := by
  have hir : i ≠ r := fun h => by rw [h] at hi; omega
  have hur : u ≠ r := fun h => hri (h ▸ hiu.symm)
  have hiu' : i ≠ u := hiu.ne
  have huk : u ≠ k := fun h => hru (h ▸ hrk)
  have key := key_ddaa G hiu (p := r) (q := k) (by simp [del_adj, hrk, hir.symm, hur.symm])
    (Ne.symm hir) (by simp [del_adj, hri]) (Ne.symm hur)
    (by simp [add_adj (Ne.symm hir), del_adj, hru, hiu'.symm, hir.symm])
  have v1 : (i : ℕ) ≠ u := fun h => hiu' (Fin.ext h)
  have v2 : (u : ℕ) ≠ r := fun h => hur (Fin.ext h)
  have v3 : (u : ℕ) ≠ k := fun h => huk (Fin.ext h)
  refine ⟨add (add (del (del G i u) r k) r i) r u, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v + 1 = d v) h1 v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

/-- Case 4: two non-adjacent early vertices. -/
theorem op4 {i j l m : Fin n} (hi : (i : ℕ) < r) (hj : (j : ℕ) < r) (hij : i ≠ j)
    (hnij : ¬ G.Adj i j) (hil : G.Adj i l) (hlr : (r : ℕ) < l) (hrl : ¬ G.Adj r l)
    (hjm : G.Adj j m) (hmr : (r : ℕ) < m) : Improves d G r := by
  have hli : l ≠ i := hil.ne.symm
  have hmi : m ≠ i := fun h => hnij (h ▸ hjm).symm
  have hlr' : l ≠ r := fun h => by rw [h] at hlr; omega
  have hjr : j ≠ r := fun h => by rw [h] at hj; omega
  have hir : i ≠ r := fun h => by rw [h] at hi; omega
  have key := key_ddaa G hil (p := j) (q := m) (by simp [del_adj, hjm, hij.symm, hmi])
    hij (by simp [del_adj, hnij]) hlr'
    (by simp [add_adj hij, del_adj, hrl, G.adj_comm l r, hjr.symm, hir.symm])
  have v1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  refine ⟨add (add (del (del G i l) j m) i j) l r, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v < d v) hdef v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

/-- Case 3(i): a deficient late neighbour `k` of `r` misses an early vertex `x`. -/
theorem op3i {k x y : Fin n} (hk : (r : ℕ) < k) (hrk : G.Adj r k) (hkd : deg G k < d k)
    (hx : (x : ℕ) < r) (hkx : ¬ G.Adj k x) (hxy : G.Adj x y) (hyr : (r : ℕ) < y)
    (hry : ¬ G.Adj r y) : Improves d G r := by
  have hxk : x ≠ k := fun h => by rw [h] at hx; omega
  have hyr' : y ≠ r := fun h => by rw [h] at hyr; omega
  have hxr : x ≠ r := fun h => by rw [h] at hx; omega
  have hkr : k ≠ r := fun h => by rw [h] at hk; omega
  have key := key_daa G hxy hxk (by simp [del_adj, G.adj_comm x k, hkx]) (Ne.symm hyr')
    (by simp [add_adj hxk, del_adj, hry, hxr.symm, hkr.symm])
  have v1 : (y : ℕ) ≠ k := fun h => hry (Fin.ext h ▸ hrk)
  refine ⟨add (add (del G x y) x k) r y, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v < d v) hdef v
    have f2 := vfact (P := fun v => deg G v < d v) hkd v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

/-- Case 3(ii)(a): a full late non-neighbour `k` of `r` with a late neighbour `z`. -/
theorem op3a {k z : Fin n} (hk : (r : ℕ) < k) (hrk : ¬ G.Adj r k) (hkz : G.Adj k z)
    (hz : (r : ℕ) < z) : Improves d G r := by
  have hkr : k ≠ r := fun h => by rw [h] at hk; omega
  have key := key_da G hkz (Ne.symm hkr) (by simp [del_adj, hrk])
  refine ⟨add (del G k z) r k, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v < d v) hdef v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

/-- Case 3(ii)(b): a full late neighbour `k` of `r` with a late neighbour `z`, missing `x`. -/
theorem op3b {k z x y : Fin n} (hk : (r : ℕ) < k) (hrk : G.Adj r k) (hkz : G.Adj k z)
    (hz : (r : ℕ) < z) (hx : (x : ℕ) < r) (hkx : ¬ G.Adj k x) (hxy : G.Adj x y)
    (hyr : (r : ℕ) < y) (hry : ¬ G.Adj r y) : Improves d G r := by
  have hxk : x ≠ k := fun h => by rw [h] at hx; omega
  have hyr' : y ≠ r := fun h => by rw [h] at hyr; omega
  have hxr : x ≠ r := fun h => by rw [h] at hx; omega
  have hkr : k ≠ r := fun h => by rw [h] at hk; omega
  have hyk : y ≠ k := fun h => hry (h ▸ hrk)
  have key := key_ddaa G hxy (p := k) (q := z) (by simp [del_adj, hkz, hxk.symm, hyk.symm])
    hxk (by simp [del_adj, G.adj_comm x k, hkx]) (Ne.symm hyr')
    (by simp [add_adj hxk, del_adj, hry, hxr.symm, hkr.symm])
  have v1 : (y : ℕ) ≠ k := fun h => hyk (Fin.ext h)
  refine ⟨add (add (del (del G x y) k z) x k) r y, fun v => ?_, fun v hv => ?_, ?_⟩
  · have h := key v; have := hsub v
    have f1 := vfact (P := fun v => deg G v < d v) hdef v
    unfold ind at h; split_ifs at h <;> omega
  · have h := key v; have := hpre v hv
    unfold ind at h; split_ifs at h <;> omega
  · have h := key r; unfold ind at h; split_ifs at h <;> omega

end Ops

variable (d) in
/-- The Erdős–Gallai inequalities (0-indexed): for every `k ≤ n`,
`∑_{i < k} dᵢ ≤ k (k - 1) + ∑_{i ≥ k} min dᵢ k`. -/
def EGCond : Prop :=
  ∀ k ≤ n, ∑ i : Fin n with i.val < k, d i ≤
    k * (k - 1) + ∑ i : Fin n with k ≤ i.val, min (d i) k

theorem card_filter_val_lt {m : ℕ} (hm : m ≤ n) :
    (univ.filter (fun v : Fin n => (v : ℕ) < m)).card = m := by
  have : univ.filter (fun v : Fin n => (v : ℕ) < m) =
      (range m).attachFin (fun k hk => by simp at hk; omega) := by
    ext v; simp
  rw [this, card_attachFin, card_range]

open Classical in
theorem deg_eq_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = deg G v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, deg]
  congr 1; ext w; simp

theorem even_sum_deg (G : SimpleGraph (Fin n)) : Even (∑ v, deg G v) := by
  classical
  simp_rw [← deg_eq_degree]
  rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _

open Classical in
/-- Split the degree of `v` into neighbours below and at-or-above `m`. -/
theorem deg_split (G : SimpleGraph (Fin n)) (m : ℕ) (v : Fin n) :
    deg G v = ((univ.filter (fun w : Fin n => (w : ℕ) < m)).filter (G.Adj v)).card +
      ((univ.filter (fun w : Fin n => m ≤ (w : ℕ))).filter (G.Adj v)).card := by
  unfold deg
  rw [← card_filter_add_card_filter_not (s := univ.filter (G.Adj v)) (fun w : Fin n => (w : ℕ) < m)]
  congr 2 <;> ext w <;> simp [and_comm]

/-- Double counting edges between two vertex sets. -/
theorem sum_card_filter_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S T : Finset (Fin n)) :
    ∑ v ∈ S, (T.filter (G.Adj v)).card = ∑ w ∈ T, (S.filter (G.Adj w)).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

/-- **One improvement step** of the Tripathi–Venugopalan–West argument. -/
theorem step (hd : Antitone d) (heven : Even (∑ v, d v)) (hEG : EGCond d)
    {G : SimpleGraph (Fin n)} (hsub : Sub d G) {r : Fin n} (hpre : Pre d G r)
    (hdef : deg G r < d r) : Improves d G r := by
  classical
  have hfull : ∀ v : Fin n, (v : ℕ) < r → deg G r < deg G v := fun v hv => by
    rw [hpre v hv]; exact hdef.trans_le (hd (show v ≤ r from le_of_lt hv))
  -- Case 0
  by_cases c0 : ∃ k, k ≠ r ∧ deg G k < d k ∧ ¬ G.Adj r k
  · obtain ⟨k, h1, h2, h3⟩ := c0; exact op0 hsub hpre hdef h1 h2 h3
  push Not at c0
  have lateDef : ∀ k : Fin n, k ≠ r → deg G k < d k → (r : ℕ) < k := fun k hkr hk => by
    by_contra h
    have : (k : ℕ) < r := lt_of_le_of_ne (not_lt.1 h) fun e => hkr (Fin.ext e)
    have := hpre k this; omega
  -- Case 1
  by_cases c1 : ∃ i : Fin n, (i : ℕ) < r ∧ ¬ G.Adj r i
  · obtain ⟨i, hi, hri⟩ := c1
    obtain ⟨u, hiu, hru⟩ := exists_nbr_not G (hfull i hi)
    by_cases h2 : deg G r + 2 ≤ d r
    · exact op1a hsub hpre hi hri hiu hru h2
    · have h1 : deg G r + 1 = d r := by omega
      obtain ⟨k, hkr, hk⟩ : ∃ k, k ≠ r ∧ deg G k < d k := by
        by_contra! h
        have e3 : ∑ v ∈ univ.erase r, d v = ∑ v ∈ univ.erase r, deg G v :=
          sum_congr rfl fun v hv => le_antisymm (h v (ne_of_mem_erase hv)) (hsub v)
        have he := even_sum_deg G
        rw [← add_sum_erase _ _ (mem_univ r)] at he heven
        rw [e3, ← h1, show deg G r + 1 + ∑ v ∈ univ.erase r, deg G v =
          (deg G r + ∑ v ∈ univ.erase r, deg G v) + 1 by ring] at heven
        exact Nat.even_add_one.1 heven he
      exact op1b hsub hpre hi hri hiu hru h1 (lateDef k hkr hk) (c0 k hkr hk)
  push Not at c1
  have late : ∀ y : Fin n, y ≠ r → ¬ G.Adj r y → (r : ℕ) < y := fun y hyr hry => by
    by_contra h
    exact hry (c1 y (lt_of_le_of_ne (not_lt.1 h) fun e => hyr (Fin.ext e)))
  -- Case 4
  by_cases c4 : ∃ i j : Fin n, (i : ℕ) < r ∧ (j : ℕ) < r ∧ i ≠ j ∧ ¬ G.Adj i j
  · obtain ⟨i, j, hi, hj, hij, hn⟩ := c4
    obtain ⟨l, hil, hlr, hrl⟩ := exists_nbr_out G (c1 i hi).symm (hfull i hi)
    obtain ⟨m, hjm, hmr, hrm⟩ := exists_nbr_out G (c1 j hj).symm (hfull j hj)
    exact op4 hsub hpre hdef hi hj hij hn hil (late l hlr hrl) hrl hjm (late m hmr hrm)
  push Not at c4
  set A := univ.filter (fun v : Fin n => (v : ℕ) < r + 1) with hAdef
  have hAcard : A.card = r + 1 := card_filter_val_lt (by have := r.isLt; omega)
  have hdegk : ∀ k, deg G k = (univ.filter (G.Adj k)).card := fun k => by unfold deg; congr
  -- Case 3
  by_cases c3 : ∃ k : Fin n, (r : ℕ) < k ∧ (A.filter (G.Adj k)).card < min (d k) (r + 1)
  · obtain ⟨k, hk, hc⟩ := c3
    have hkr : k ≠ r := fun h => by rw [h] at hk; omega
    obtain ⟨x, hxA, hkx⟩ : ∃ x ∈ A, ¬ G.Adj k x := by
      by_contra! h
      rw [filter_true_of_mem h] at hc
      have := min_le_right (d k) (r + 1); omega
    have hxr1 : (x : ℕ) < r + 1 := (mem_filter.1 hxA).2
    by_cases hkd : deg G k < d k
    · have hrk := c0 k hkr hkd
      have hxr : (x : ℕ) < r :=
        lt_of_le_of_ne (by omega) fun e => hkx (Fin.ext e ▸ hrk.symm)
      obtain ⟨y, hxy, hyr, hry⟩ := exists_nbr_out G (c1 x hxr).symm (hfull x hxr)
      exact op3i hsub hpre hdef hk hrk hkd hxr hkx hxy (late y hyr hry) hry
    · have hkd' : deg G k = d k := le_antisymm (hsub k) (not_lt.1 hkd)
      obtain ⟨z, hkz, hz⟩ : ∃ z, G.Adj k z ∧ (r : ℕ) < z := by
        by_contra! h
        have hs : univ.filter (G.Adj k) ⊆ A.filter (G.Adj k) := fun z hz => by
          simp only [mem_filter, mem_univ, true_and, hAdef] at hz ⊢
          exact ⟨by have := h z hz; omega, hz⟩
        have := card_le_card hs
        have := min_le_left (d k) (r + 1)
        rw [hdegk] at hkd'; omega
      by_cases hrk : G.Adj r k
      · have hxr : (x : ℕ) < r :=
          lt_of_le_of_ne (by omega) fun e => hkx (Fin.ext e ▸ hrk.symm)
        obtain ⟨y, hxy, hyr, hry⟩ := exists_nbr_out G (c1 x hxr).symm (hfull x hxr)
        exact op3b hsub hpre hdef hk hrk hkz hz hxr hkx hxy (late y hyr hry) hry
      · exact op3a hsub hpre hdef hk hrk hkz hz
  push Not at c3
  -- Counting: no case applies, contradicting the Erdős–Gallai inequality at `r + 1`.
  exfalso
  set B := univ.filter (fun v : Fin n => r + 1 ≤ (v : ℕ)) with hBdef
  have hEG' := hEG (r + 1) (by have := r.isLt; omega)
  simp only [Nat.add_sub_cancel] at hEG'
  change ∑ v ∈ A, d v ≤ (r + 1) * r + ∑ k ∈ B, min (d k) (r + 1) at hEG'
  have hclique : ∀ v ∈ A, (A.filter (G.Adj v)).card = r := by
    intro v hv
    have hvA : (v : ℕ) < r + 1 := (mem_filter.1 hv).2
    have : A.filter (G.Adj v) = A.erase v := by
      ext w
      simp only [mem_filter, mem_erase, hAdef, mem_univ, true_and]
      constructor
      · rintro ⟨hw, hvw⟩; exact ⟨fun e => G.loopless.irrefl v (e ▸ hvw), hw⟩
      · rintro ⟨hwv, hw⟩
        refine ⟨hw, ?_⟩
        by_cases hvr : (v : ℕ) = r
        · rw [Fin.ext hvr]
          exact c1 w (lt_of_le_of_ne (by omega) fun e => hwv (Fin.ext (e.trans hvr.symm)))
        by_cases hwr : (w : ℕ) = r
        · rw [Fin.ext hwr]; exact (c1 v (by omega)).symm
        exact c4 v w (by omega) (by omega) (Ne.symm hwv)
    rw [this, card_erase_of_mem hv, hAcard]; rfl
  have hsplit : ∑ v ∈ A, deg G v =
      ∑ v ∈ A, (A.filter (G.Adj v)).card + ∑ k ∈ B, (A.filter (G.Adj k)).card := by
    rw [← sum_card_filter_adj G A B, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => deg_split G (r + 1) v
  rw [sum_congr rfl hclique, sum_const, hAcard, smul_eq_mul] at hsplit
  have hB : ∑ k ∈ B, min (d k) (r + 1) ≤ ∑ k ∈ B, (A.filter (G.Adj k)).card :=
    sum_le_sum fun k hk => c3 k (by have := (mem_filter.1 hk).2; omega)
  have hlt : ∑ v ∈ A, deg G v < ∑ v ∈ A, d v :=
    sum_lt_sum (fun v _ => hsub v) ⟨r, by simp [hAdef], hdef⟩
  omega

/-- Sufficiency: build realizations of longer and longer prefixes. -/
theorem exists_pre (hd : Antitone d) (heven : Even (∑ v, d v)) (hEG : EGCond d) :
    ∀ m ≤ n, ∃ G : SimpleGraph (Fin n), Sub d G ∧ Pre d G m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⊥, fun v => ?_, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    simp [deg]
  | succ m ih =>
    intro hm
    obtain ⟨G, hsub, hpre⟩ := ih (by omega)
    set r : Fin n := ⟨m, by omega⟩
    suffices H : ∀ t, ∀ G : SimpleGraph (Fin n), Sub d G → Pre d G m → d r - deg G r = t →
        ∃ G' : SimpleGraph (Fin n), Sub d G' ∧ Pre d G' (m + 1) from H _ G hsub hpre rfl
    intro t
    induction t using Nat.strong_induction_on with
    | _ t IH =>
      intro G hsub hpre ht
      by_cases hfull : deg G r = d r
      · refine ⟨G, hsub, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
        · exact hpre v hv
        · rw [show v = r from Fin.ext hv]; exact hfull
      · have hdef : deg G r < d r := lt_of_le_of_ne (hsub r) hfull
        obtain ⟨G', hsub', hpre', hinc⟩ := step hd heven hEG hsub (r := r) hpre hdef
        exact IH _ (by have := hsub' r; omega) G' hsub' hpre' rfl

/-- Necessity: the degrees of any graph satisfy the Erdős–Gallai inequalities. -/
theorem egCond_deg (G : SimpleGraph (Fin n)) : EGCond (deg G) := by
  classical
  intro k hk
  set L := univ.filter (fun v : Fin n => (v : ℕ) < k)
  set R := univ.filter (fun v : Fin n => k ≤ (v : ℕ))
  have hL : L.card = k := card_filter_val_lt hk
  have hsplit : ∑ v ∈ L, deg G v =
      ∑ v ∈ L, (L.filter (G.Adj v)).card + ∑ w ∈ R, (L.filter (G.Adj w)).card := by
    rw [← sum_card_filter_adj G L R, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => deg_split G k v
  have h1 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ k * (k - 1) := by
    calc ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ ∑ v ∈ L, (k - 1) := by
          refine sum_le_sum fun v hv => ?_
          calc (L.filter (G.Adj v)).card ≤ (L.erase v).card :=
                card_le_card fun w hw => by
                  simp only [mem_filter, mem_erase] at hw ⊢
                  exact ⟨fun e => G.loopless.irrefl v (e ▸ hw.2), hw.1⟩
            _ = k - 1 := by rw [card_erase_of_mem hv, hL]
      _ = k * (k - 1) := by rw [sum_const, hL, smul_eq_mul]
  have h2 : ∑ w ∈ R, (L.filter (G.Adj w)).card ≤ ∑ w ∈ R, min (deg G w) k := by
    refine sum_le_sum fun w _ => le_min ?_ ?_
    · rw [deg]; exact card_le_card fun x hx => by simp at hx ⊢; exact hx.2
    · rw [← hL]; exact card_le_card (filter_subset _ _)
  show ∑ v ∈ L, deg G v ≤ k * (k - 1) + ∑ w ∈ R, min (deg G w) k
  omega

/-- **Erdős–Gallai theorem.** A non-increasing sequence `d₀ ≥ d₁ ≥ ⋯ ≥ dₙ₋₁` of natural numbers is
the degree sequence of a simple graph on `n` vertices iff its sum is even and for every `k ≤ n`,
`∑_{i < k} dᵢ ≤ k (k - 1) + ∑_{i ≥ k} min dᵢ k`. -/
theorem erdos_gallai (d : Fin n → ℕ) (hd : Antitone d) :
    (∃ G : SimpleGraph (Fin n), ∀ v, deg G v = d v) ↔ Even (∑ v, d v) ∧ EGCond d := by
  constructor
  · rintro ⟨G, hG⟩
    have hfun : deg G = d := funext hG
    exact ⟨hfun ▸ even_sum_deg G, hfun ▸ egCond_deg G⟩
  · rintro ⟨heven, hEG⟩
    obtain ⟨G, hsub, hpre⟩ := exists_pre hd heven hEG n le_rfl
    exact ⟨G, fun v => hpre v v.isLt⟩

/-- The same statement with Mathlib's `SimpleGraph.degree`. -/
theorem erdos_gallai' (d : Fin n → ℕ) (hd : Antitone d) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ∀ v, G.degree v = d v) ↔
      Even (∑ v, d v) ∧ EGCond d := by
  rw [← erdos_gallai d hd]
  constructor
  · rintro ⟨G, _, hG⟩; exact ⟨G, fun v => by rw [← deg_eq_degree]; exact hG v⟩
  · rintro ⟨G, hG⟩
    classical
    exact ⟨G, inferInstance, fun v => by rw [deg_eq_degree]; exact hG v⟩

end ErdosGallai
