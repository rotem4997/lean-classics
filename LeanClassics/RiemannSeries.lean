import Mathlib

/-!
# The Riemann series theorem

If a real series converges but not absolutely, then for every real `c` some rearrangement of it
converges to `c` (`RiemannSeries.exists_perm_tendsto`).

Proof: the greedy rearrangement. Enumerate the nonnegative terms and the negative terms with
`Nat.nth`; take the next nonnegative term while the running sum is `≤ c`, otherwise the next
negative term. Both kinds of terms have divergent sums, so both counters go to infinity (giving a
bijection), and since the terms tend to `0` the running sum is eventually trapped within `ε` of `c`.

Part of `lean-classics` by Rotem Ashkenazi, written with Claude under his direction.
-/

open Finset Filter Topology

namespace RiemannSeries

variable (a : ℕ → ℝ)

/-- Reindexing: summing `g` over `i < n`, where `g` agrees with `a` on `P` and vanishes off `P`,
is summing `a` over the first `count P n` elements of `P`. -/
theorem sum_range_eq_sum_nth (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ)
    (hP : ∀ i, P i → g i = a i) (hnP : ∀ i, ¬ P i → g i = 0) (n : ℕ) :
    ∑ i ∈ range n, g i = ∑ k ∈ range (Nat.count P n), a (Nat.nth P k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.count_succ]
    by_cases h : P n
    · simp [h, sum_range_succ, Nat.nth_count h, hP n h]
    · simp [h, hnP n h]

/-- For a conditionally convergent series, the positive parts have unbounded partial sums. -/
theorem pos_unbounded {L : ℝ} (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
    (habs : ¬ Summable (fun n => |a n|)) (B : ℝ) :
    ∃ n, B < ∑ i ∈ range n, max (a i) 0 := by
  by_contra! h
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ha).bddBelow
  have hp : Summable (fun i => max (a i) 0) :=
    summable_of_sum_range_le (fun _ => le_max_right _ _) h
  have hq : Summable (fun i => -min (a i) 0) := by
    refine summable_of_sum_range_le (c := B - C) (fun i => by simp) fun n => ?_
    have h1 : ∑ i ∈ range n, -min (a i) 0 =
        ∑ i ∈ range n, max (a i) 0 - ∑ i ∈ range n, a i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (a i) 0 with h | h <;> simp [h]
    have h2 := hC ⟨n, rfl⟩
    rw [h1]; linarith [h n]
  apply habs
  refine (hp.add hq).congr fun i => ?_
  rcases le_total (a i) 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]

/-- The `k`-th nonnegative term. -/
noncomputable def pos (k : ℕ) : ℝ := a (Nat.nth (fun i => 0 ≤ a i) k)

/-- The `k`-th negative term. -/
noncomputable def neg (k : ℕ) : ℝ := a (Nat.nth (fun i => a i < 0) k)

/-- Sum of the first `s.1` nonnegative terms and the first `s.2` negative terms. -/
noncomputable def F (s : ℕ × ℕ) : ℝ :=
  ∑ k ∈ range s.1, pos a k + ∑ k ∈ range s.2, neg a k

variable (c : ℝ)

/-- The greedy state: how many nonnegative / negative terms have been used after `n` steps.
Take the next nonnegative term while the running sum is `≤ c`, otherwise the next negative term. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if F a (st n) ≤ c then ((st n).1 + 1, (st n).2) else ((st n).1, (st n).2 + 1)

/-- The rearrangement. -/
noncomputable def σ (n : ℕ) : ℕ :=
  if F a (st a c n) ≤ c then Nat.nth (fun i => 0 ≤ a i) (st a c n).1
  else Nat.nth (fun i => a i < 0) (st a c n).2

theorem F_succ (n : ℕ) : F a (st a c (n + 1)) =
    F a (st a c n) + if F a (st a c n) ≤ c then pos a (st a c n).1 else neg a (st a c n).2 := by
  simp only [st]
  split_ifs <;> simp [F, sum_range_succ] <;> ring

theorem sum_σ (n : ℕ) : ∑ i ∈ range n, a (σ a c i) = F a (st a c n) := by
  induction n with
  | zero => simp [st, F]
  | succ n ih =>
    rw [sum_range_succ, ih, F_succ, σ]
    split_ifs <;> rfl

theorem fst_mono : Monotone fun n => (st a c n).1 :=
  monotone_nat_of_le_succ fun n => by simp only [st]; split_ifs <;> simp

theorem snd_mono : Monotone fun n => (st a c n).2 :=
  monotone_nat_of_le_succ fun n => by simp only [st]; split_ifs <;> simp

/-- A counter that starts at `0`, moves by steps of `0` or `1` and is unbounded takes the step
`m → m + 1` at some time. -/
theorem exists_step (f : ℕ → ℕ) (h0 : f 0 = 0) (hstep : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1)
    (hunb : ∀ M, ∃ n, M ≤ f n) (m : ℕ) : ∃ n, f n = m ∧ f (n + 1) = m + 1 := by
  classical
  have hex : ∃ n, m < f n := hunb (m + 1)
  set n₀ := Nat.find hex
  have hn₀ : m < f n₀ := Nat.find_spec hex
  have hpos : n₀ ≠ 0 := by intro h; rw [h, h0] at hn₀; omega
  obtain ⟨n, hn⟩ : ∃ n, n₀ = n + 1 := ⟨n₀ - 1, by omega⟩
  have hlt : ¬ m < f n := Nat.find_min hex (by omega)
  rw [hn] at hn₀
  refine ⟨n, ?_, ?_⟩ <;> rcases hstep n with h | h <;> omega

section Conditional

variable {a} {L : ℝ} (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 L))
  (habs : ¬ Summable (fun n => |a n|))
include ha habs

theorem neg_unbounded (B : ℝ) : ∃ n, ∑ i ∈ range n, min (a i) 0 < B := by
  have ha' : Tendsto (fun n => ∑ i ∈ range n, -a i) atTop (𝓝 (-L)) := by
    simpa [sum_neg_distrib] using ha.neg
  obtain ⟨n, hn⟩ := pos_unbounded (fun i => -a i) ha' (by simpa using habs) (-B)
  refine ⟨n, ?_⟩
  have : ∑ i ∈ range n, max (-a i) 0 = -∑ i ∈ range n, min (a i) 0 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [max_def, min_def]; split_ifs <;> linarith
  linarith

theorem infinite_pos : (Set.ofPred fun i => 0 ≤ a i).Infinite := by
  intro hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  obtain ⟨n, hn⟩ := pos_unbounded a ha habs (∑ i ∈ range (K + 1), max (a i) 0)
  have hz : ∀ i, K + 1 ≤ i → max (a i) 0 = 0 := fun i hi => by
    have : ¬ 0 ≤ a i := fun h => by have := hK h; omega
    simp; linarith
  have : ∑ i ∈ range n, max (a i) 0 ≤ ∑ i ∈ range (K + 1), max (a i) 0 := by
    rcases le_total n (K + 1) with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h)
        fun _ _ _ => le_max_right _ _
    · rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun i hi => hz i (mem_Ico.1 hi).1,
        add_zero]
  linarith

theorem infinite_neg : (Set.ofPred fun i => a i < 0).Infinite := by
  intro hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  obtain ⟨n, hn⟩ := neg_unbounded ha habs (∑ i ∈ range (K + 1), min (a i) 0)
  have hz : ∀ i, K + 1 ≤ i → min (a i) 0 = 0 := fun i hi => by
    have : ¬ a i < 0 := fun h => by have := hK h; omega
    simp; linarith
  have : ∑ i ∈ range (K + 1), min (a i) 0 ≤ ∑ i ∈ range n, min (a i) 0 := by
    rcases le_total n (K + 1) with h | h
    · rw [← sum_range_add_sum_Ico _ h]
      have := sum_nonpos (s := Ico n (K + 1)) fun i _ => min_le_right (a i) 0
      linarith
    · rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun i hi => hz i (mem_Ico.1 hi).1,
        add_zero]
  linarith

theorem pos_nonneg (k : ℕ) : 0 ≤ pos a k := Nat.nth_mem_of_infinite (infinite_pos ha habs) k

theorem neg_neg' (k : ℕ) : neg a k < 0 := Nat.nth_mem_of_infinite (infinite_neg ha habs) k

theorem posSum_unbounded (B : ℝ) (m₀ : ℕ) : ∃ m, m₀ ≤ m ∧ B < ∑ k ∈ range m, pos a k := by
  obtain ⟨n, hn⟩ := pos_unbounded a ha habs B
  rw [sum_range_eq_sum_nth a (fun i => 0 ≤ a i) _ (fun i h => max_eq_left h)
    (fun i h => max_eq_right (le_of_lt (not_le.1 h)))] at hn
  refine ⟨max m₀ (Nat.count (fun i => 0 ≤ a i) n), le_max_left _ _, hn.trans_le ?_⟩
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_right _ _))
    fun k _ _ => pos_nonneg ha habs k

theorem negSum_unbounded (B : ℝ) (m₀ : ℕ) : ∃ m, m₀ ≤ m ∧ ∑ k ∈ range m, neg a k < B := by
  obtain ⟨n, hn⟩ := neg_unbounded ha habs B
  rw [sum_range_eq_sum_nth a (fun i => a i < 0) _ (fun i h => min_eq_left h.le)
    (fun i h => min_eq_right (not_lt.1 h))] at hn
  refine ⟨max m₀ (Nat.count (fun i => a i < 0) n), le_max_left _ _, lt_of_le_of_lt ?_ hn⟩
  rw [← sum_range_add_sum_Ico _ (le_max_right m₀ _)]
  have := sum_nonpos (s := Ico (Nat.count (fun i => a i < 0) n)
    (max m₀ (Nat.count (fun i => a i < 0) n))) fun k _ => (neg_neg' ha habs k).le
  simp only [neg] at this ⊢
  linarith

/-- The running sum goes above `c` infinitely often. -/
theorem exists_gt (N : ℕ) : ∃ k, N ≤ k ∧ c < F a (st a c k) := by
  by_contra! h
  have hst : ∀ t, st a c (N + t) = ((st a c N).1 + t, (st a c N).2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, st, if_pos (h _ (by omega)), ih]
      simp [add_assoc]
  obtain ⟨m, hm, hB⟩ := posSum_unbounded ha habs (c - ∑ k ∈ range (st a c N).2, neg a k)
    (st a c N).1
  have := h (N + (m - (st a c N).1)) (by omega)
  rw [hst, F, show (st a c N).1 + (m - (st a c N).1) = m by omega] at this
  simp only at this
  linarith

/-- The running sum is `≤ c` infinitely often. -/
theorem exists_le (N : ℕ) : ∃ k, N ≤ k ∧ F a (st a c k) ≤ c := by
  by_contra! h
  have hst : ∀ t, st a c (N + t) = ((st a c N).1, (st a c N).2 + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, st, if_neg (not_le.2 (h _ (by omega))), ih]
      simp [add_assoc]
  obtain ⟨m, hm, hB⟩ := negSum_unbounded ha habs (c - ∑ k ∈ range (st a c N).1, pos a k)
    (st a c N).2
  have := h (N + (m - (st a c N).2)) (by omega)
  rw [hst, F, show (st a c N).2 + (m - (st a c N).2) = m by omega] at this
  simp only at this
  linarith

theorem fst_unbounded (M : ℕ) : ∃ n, M ≤ (st a c n).1 := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hle⟩ := exists_le c ha habs n
    refine ⟨k + 1, ?_⟩
    rw [st, if_pos hle]
    have := fst_mono a c hk
    simp only at this
    omega

theorem snd_unbounded (M : ℕ) : ∃ n, M ≤ (st a c n).2 := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hgt⟩ := exists_gt c ha habs n
    refine ⟨k + 1, ?_⟩
    rw [st, if_neg (not_le.2 hgt)]
    have := snd_mono a c hk
    simp only at this
    omega

theorem σ_injective : Function.Injective (σ a c) := by
  have hinj : ∀ n n', n < n' → σ a c n ≠ σ a c n' := by
    intro n n' hlt heq
    have h1 := fst_mono a c (Nat.succ_le_of_lt hlt)
    have h2 := snd_mono a c (Nat.succ_le_of_lt hlt)
    simp only [σ] at heq
    simp only [st] at h1 h2
    split_ifs at heq h1 h2 with hn hn' <;> simp only at h1 h2
    · have := Nat.nth_injective (infinite_pos ha habs) heq; omega
    · have hp := Nat.nth_mem_of_infinite (infinite_pos ha habs) (st a c n).1
      have hq := Nat.nth_mem_of_infinite (infinite_neg ha habs) (st a c n').2
      rw [heq] at hp; linarith
    · have hp := Nat.nth_mem_of_infinite (infinite_pos ha habs) (st a c n').1
      have hq := Nat.nth_mem_of_infinite (infinite_neg ha habs) (st a c n).2
      rw [heq] at hq; linarith
    · have := Nat.nth_injective (infinite_neg ha habs) heq; omega
  intro n n' h
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · exact absurd h (hinj _ _ hlt)
  · rfl
  · exact absurd h.symm (hinj _ _ hgt)

theorem σ_surjective : Function.Surjective (σ a c) := by
  intro x
  by_cases hx : 0 ≤ a x
  · obtain ⟨n, hn, hn1⟩ := exists_step (fun n => (st a c n).1) rfl
      (fun n => by simp only [st]; split_ifs <;> simp) (fst_unbounded c ha habs)
      (Nat.count (fun i => 0 ≤ a i) x)
    refine ⟨n, ?_⟩
    rw [st] at hn1
    split_ifs at hn1 with h
    · simp only [σ, if_pos h, hn]; exact Nat.nth_count hx
    · simp only at hn1; omega
  · obtain ⟨n, hn, hn1⟩ := exists_step (fun n => (st a c n).2) rfl
      (fun n => by simp only [st]; split_ifs <;> simp) (snd_unbounded c ha habs)
      (Nat.count (fun i => a i < 0) x)
    refine ⟨n, ?_⟩
    rw [st] at hn1
    split_ifs at hn1 with h
    · simp only at hn1; omega
    · simp only [σ, if_neg h, hn]; exact Nat.nth_count (not_le.1 hx)

theorem tendsto_F : Tendsto (fun n => F a (st a c n)) atTop (𝓝 c) := by
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ i ∈ range (n + 1), a i) atTop (𝓝 L) :=
      ha.comp (tendsto_add_atTop_nat 1)
    simpa [sum_range_succ] using h1.sub ha
  have hp0 : Tendsto (pos a) atTop (𝓝 0) :=
    ha0.comp (Nat.nth_strictMono (infinite_pos ha habs)).tendsto_atTop
  have hn0 : Tendsto (neg a) atTop (𝓝 0) :=
    ha0.comp (Nat.nth_strictMono (infinite_neg ha habs)).tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hp0 ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hn0 ε hε
  obtain ⟨T₁, hT₁⟩ := fst_unbounded c ha habs K₁
  obtain ⟨T₂, hT₂⟩ := snd_unbounded c ha habs K₂
  set T := max T₁ T₂
  have hbig : ∀ n, T ≤ n → K₁ ≤ (st a c n).1 ∧ K₂ ≤ (st a c n).2 := fun n hn =>
    ⟨hT₁.trans (fst_mono a c (le_of_max_le_left hn)),
      hT₂.trans (snd_mono a c (le_of_max_le_right hn))⟩
  -- one step keeps the running sum within `ε` of `c`
  have hkeep : ∀ n, T ≤ n → |F a (st a c n) - c| < ε → |F a (st a c (n + 1)) - c| < ε := by
    intro n hn h
    obtain ⟨b1, b2⟩ := hbig n hn
    have hp := hK₁ _ b1; have hq := hK₂ _ b2
    rw [Real.dist_eq, sub_zero] at hp hq
    have hp' := pos_nonneg ha habs (st a c n).1
    have hq' := neg_neg' ha habs (st a c n).2
    rw [abs_of_nonneg hp'] at hp; rw [abs_of_neg hq'] at hq
    rw [F_succ]
    rw [abs_sub_lt_iff] at h ⊢
    split_ifs with hc <;> constructor <;> linarith
  -- entering the window
  obtain ⟨k₁, hk₁, hle⟩ := exists_le c ha habs T
  classical
  have hex : ∃ k, k₁ ≤ k ∧ c < F a (st a c k) := exists_gt c ha habs k₁
  obtain ⟨k, ⟨hk, hgt⟩, hmin⟩ : ∃ k, (k₁ ≤ k ∧ c < F a (st a c k)) ∧
      ∀ m < k, ¬ (k₁ ≤ m ∧ c < F a (st a c m)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hne : k ≠ k₁ := by rintro rfl; linarith
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk'1 : k₁ ≤ k' := by omega
  have hle' : F a (st a c k') ≤ c := by
    by_contra h
    exact hmin k' (by omega) ⟨hk'1, not_le.1 h⟩
  have hent : |F a (st a c k) - c| < ε := by
    subst hk'
    rw [F_succ, if_pos hle'] at hgt ⊢
    have hp := hK₁ _ (hbig k' (by omega)).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos_nonneg ha habs _)] at hp
    rw [abs_sub_lt_iff]; constructor <;> linarith
  refine ⟨k, fun n hn => ?_⟩
  rw [Real.dist_eq]
  induction n, hn using Nat.le_induction with
  | base => exact hent
  | succ n hn ih => exact hkeep n (by omega) ih

/-- **Riemann series theorem** (Riemann rearrangement theorem). If a real series converges but
not absolutely, then for every real `c` some rearrangement of it converges to `c`. -/
theorem exists_perm_tendsto (c : ℝ) :
    ∃ e : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (e i)) atTop (𝓝 c) := by
  refine ⟨Equiv.ofBijective _ ⟨σ_injective c ha habs, σ_surjective c ha habs⟩, ?_⟩
  exact (tendsto_F c ha habs).congr fun n => (sum_σ a c n).symm

end Conditional

end RiemannSeries
