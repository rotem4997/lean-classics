import FormalConjectures.Wikipedia.RowlandSequence

/-!
# Rowland's theorem

Let `a(1) = 7` and `a(n) = a(n - 1) + gcd(n, a(n - 1))`. Rowland (2008) proved that every
difference `a(n) - a(n - 1)` with `n ≥ 2` is `1` or a prime.

## Proof

Suppose `a(N) = 3N` with `N ≥ 2`, and let `p` be the least prime factor of `2N - 1`.

* For `N + j` with `2j + 1 < p`, the sequence has grown by one at each step, so
  `a(N + j - 1) = 2N - 1 + (N + j)`, and
  `gcd(N + j, a(N + j - 1)) = gcd(N + j, 2N - 1)`. That gcd divides
  `2(N + j) - (2N - 1) = 2j + 1 < p`, and also `2N - 1`, so it is `1`.
* At `j = (p - 1) / 2` the same gcd divides `2j + 1 = p`, and `p` divides both numbers,
  so the increment is `p`, and `a(N + j) = 3(N + j)` again.

Since `a(3) = 9 = 3 · 3`, the whole sequence is covered by these runs.

The main theorem `RowlandSequence.rowlandDiff_eq_one_or_prime` has exactly the type of
`RowlandSequence.rowland_diff_eq_one_or_prime` in Google DeepMind's formal-conjectures
repository (`FormalConjectures/Wikipedia/RowlandSequence.lean`).

## Reference

* E. S. Rowland, *A natural prime-generating recurrence*, J. Integer Seq. 11 (2008),
  Article 08.2.8. [arXiv:0710.3217](https://arxiv.org/abs/0710.3217)
-/

namespace RowlandSequence

local notation "a" => rowlandSeq

lemma seq_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = a n + Nat.gcd (n + 1) (a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- A common divisor of `c` and a number `< c.minFac` is `1`. -/
lemma eq_one_of_dvd_of_lt_minFac {c g b : ℕ} (hgc : g ∣ c) (hgb : g ∣ b) (hb : 0 < b)
    (hlt : b < c.minFac) : g = 1 := by
  by_contra hg
  have hq := Nat.minFac_prime hg
  have h1 : c.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd g).trans hgc)
  have h2 : g.minFac ≤ b :=
    (Nat.minFac_le (Nat.pos_of_ne_zero fun h => by simp [h] at hgb; omega)).trans
      (Nat.le_of_dvd hb hgb)
  omega

/-- `gcd(N + j, 3N + j - 1) = gcd(N + j, 2N - 1)`, and any common divisor divides `2j + 1`. -/
lemma gcd_step {N j : ℕ} (hN : 1 ≤ N) :
    Nat.gcd (N + j) (3 * N + j - 1) = Nat.gcd (N + j) (2 * N - 1) := by
  have : 3 * N + j - 1 = (2 * N - 1) + (N + j) := by omega
  rw [this, Nat.gcd_add_self_right]

lemma gcd_dvd_odd {N j : ℕ} (hN : 1 ≤ N) :
    Nat.gcd (N + j) (2 * N - 1) ∣ 2 * j + 1 := by
  have h1 : Nat.gcd (N + j) (2 * N - 1) ∣ 2 * (N + j) :=
    (Nat.gcd_dvd_left _ _).mul_left 2
  have h2 := Nat.gcd_dvd_right (N + j) (2 * N - 1)
  have := Nat.dvd_sub h1 h2
  rwa [show 2 * (N + j) - (2 * N - 1) = 2 * j + 1 by omega] at this

/-- Rowland's lemma, first part: starting from `a N = 3N`, the sequence increases by `1`
as long as `2j + 1 < p`, where `p` is the least prime factor of `2N - 1`. -/
lemma run_of_ones {N : ℕ} (hN : 2 ≤ N) (ha : a N = 3 * N) :
    ∀ j, 2 * j + 1 < (2 * N - 1).minFac → a (N + j) = 3 * N + j := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa using ha
  | succ j ih =>
    intro hj
    rw [← add_assoc, seq_succ (by omega), ih (by omega)]
    have hg : Nat.gcd (N + j + 1) (3 * N + j) = 1 := by
      have := gcd_step (N := N) (j := j + 1) (by omega)
      rw [show 3 * N + (j + 1) - 1 = 3 * N + j by omega, ← add_assoc] at this
      rw [this]
      exact eq_one_of_dvd_of_lt_minFac (Nat.gcd_dvd_right _ _)
        (by simpa [add_assoc] using gcd_dvd_odd (N := N) (j := j + 1) (by omega)) (by omega) hj
    omega

/-- Rowland's lemma, second part: at `j = (p - 1) / 2` the increment is `p` and
`a (N + j) = 3 (N + j)` again. -/
lemma prime_step {N : ℕ} (hN : 2 ≤ N) (ha : a N = 3 * N) :
    let p := (2 * N - 1).minFac
    let J := (p - 1) / 2
    a (N + J) = a (N + J - 1) + p ∧ a (N + J) = 3 * (N + J) ∧ 1 ≤ J := by
  intro p J
  have hc : 2 * N - 1 ≠ 1 := by omega
  have hp : p.Prime := Nat.minFac_prime hc
  have hodd : p ≠ 2 := by
    intro h2
    have hd : p ∣ 2 * N - 1 := Nat.minFac_dvd _
    rw [h2] at hd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hodd
  have hJ : 2 * J + 1 = p := by omega
  have hJ1 : 1 ≤ J := by omega
  have hprev : a (N + (J - 1)) = 3 * N + (J - 1) := run_of_ones hN ha (J - 1) (by omega)
  have hidx : N + J = N + (J - 1) + 1 := by omega
  have hgcd : Nat.gcd (N + J) (a (N + (J - 1))) = p := by
    rw [hprev, show 3 * N + (J - 1) = 3 * N + J - 1 by omega, gcd_step (by omega)]
    have hd : Nat.gcd (N + J) (2 * N - 1) ∣ p := hJ ▸ gcd_dvd_odd (by omega)
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · -- `p` divides `N + J`, so the gcd is not `1`
      have hpc : p ∣ 2 * N - 1 := Nat.minFac_dvd _
      have hp2 : p ∣ 2 * (N + J) := by
        have : 2 * (N + J) = (2 * N - 1) + p := by omega
        rw [this]; exact dvd_add hpc dvd_rfl
      have hpm : p ∣ N + J :=
        ((Nat.Prime.dvd_mul hp).mp hp2).resolve_left fun h2 =>
          hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      have := Nat.dvd_gcd hpm hpc
      rw [h] at this
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    · exact h
  have hstep : a (N + J) = a (N + (J - 1)) + p := by
    rw [hidx, seq_succ (by omega), ← hidx, hgcd]
  refine ⟨by rw [hstep, show N + J - 1 = N + (J - 1) by omega], ?_, hJ1⟩
  rw [hstep, hprev]
  omega

/-- Everything is fine up to index `N`, and `a N = 3N`. -/
def Good (N : ℕ) : Prop :=
  2 ≤ N ∧ a N = 3 * N ∧ ∀ n, 2 ≤ n → n ≤ N → rowlandDiff n = 1 ∨ (rowlandDiff n).Prime

lemma good_three : Good 3 := by
  refine ⟨by norm_num, by decide, fun n hn hn3 => Or.inl ?_⟩
  interval_cases n <;> decide

lemma good_step {N : ℕ} (hG : Good N) : ∃ N' > N, Good N' := by
  obtain ⟨hN, ha, hdiff⟩ := hG
  obtain ⟨hstep, ha', hJ⟩ := prime_step hN ha
  set p := (2 * N - 1).minFac with hp_def
  set J := (p - 1) / 2 with hJ_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hJp : 2 * (J - 1) + 1 < p := by
    have := hp.two_le
    omega
  refine ⟨N + J, by omega, by omega, ha', fun n hn hnN => ?_⟩
  by_cases hle : n ≤ N
  · exact hdiff n hn hle
  obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
  by_cases hjJ : j = J
  · subst hjJ
    right
    rw [rowlandDiff, hstep]
    simpa using hp
  · left
    have h1 := run_of_ones hN ha j (by omega)
    have h2 := run_of_ones hN ha (j - 1) (by omega)
    rw [rowlandDiff, show N + j - 1 = N + (j - 1) by omega, h1, h2]
    omega

lemma exists_good (k : ℕ) : ∃ N, k ≤ N ∧ Good N := by
  induction k with
  | zero => exact ⟨3, by omega, good_three⟩
  | succ k ih =>
    obtain ⟨N, hkN, hG⟩ := ih
    by_cases h : k + 1 ≤ N
    · exact ⟨N, h, hG⟩
    · obtain ⟨N', hN', hG'⟩ := good_step hG
      exact ⟨N', by omega, hG'⟩

/-- **Rowland's theorem** (2008). -/
theorem rowlandDiff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  obtain ⟨N, hnN, -, -, hG⟩ := exists_good n
  exact hG n hn hnN



end RowlandSequence

namespace RowlandSequence

/-- Submission for isitsolved.com (proof by Rotem Ashkenazi, written with Claude). -/
theorem solution : type_of% @RowlandSequence.rowland_diff_eq_one_or_prime := @rowlandDiff_eq_one_or_prime

end RowlandSequence
