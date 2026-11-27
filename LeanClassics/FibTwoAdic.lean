import Mathlib

/-!
# A 2-adic restriction on prime factors of `A = {n ≥ 2 : n ∣ F_{n+2} - 1}`

Let `n` satisfy `n ∣ F_{n+2} - 1`, and suppose `n ≡ 1, 3 (mod 8)` or `n ≡ 2 (mod 4)`. Then every
prime `p ∣ n` divides some `F_a` with `a > 0` and `4 ∤ a`. Equivalently, the rank of apparition
`z(p)` has `ν₂(z(p)) ≤ 1`.

As a consequence, `3`, `7`, `23`, `43` and `47` never divide such `n`.

Proof idea. Write `F_{n+2} - 1 = F_a · L_b`, where `L_b = F_{b-1} + F_{b+1}` is a Lucas number, `b` is
odd, and `a` is odd or `≡ 2 (mod 4)`. Then use `L_b ∣ F_{2b}`, where `2b ≡ 2 (mod 4)`.

Context: Mandal–Mohan, *Integral Means of Fibonacci Numbers* (arXiv:2611.32519), Question 1.20.
-/

namespace FibTwoAdic

open Nat

/-- Cassini's identity at odd and even indices, stated in `ℕ`. -/
theorem cassini (k : ℕ) :
    fib (2 * k + 1) ^ 2 = fib (2 * k) * fib (2 * k + 2) + 1 ∧
    fib (2 * k + 2) ^ 2 + 1 = fib (2 * k + 1) * fib (2 * k + 3) := by
  induction k with
  | zero => simp [fib_add_two]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e3 : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := fib_add_two
    have e4 : fib (2 * k + 4) = fib (2 * k + 2) + fib (2 * k + 3) := fib_add_two
    have e5 : fib (2 * k + 5) = fib (2 * k + 3) + fib (2 * k + 4) := fib_add_two
    have a1 : fib (2 * (k + 1) + 1) = fib (2 * k + 3) := by ring_nf
    have a0 : fib (2 * (k + 1)) = fib (2 * k + 2) := by ring_nf
    have a2 : fib (2 * (k + 1) + 2) = fib (2 * k + 4) := by ring_nf
    have a3 : fib (2 * (k + 1) + 3) = fib (2 * k + 5) := by ring_nf
    rw [a1, a0, a2, a3]
    constructor
    · rw [e4, e3]; rw [e3] at h2; nlinarith [h2]
    · rw [e5, e4, e3]; rw [e3] at h2; nlinarith [h2]

/-- `F_{4k+3} = F_{2k+2} · L_{2k+1} + 1`. -/
theorem id1 (k : ℕ) :
    fib (4 * k + 3) = fib (2 * k + 2) * (fib (2 * k) + fib (2 * k + 2)) + 1 := by
  have h := fib_two_mul_add_one (2 * k + 1)
  have e : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by ring
  rw [e] at h
  rw [h, show 2 * k + 1 + 1 = 2 * k + 2 by ring, (cassini k).1]
  ring

/-- `F_{4k+1} = F_{2k} · L_{2k+1} + 1`. -/
theorem id2 (k : ℕ) :
    fib (4 * k + 1) = fib (2 * k) * (fib (2 * k) + fib (2 * k + 2)) + 1 := by
  have h := fib_two_mul_add_one (2 * k)
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring] at h
  rw [h, (cassini k).1]
  ring

/-- `F_{4k+4} = F_{2k+3} · L_{2k+1} + 1`. -/
theorem id3 (k : ℕ) :
    fib (4 * k + 4) = fib (2 * k + 3) * (fib (2 * k) + fib (2 * k + 2)) + 1 := by
  have h := fib_add (2 * k + 1) (2 * k + 2)
  rw [show 2 * k + 1 + (2 * k + 2) + 1 = 4 * k + 4 by ring,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 3 by ring] at h
  have e3 : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := fib_add_two
  have e2 : fib (2 * k + 2) = fib (2 * k) + fib (2 * k + 1) := fib_add_two
  have c := (cassini k).1
  rw [h, e3]
  rw [e2] at c ⊢
  nlinarith [c]

/-- `L_{2k+1} ∣ F_{4k+2}`. -/
theorem lucas_dvd (k : ℕ) : fib (2 * k) + fib (2 * k + 2) ∣ fib (4 * k + 2) := by
  have h := fib_add (2 * k) (2 * k + 1)
  rw [show 2 * k + (2 * k + 1) + 1 = 4 * k + 2 by ring,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h
  exact ⟨fib (2 * k + 1), by rw [h]; ring⟩

/-- If `p` divides `F_a · L_{2k+1}`, where `a` is positive and `4 ∤ a`, then `p` divides
some `F_c` with `c > 0` and `4 ∤ c`. -/
theorem key {p a k : ℕ} (hp : p.Prime) (ha : 0 < a) (ha4 : a % 4 ≠ 0)
    (h : p ∣ fib a * (fib (2 * k) + fib (2 * k + 2))) :
    ∃ c, 0 < c ∧ c % 4 ≠ 0 ∧ p ∣ fib c := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact ⟨a, ha, ha4, h⟩
  · exact ⟨4 * k + 2, by omega, by omega, dvd_trans h (lucas_dvd k)⟩

/-- **Main theorem.** Let `n ∣ F_{n+2} - 1` with `n ≡ 1, 3 (mod 8)` or `n ≡ 2 (mod 4)`. Then
every prime factor `p` of `n` divides some `F_c` with `c > 0` and `4 ∤ c`; that is,
`ν₂(z(p)) ≤ 1`. -/
theorem two_adic {n p : ℕ} (hA : n ∣ fib (n + 2) - 1)
    (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 4 = 2) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ c, 0 < c ∧ c % 4 ≠ 0 ∧ p ∣ fib c := by
  have hpA := dvd_trans hpn hA
  rcases hn with h | h | h
  · -- n = 4k + 1 with k = 2j
    obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 1 := ⟨n / 8, by omega⟩
    have e := id1 (2 * j)
    rw [show 4 * (2 * j) + 3 = 8 * j + 1 + 2 by ring] at e
    rw [e, Nat.add_sub_cancel] at hpA
    exact key hp (by omega) (by omega) hpA
  · -- n = 8j + 3, so n + 2 = 4(2j+1) + 1
    obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 3 := ⟨n / 8, by omega⟩
    have e := id2 (2 * j + 1)
    rw [show 4 * (2 * j + 1) + 1 = 8 * j + 3 + 2 by ring] at e
    rw [e, Nat.add_sub_cancel] at hpA
    exact key hp (by omega) (by omega) hpA
  · -- n = 4k + 2, so n + 2 = 4k + 4
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    have e := id3 k
    rw [show 4 * k + 4 = 4 * k + 2 + 2 by ring] at e
    rw [e, Nat.add_sub_cancel] at hpA
    exact key hp (by omega) (by omega) hpA

/-- Exclusion criterion. Suppose `p ∣ F_M`, and `p` divides no `F_d` with `d ∣ M` and `4 ∤ d`.
Then `p` cannot divide an `n` covered by `two_adic`. -/
theorem not_dvd_of_rank {n p M : ℕ} (hA : n ∣ fib (n + 2) - 1)
    (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 4 = 2) (hp : p.Prime) (hM : p ∣ fib M)
    (hbad : ∀ d ∈ Nat.divisors M, d % 4 ≠ 0 → ¬ p ∣ fib d) (hM0 : M ≠ 0) : ¬ p ∣ n := by
  intro hpn
  obtain ⟨c, hc0, hc4, hc⟩ := two_adic hA hn hp hpn
  have hg : p ∣ fib (Nat.gcd c M) := by
    rw [fib_gcd]; exact Nat.dvd_gcd hc hM
  refine hbad (Nat.gcd c M) (Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hM0⟩) ?_ hg
  intro h4
  have : 4 ∣ c := dvd_trans (Nat.dvd_of_mod_eq_zero h4) (Nat.gcd_dvd_left c M)
  omega

/-- The primes `3, 7, 23, 43, 47` (each with `4 ∣ z(p)`) never divide such `n`. -/
theorem small_primes {n : ℕ} (hA : n ∣ fib (n + 2) - 1)
    (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 4 = 2) :
    ¬ 3 ∣ n ∧ ¬ 7 ∣ n ∧ ¬ 23 ∣ n ∧ ¬ 43 ∣ n ∧ ¬ 47 ∣ n := by
  refine ⟨not_dvd_of_rank (M := 4) hA hn (by norm_num) (by decide) (by decide) (by norm_num),
    not_dvd_of_rank (M := 8) hA hn (by norm_num) (by decide) (by decide) (by norm_num),
    not_dvd_of_rank (M := 24) hA hn (by norm_num) (by decide) (by decide) (by norm_num),
    not_dvd_of_rank (M := 44) hA hn (by norm_num) (by decide) (by decide) (by norm_num),
    not_dvd_of_rank (M := 16) hA hn (by norm_num) (by decide) (by decide) (by norm_num)⟩

end FibTwoAdic

