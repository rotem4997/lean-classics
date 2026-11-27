# A short proof of Conjecture 1.19 (Mandal–Mohan)

Rotem Ashkenazi, written with Claude.

**This proof is checked in Lean 4 with Mathlib:** `LeanClassics/FibHarmonic.lean`, theorem
`FibHarmonic.conjecture_1_19`. It depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. The Lean proof uses `Nat.fib_gcd` and Bertrand's postulate
(`Nat.exists_prime_lt_and_le_two_mul`).

**Prior-art check (28 Nov 2026).** arXiv:2611.32519 is at v1, posted 24 Nov 2026. Web searches
find no follow-up paper and no OEIS note that resolves Conjecture 1.19. The closest OEIS entries,
A250743 and A250744, list the numerators and denominators for `k = 1`.

**Conjecture 1.19** (arXiv:2611.32519). Let `k ≥ 3`. Then
`n^k / (1/F_1^k + ⋯ + 1/F_n^k)` is an integer if and only if `n = 1, 2`.

Write `S = S_{n,k} = Σ_{i≤n} 1/F_i^k = U/V` in lowest terms. As in the paper, `n^k/S ∈ ℕ` if and only if
`U | n^k`. Since `F_1 = 1`, we have `S ≥ 1`, so `U = S·V ≥ V`.

## Lemma (isolated indices)

Call `m ≤ n` *isolated* if `gcd(i, m) ≤ 2` for every `i ≤ n` with `i ≠ m`. If `m` is isolated,
then `F_m^k | V`.

**Proof.** For `i ≠ m`, we have `gcd(F_i, F_m) = F_{gcd(i,m)} = 1`, because `F_1 = F_2 = 1`. So
`T = S − 1/F_m^k` has a denominator coprime to `F_m`. Write `T = a/b`. Then
`S = (a·F_m^k + b) / (b·F_m^k)`, and the numerator is coprime to `F_m`. ∎

Distinct isolated indices `m ≠ m'` have `gcd(F_m, F_{m'}) = 1`. So
`∏_{m isolated} F_m^k` divides `V`.

**Examples.** Every prime `p` with `n/2 < p ≤ n` is isolated, since its only multiple in `[1, n]` is
`p`. By Bertrand's postulate such a prime exists for every `n ≥ 2`. Also `m = 4` is isolated for
`n ≤ 7`.

## Proof of the conjecture (in fact for every `k ≥ 1`, except `(n, k) = (3, 2)`)

The case `n ≥ 3` splits as follows.

* **`n ≥ 15`.** Take a prime `p ∈ (n/2, n]`. Then `p ≥ 8`. Since `F_j > 2j` for `j ≥ 8`, we get
  `F_p > 2p > n`. So `U ≥ V ≥ F_p^k > n^k`, and `U ∤ n^k`.
* **`4 ≤ n ≤ 14`.** Take the product of `F_m` over a few isolated `m`. It exceeds `n`:

  | `n` | isolated `m` | product |
  |---|---|---|
  | 4 | 3, 4 | `2·3 = 6` |
  | 5 | 3, 4, 5 | `2·3·5 = 30` |
  | 6 | 4, 5 | `3·5 = 15` |
  | 7 | 4, 5, 7 | `3·5·13` |
  | 8, 9 | 5, 7 | `5·13 = 65` |
  | 10 | 7 | `13` |
  | 11–13 | 7, 11 | `13·89` |
  | 14 | 11, 13 | `89·233` |

  For example, at `n = 6` the index 4 is isolated: `gcd(4, 6) = 2` and `gcd(4, 2) = 2`. Again
  `U ≥ V > n^k`.
* **`n = 3`.** Here `S = 2 + 2^{−k}`, so `U = 2^{k+1} + 1`. If `U | 3^k`, then `2^{k+1} + 1 = 3^j`.
  For `k ≥ 3` this gives `3^j ≡ 1 (mod 16)`, so `4 | j`. Then `80 = 3⁴ − 1` divides `3^j − 1 = 2^{k+1}`,
  which is impossible. The case `k = 2` (`U = 9`) is the known exception in Theorem 1.18(2).

So `n^k/S ∈ ℕ` only for `n = 1, 2`, for every `k ≥ 3`. ∎

The argument also reproves Theorem 1.18. Its only inputs are `gcd(F_a, F_b) = F_{gcd(a,b)}` and
Bertrand's postulate, both of which are in Mathlib.

`c119.py` checks the claims numerically for `n ≤ 300`, `1 ≤ k ≤ 8`:

* the only integer case with `n ≥ 3` is `(n, k) = (3, 2)`;
* `F_p^k` divides the reduced denominator;
* the reduced numerator is at least `F_p^k`.
