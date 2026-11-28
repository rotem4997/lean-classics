# Infinitely many odd n with n | Σ_{i≤n} F_{3i}³ (Remark 1.13 of Mandal–Mohan)

Rotem Ashkenazi, written with Claude.

**This is checked in Lean 4 with Mathlib:** `LeanClassics/FibCubes.lean`, theorem
`FibCubes.infinite_odd_dvd_sum_cubes`. It depends only on the axioms `propext`, `Classical.choice`
and `Quot.sound`. The Lean development includes a proof of Flynn-Connolly's congruence
`4p ∣ F_{2p} + 1` (`FibCubes.four_mul_dvd_fib_two_mul_add_one`), via Frobenius in `𝔽_p[√5]`, and
uses Mathlib's Dirichlet theorem. Nothing is assumed.

Mandal and Mohan (arXiv:2611.32519) give the odd examples `n = 39, 63, 69, 207, 279` with
`n | Σ_{i=1}^n F_{3i}³`. In Remark 1.13 they write that they do not know whether there are
infinitely many such odd `n`. There are.

## Theorem

Let `n > 1` be odd with `5 ∤ n`, and let `π(n)` be its Pisano period. Suppose `π(n) | n + 1` and
`3 ∤ π(n)`. Then `n | Σ_{i=1}^{n} F_{3i}³`.

**Proof.** Write `π = π(n)` and `n + 1 = tπ`.

1. *Drop the last term.* Since `π | n+1`, we have `F_{3(n+1)} ≡ F_0 = 0 (mod n)`. So
   `Σ_{i=1}^{n} ≡ Σ_{i=1}^{n+1}`.
2. *Split into periods.* The `n+1` values of `i` form `t` blocks of `π` consecutive integers. Since
   `3 ∤ π`, within each block `3i` runs over all residues mod `π`. So each block sum is
   `≡ Σ_{j=0}^{π−1} F_j³ (mod n)`.
3. *A full period sums to 0.* The identity `10·Σ_{j=1}^{M} F_j³ = F_{3M+2} + (−1)^{M+1}·6F_{M−1} + 5`
   holds for all `M ≥ 1`. Take `M = π − 1`, which is odd because `π` is even for `n > 2`. Then
   `F_{3π−1} ≡ F_{−1} = 1` and `F_{π−2} ≡ F_{−2} = −1`. So
   `10·Σ_{j=0}^{π−1} F_j³ ≡ 1 − 6 + 5 = 0 (mod n)`.
   Since `gcd(n, 10) = 1`, the block sum is `≡ 0`. ∎

## Corollary (an infinite family)

Let `p` be a prime with `p ≡ 2 (mod 3)` and `p ≡ ±2 (mod 5)`, that is, `p ≡ 17` or `23 (mod 30)`.
Then `n = F_{2p}` is odd and `n | Σ_{i=1}^{n} F_{3i}³`. By Dirichlet's theorem there are infinitely
many such `p`, so there are infinitely many such odd `n`.

**Proof.** Check the hypotheses of the Theorem for `m = 2p`.

* *`F_m` is odd and `5 ∤ F_m`.* This holds because `3 ∤ m` and `5 ∤ m`.
* *`π(F_m) | 2m`.* Since `m` is even, `Q^m ≡ F_{m−1}·I (mod F_m)` and Cassini gives
  `F_{m−1}² ≡ 1`. Hence `Q^{2m} ≡ I`.
* *`3 ∤ π(F_m)`.* This follows because `3 ∤ 2m = 4p`.
* *`π(F_m) | F_m + 1`.* Flynn-Connolly (arXiv:2504.09938, Theorem 2) shows `F_{2p} ≡ −1 (mod 4p)`
  for these `p`. This is also Mandal–Mohan Theorem 1.26. So `2m = 4p | F_m + 1`. ∎

**Checks.**

* The closed-form test (`cubesfast.py`) agrees with brute force (`cubes.c`) for all odd
  `n ≤ 3100`.
* `F_{2p}` satisfies the condition for every qualifying prime `p < 200` (`fibfam.py`).
* A direct `O(n)` summation (`brute3.c`) confirms it for `F_34 = 5702887` and
  `F_46 = 1836311903`. As a control, `F_47` fails.

**Why the other two sums fail for this family.** For `Σ F³_{3i−1}` and `Σ F³_{3i−2}`, the same
computation leaves the dropped last term, `F_{−1}³ = 1` and `F_{−2}³ = −1`. So these sums are
`≡ ∓1 (mod n)`, never `0`. Likewise `Σ F²_{3i−1} ≡ −1`. This is consistent with Conjecture 1.9.

**Prior art.** Flynn-Connolly treats only the first powers, `Σ F_i`; the construction here adapts
his family. Mandal–Mohan list the cube question as unknown (Remark 1.13, v1, 24 Nov 2026).
