# Erdős Problem #647 (prize £25): status, computations, structure of solutions

Rotem Ashkenazi, written with Claude.

**Problem** ([erdosproblems.com/647](https://www.erdosproblems.com/647); Lean statement
`Erdos647.erdos_647` in formal-conjectures). Is there an `n > 24` with
`max_{m<n}(m + τ(m)) ≤ n + 2`?

## Literature

* The solutions known so far are `n = 5, 8, 10, 12, 24` (OEIS A087280).
* OEIS A087280 records that there are no further terms `≤ 10^10`, then `≤ 10^12` (P. Idén, Jun 2026),
  then `≤ 10^22` (D. Veljjanoski, Sep 2026).
* The erdosproblems page (last edited 7 Apr 2026) states no computational bound.

## Computations

* Let `g(n) = max_{m<n}(m + τ(m)) − n`. Then `g(n+1) = max(g(n) − 1, τ(n) − 1)`, and `e647.c` scans
  this recurrence with a segmented divisor sieve.
* It finds exactly `2, 3, 4, 5, 6, 8, 10, 12, 24` for `g ≤ 2` below 100, and no `n` in `(24, 10^9]`.
  This independently confirms part of the OEIS bound.
* `win.c` counts the `n ∈ (30, 10^9]` with `τ(n−j) ≤ j + 2` for `j = 1..J`. This is a necessary
  condition.

  | J | count |
  |---|---|
  | 1 | 5762671 (for N = 10^8) |
  | 2 | 229564 (for N = 10^8) |
  | 3 | 20600 (for N = 10^8) |
  | 4 | 975 (for N = 10^8) |
  | 5 | 760 |
  | 6 | 45 |
  | 7 | 19 |
  | 8 | 5 |
  | 9 | 1 (`n = 629992440`) |
  | 10 | 0 |

## Structure of any solution (Lean-checked)

`E647.lean`, theorem `Erdos647Structure.witness_structure`, depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. It shows: **every witness `n > 24` to `Erdos647.erdos_647` has
`24 | n`, and `n − 2 = 2p` with `p` prime.**

The proof uses only `m = n−1, n−2, n−4`:

1. `n` is even, since otherwise `n−1 = 2k` has the four divisors `1, 2, k, 2k`.
2. `n − 2 = 2k` with `k` odd and prime. Otherwise `1, 2, 4, k, 2k` or `1, 2, a, k, 2k` are five
   divisors.
3. `3 ∤ n − 1`, and `3 ∤ n − 2` (otherwise `k = 3`), so `3 | n`.
4. `n − 4 = 4j` with `j` odd. Otherwise `1, 2, 4, 8, j, 2j, 4j` are seven divisors; the case `j = 8` is
   ruled out because `35` has four divisors.

A brute-force check over `n ∈ (24, 2·10^6]` confirms the sharper forms: `n − 1 ∈ P ∪ P²`, `n − 3 = 3p`,
`n − 4 = 4p`.

## Why neither direction is in reach (dead ends)

* **Proving there is no solution** would require showing that a long prime-like constellation
  `n − 1, n − 2 = 2p, n − 3 = 3p', n − 4 = 4p'', …` never occurs together with the bounds
  `τ(n−j) ≤ j + 2` for every `j`. Local (congruence) arguments cannot do this, because each condition
  excludes only a few residues. Erdős himself notes that the windowed version follows from Schinzel's
  Hypothesis H. As Tao remarks, the problem is close to the first part of Erdős #679.
* **Finding a solution** by search is now beyond reach: by the counts above the candidate density
  decays like `(log X)^{-k}` with growing `k`, and the bound already stands at `10^22`.
* So this note contributes an independent check, the Lean-checked structure of solutions, and the
  literature bound that the erdosproblems page lacks. It does not resolve the problem.
