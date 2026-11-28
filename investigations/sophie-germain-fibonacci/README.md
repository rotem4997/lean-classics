# A counterexample in Goel, "Sophie Germain Primes and the Totient of Fibonacci Numbers"

Rotem Ashkenazi, written with Claude.

The paper is arXiv:2604.17847v3, 22 Apr 2026. For an odd prime `q`, `S(q)` is the set of residues
`r mod π(q)` such that `q | φ(F_m)` for every `m ≡ r (mod π(q))`.

## The example

| quantity | value |
|---|---|
| `q` | `2837`, prime, `(5/q) = −1` |
| `π(q)` | `5676 = 2² · 3 · 11 · 43` |
| `p` | `761882591401`, prime, `(5/p) = 1` |
| `z(p)` | `258 = 2 · 3 · 43` |
| `k = (p − 1)/q` | `268552200 = 2³ · 3 · 5² · 7 · 43 · 1487` |

Since `p | F_258`, we have `z(p) = 258`, and `258 | 5676 = π(q)`. So `p = kq + 1` is a prime with
`z(p) | π(q)` and `k ≠ 2`. Note that `2q + 1 = 5675 = 5² · 227` is not prime, so `q` is not a
Sophie Germain prime.

## What this contradicts

* **The conjectured universal form of Theorem 4.2** ("`k = 2` for every `k`", open question OQ2):
  `k = 268552200` here. The paper proves `k = 2` only for `k ≤ 12`, checks `k ≤ 31` by computer, and
  reports evidence for `k ≤ 100`. The example lies far outside those ranges.
* **The computational claims for `q ≤ 50,000`.** By the paper's Theorem 3.1, `0 ∈ S(2837)`: for every
  `m ≡ 0 (mod 5676)` we have `258 | m`, so `p | F_m` and `q | p − 1 | φ(F_m)`. Hence `S(q) ≠ ∅` for
  the non-Sophie-Germain prime `q = 2837 ≤ 50,000`. The paper states that no such prime exists in
  this range (Section 4 and §9) and that all `q ≤ 50,000` with `S(q) ≠ ∅` are `≡ 8 (mod 15)`. Here
  `2837 ≡ 2 (mod 15)`.
* **The claimed equivalence** "`S(q) ≠ ∅` iff `q` is a Sophie Germain prime and `z(2q+1) | π(q)`"
  fails. Conjecture 4.4 itself, "`S(q) ≠ ∅` implies some prime `p ≡ 1 (mod q)` with `z(p) | π(q)`",
  is not contradicted. This example satisfies it.

## Verification

The Lean certificate is `LeanClassics/SophieGermainCounterexample.lean`, theorem
`SophieGermainCounterexample.counterexample`. It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`, and uses no `native_decide`. It proves: `p` is prime, via a Lucas
certificate with witness 17; `p ∣ F_258`; `π(2837) = 5676`, as a minimal period; `2q + 1` is not
prime; and `2837 ∣ φ(F_m)` whenever `5676 ∣ m`.

A Python check gives the same results:

* `p` and `q` are prime. sympy's `isprime` is deterministic below `2⁶⁴`.
* `F_258 ≡ 0 (mod p)`, and no proper divisor `d` of `p − 1` has `F_d ≡ 0`, so `z(p) = 258`.
* `π(2837) = 5676` was found by direct iteration.

## How it was found

* `oq2.c` scans every prime `p ≤ 2·10⁷`: it computes `z(p)`, takes each odd prime `q | p − 1`, and
  tests `z(p) | π(q)`. There are no cases with `k ≥ 3`, and 13659 cases with `k = 2`.
* `oq2fz.py` factors `F_z` for `z ≤ 300`, takes the primitive prime factors `p`, finds primes
  `q | p − 1` (trial division to `10⁶` plus a prime cofactor), and tests `z | π(q)` exactly.
  * Factorization was incomplete for `z = 226, 242, 257`.
  * The only case with `k ≥ 3` is the one above, at `z = 258`.

A heuristic count of such cases grows like `(log Z)³`, so more examples with larger `z` should exist.
