# Erdős Problem #710 (prize ₹2,000): values of f(n) up to n = 3·10⁶

Rotem Ashkenazi, written with Claude.

**Problem.** Let `f(n)` be minimal such that `(n, n + f(n))` contains distinct `a_1, …, a_n` with
`k | a_k` for every `k`. The problem asks for an asymptotic formula. Erdős–Pomerance (1980) proved

`(2/√e + o(1)) · n · (log n / log log n)^{1/2} ≤ f(n) ≤ (1.7398… + o(1)) · n · (log n)^{1/2}`.

The sequence is OEIS A390246, with a b-file for `n ≤ 10⁴` by S. Kesarwani.

## Computation

`hk710.c` runs a Hopcroft–Karp matching on the window `[n+1, n+L]` and binary-searches for the least
`L`; then `f(n) = L + 1`. It agrees with the OEIS b-file at 2000 consecutive values (via `f710.c`)
and at 300 random values up to 10⁴.

| n | f(n) | f/n | f / (n √log n) | f / (n √(log n / log log n)) |
|---|---|---|---|---|
| 10³ | 1817 | 1.817 | 0.691 | 0.961 |
| 10⁴ | 20626 | 2.063 | 0.680 | 1.013 |
| 10⁵ | 226701 | 2.267 | 0.668 | 1.044 |
| 2·10⁵ | 464021 | 2.320 | 0.664 | 1.050 |
| 5·10⁵ | 1196465 | 2.393 | 0.661 | 1.060 |
| 10⁶ | 2450305 | 2.450 | 0.659 | 1.068 |
| 2·10⁶ | 4997201 | 2.499 | 0.656 | 1.073 |
| 3·10⁶ | 7570501 | 2.524 | 0.653 | 1.074 |

The ratio to the upper-bound shape falls slowly, and the ratio to the lower-bound shape rises slowly
while staying below `2/√e ≈ 1.213`. Both trends are consistent with the known bounds. The data cannot
decide the asymptotic, because the competing shapes differ only by `√(log log n)`.

## A remark on OEIS

OEIS records the conjecture `A390246(n) = A219787(n) − (n − 1)`. This holds by definition: A219787(n)
is the least right endpoint `M` with `[n+1, M]` admissible, and `(n, n+f)` contains exactly the
integers `n+1, …, n+f−1`. So `f(n) = A219787(n) − n + 1`.

## Status

This is data only. There is no Lean progress, because the formal statement is an asymptotic formula.

## The bottleneck is smooth numbers (28 Nov 2026, morning)

`hk710v.c` takes the critical window, the largest infeasible `L = f(n) − 2`, and extracts the
Hall-violating set `S`: the left vertices reachable from the unmatched vertex by alternating paths, so
that `|N(S)| = |S| − 1`.

| n | \|S\| | range of S | largest prime factor in S |
|---|---|---|---|
| 10⁴ | 622 | `[1080, n]` | — |
| 10⁵ | 2861 | `[8832, n]` (`n/11.3`) | 31; median 17; no primes in S |
| 10⁶ | 7606 | `[93296, n]` (`n/10.7`) | — |

At `n = 10⁵`, S contains 2852 of the 4388 31-smooth integers in `(n/11, n]`. `N(S)` consists of the
smooth window integers, each having 2 to 11+ divisors in S. **The obstruction is that smooth `k` have
their multiples concentrated on the few smooth integers in the window.**

**Smooth Hall model** (`model.c`). Let `A(y,t) = #{k ∈ (n/t, n] : P⁺(k) ≤ y}`, and let `B(L)` count the
window integers that have such a divisor. Hall's condition fails while `B(L) < A`, which gives
`f(n) ≥ max_{y,t} L*(y,t) + 1`.

| n | model bound | f(n) | ratio | maximizing (y, t) |
|---|---|---|---|---|
| 10³ | 1696 | 1817 | 0.933 | (13, 7) |
| 10⁴ | 19401 | 20626 | 0.941 | (23, 10) |
| 10⁵ | 213876 | 226701 | 0.943 | (23, 10) |

The bound captures about 94% of `f(n)`, and the ratio is stable. The optimal S is a subset of the
smooth numbers in `(n/t, n]`, not all of them, which explains the gap.

**A possible route to an asymptotic.** If refined smooth-number Hall sets give `f(n)` up to a factor
`1 + o(1)`, the asymptotic of `f(n)` reduces to an optimization over de Bruijn–Hildebrand smooth-number
counts `Ψ(x, y)`. Ford's results on integers with a divisor in an interval are another candidate
tool. This is a research direction, not a result.
