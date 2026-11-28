# Erdős 710: rigorous lower bounds far beyond 10⁸ (28 Nov 2026)

Tool: `smooth128.cpp` (128-bit). It matches the y-smooth k in (n/T, n] to distinct
multiples in (n, n+L], using **all** multiples. Every value is therefore a rigorous lower
bound f(n) > λn. The step size is n/200.

Calibration: at n = 10⁸ it gives 2.7661, against the exact value 2.7663. At 10¹², y = 43
and y = 53 give the same value, so the bound looks saturated.

| n | f(n)/n | ÷ √log n | ÷ √(log n / log log n) |
|---|---|---|---|
| 10⁵ | 2.267 (exact) | 0.668 | 1.044 |
| 10⁶ | 2.450 (exact) | 0.659 | 1.068 |
| 10⁷ | 2.611 (exact) | 0.650 | 1.084 |
| 10⁸ | 2.766 (exact) | 0.644 | 1.100 |
| 10¹⁰ | > 3.015 (y = 41) | 0.628 | 1.113 |
| 10¹² | > 3.235 (y = 43, 53) | 0.615 | 1.121 |

Divided by √log n, the values fall steadily (0.668 → 0.615). Divided by
√(log n / log log n), they rise slowly, staying below the Erdős–Pomerance lower-bound
constant 2/√e = 1.2131. A fit f/n ≈ c·√log n·(log log n)^{−γ} gives γ ≈ 0.27 so far. This is
suggestive, not conclusive, given lower-order terms: it hints that the true order is below
√log n.

## The Erdős–Pomerance constant comes from pure counting

Take S = all y-smooth k in (n/T, n], with T(1+λ) ≤ y. Every multiple then lies among the
y-smooth numbers of the window, so Hall's condition fails once
Ψ(n(1+λ), y) − Ψ(n, y) < Ψ(n, y) − Ψ(n/T, y).

Use the saddle-point exponent α ≈ π(y)/log n and write y = c·log n. The condition becomes
λ^α + (λ/y)^α < 2, which gives λ < y^{1/2 − c/8 + …}. Optimising at c ≈ 4/log log n gives
λ → (2/√e)·√(log n/log log n). This is exactly the EP constant, so their lower bound
**is** the counting argument applied to the full set of smooth numbers.

Exact counting values (`psicount` in this session):

| n | counting bound | ÷ √(log n/log log n) | true / counting |
|---|---|---|---|
| 10⁵ | 2.021 | 0.931 | 1.12 |
| 10⁶ | 2.218 | 0.967 | 1.10 |
| 10⁷ | 2.364 | 0.982 | 1.10 |
| 10⁸ | 2.474 | 0.984 | 1.12 |

The true f(n) is consistently about 11% above the counting bound. So either subsets of the
smooth numbers violate Hall's condition more efficiently than the full set, or the gap
comes from lower-order terms. Whether this ratio stays near 1.11 or drifts to 1 decides
whether the asymptotic constant is 2/√e or something larger.

## Consequence for the prize

By `REDUCTION.md`, f(n) is decided by smooth instances. The evidence points to

  **f(n) ≍ n√(log n/log log n)**, with constant κ ∈ [2/√e, ?],

and the extremal sets are (subsets of) smooth numbers with y ≍ log n/log log n. To win, we
need to:
1. prove the matching upper bound O(n√(log n/log log n)) for the smooth instances; and
2. find the extremal subset family, which gives the constant.
