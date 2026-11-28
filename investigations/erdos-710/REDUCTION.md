# Erdős 710: reduction to very smooth numbers (28 Nov 2026)

Setup:
- f(n) is the least L such that (n, n+L] contains distinct a_k with k | a_k for all k ≤ n.
- g(n, A) is the same quantity for the top range only, k ∈ (n/A, n].
- s² = log n, ℓ = log log n, λ₀ = √(log n/ℓ). The known bounds are
  1.21·nλ₀ ≲ f(n) ≲ 1.74·n·s.

## Proposition 1 (the small numbers are cheap)

Let A = A(n) → ∞ with √(3 log n) ≤ A ≤ (log n)², and let ε > 0. Then

  g(n, A) ≤ f(n) ≤ g(n, A) + (2+ε)·n·log n/A   (n ≥ n₀(ε)).

If A/log n → ∞, the 2 can be replaced by 1.

*Proof.* The lower bound is trivial.

For the upper bound, place the top range first in (n, n+G], with G = g(n, A) and γ = G/n.
Then match each i ≤ n/A to a target ip (p prime) in the separate window
(n+G, n+G+Λn], with Λ = (2+ε)·log n/A. Write X = n/i ≥ A.

- **Degrees.** The candidates are p ∈ (X(1+γ), X(1+γ+Λ)]. Their number is
  D_i = XΛ/log(X(1+γ+Λ))·(1+o(1)), by the PNT in intervals of relative length
  ≥ Λ/(1+γ+Λ) ≫ y^{−5/12}. This is Huxley's range; it holds because X ≥ A and
  γ ≤ f(n)/n = O(√log n).
- **Load.** Each i sends weight 1/D_i to each candidate. Take a target t and put τ = t/n.
  Its neighbours are i = t/p with p | t and p ≥ Aτ. Since X = p/τ, we get
  1/D_i ≤ (τ/(pΛ))·(log p + log(1+Λ))·(1+o(1)). The primes dividing t satisfy
  Σ log p ≤ log t = (1+o(1)) log n, and every p in the sum is at least Aτ. Therefore

    load(t) ≤ (log n/(AΛ))·(1 + log(1+Λ)/log A)·(1+o(1)) ≤ (2/(2+ε))·(1+o(1)) < 1,

  because Λ ≤ A. If A/log n → ∞, then Λ → 0 and the factor 2 becomes 1.
- **Integral matching.** A fractional matching with every load ≤ 1 gives an integral
  matching, by integrality of the bipartite matching polytope. The two windows are
  disjoint, so all targets are distinct. ∎

**Remark.** Taking A ≈ √log n and g(n, A) ≤ nA (one multiplier m ≈ A) gives
f(n) ≲ (1 + 2)·n√log n. So this proposition already contains the classical argument. All
the difficulty sits in g.

## Proposition 2 (exact decomposition of the top range)

Suppose the window has length L and set M := A(1 + L/n). Every k splits uniquely as
k = d(k)·r(k), where d(k) is M-smooth and r(k) is M-rough (all prime factors > M). Then
(n, n+L] contains distinct multiples of all k ∈ (n/A, n] **if and only if**, for every
M-rough r, the following instance I_r is solvable:

> Assign to each M-smooth d with dr ∈ (n/A, n] a distinct M-smooth t′ with d | t′ and
> t′ ∈ (n/r, (n+L)/r].

*Proof.* A multiple km in the window has m ≤ (n+L)/k < M, so m is M-smooth. The target
then factors as km = (d·m)·r, an M-smooth part times an M-rough part. By unique
factorisation, targets coming from different r are automatically distinct. Within one
class r, the map k ↦ km is injective exactly when d ↦ dm is. ∎

Write N = n/r. Then I_r becomes the instance

  **I(N; A, λ, M):** match M-smooth d ∈ (N/A, N] to distinct M-smooth multiples in
  (N, N(1+λ)], where λ = L/n.

It depends on r only through N. So

  g(n, A) = n · max over N ∈ {n/r : r M-rough} of λ*(N; A, M).

Here λ*(N) is the solvability threshold of I(N).

## Corollary (where the asymptotic formula lives)

Take A = K·log n/λ₀ with K → ∞ slowly. Proposition 1, together with the lower bound
f(n) ≳ 1.21·nλ₀, gives

  f(n) = (1 + O(1/K)) · n · max over N of λ*(N; A, M),  with M = A(1 + f(n)/n) ≍ K log n.

So **the asymptotic of f(n) is decided entirely by matching (K log n)-smooth numbers among
themselves**. Each instance has at most Ψ(n, K log n) = n^{o(1)} elements, which is a tiny
set. This is also exactly where the Erdős–Pomerance lower bound comes from (smooth
Hall-violators), and it matches the earlier finding (`hk710v`, `ystar`) that the violator
at 10⁵ consists of 31-smooth numbers in (n/11.3, n].

## What step 1 (the order of growth) now means

Determine the order of λ*(N; A, M) for M ≍ log n and A ≍ √(log n · log log n). In other
words, decide whether every instance of very smooth numbers is solvable with
λ = O(√(log N/log log N)).

- Upper-bound side: an explicit assignment (or a Hall argument) for smooth d.
- Lower-bound side: a better smooth Hall-violator than Erdős–Pomerance's.

Next:
1. Model the instance in exponent space. Smooth numbers ↔ lattice points
   e ∈ ℕ^{π(M)} with Σ e_p·log p in a window, and multipliers m ≤ M are short vectors.
   For y ≍ log N, de Bruijn's asymptotics for Ψ(x, y) give the density profile, so Hall's
   condition becomes a lattice and isoperimetry question.
2. Compute λ*(N) directly on the smooth instances, far beyond n = 10⁸ (the instances are
   small). Each value is a rigorous lower bound for f; upper bounds also need the max
   over r.
