# Erdős 710 upper-bound attack log (28 Nov 2026, evening)

Goal: f(n) = O(n√(log n / log log n)). By `REDUCTION.md`, this is equivalent to solving
every very-smooth instance at that window size.

## 1. A tempting argument that fails, and why

Split k as follows:
- **top** range (n/W, n], with W ≈ (K/C²)·log log n, using one multiplier m₁ ≈ W;
- **slab** (n/A, n(1+λ)/A], using one multiplier m₂ ≈ A;
- the rest goes in a separate window (Proposition 1 of `REDUCTION.md`).

Collisions between top and slab happen only for top k divisible by m₂. Among all integers
that is a fraction 1/A, so it looks negligible. Taken at face value, this would give
f(n) = O(n(log n)^{1/3}), which contradicts the Erdős–Pomerance lower bound.

The flaw: Hall violators live among very smooth numbers, and almost every very smooth
number is divisible by a given small prime (the local density there is p^{−α} with α → 0).
So "sparse" conflict sets are dense exactly where it matters. **Any density argument over
all integers proves nothing about the order of growth. The proof must work inside the
smooth instances.**

## 2. "Append a prime" scheme (`pplus.cpp`)

For each k, set θ = (n+L)/k and let u be the part of k made of primes ≤ θ. Choose
q = nextprime(max(P⁺(u), n/k)) and use the target t = k·q.

- **Decoding.** q is the prime of t with q ∥ t that has no prime factor of t in
  (q, q·n(1+λ)/t]. Two different k can produce the same t only if a prime gap is empty
  near the window edges. That forces the primes involved to be tiny.
- **"Stuck" k.** The largest prime of k below θ is the last prime before θ.
- **Data at n = 10⁶:**

| λ | stuck | collisions |
|---|---|---|
| 1 | 30% | 18% |
| 3 | 16% | 8% |
| 5 | 10% | 4% |
| 8 | 6.7% | 2.5% |

Roughly 0.5/λ and 0.2/λ. About 95% of the failures are in the top quarter (k > n/4), where
θ is tiny and only the primes 2, 3, 5, 7 are involved.

So the scheme handles everything except a set of size about n/λ, concentrated on k near n
with small-prime structure. That leftover is a sparse copy of the top-range smooth problem.

**Open:** can the leftover be routed recursively? Each level should shrink by a factor of
about 1/λ. The question is whether the recursion closes at λ ≍ √(log n/log log n), and
where the obstruction appears in it. The Erdős–Pomerance violator has to show up there.

## 3. Status

No upper-bound proof of the new order yet. What is established:
- the core difficulty is exactly the smooth instances (proved reduction);
- naive density arguments are provably useless there (§1);
- the most promising mechanism found is the append-a-prime injection plus recursive
  handling of the leftover.
