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

## 4. Recursion on the leftover (`rec.cpp`): negative

Running "append a prime" first, then giving the leftover any prime multiplier, then any
multiplier at all (greedy), fails badly. Even λ = 30 does not place everything at
n = 10⁶. Greedy orderings are the wrong tool. Whatever proof exists has to be global, via
Hall's condition or LP duality.

## 5. What the true Hall violator looks like (`violator_profile.cpp`, n = 10⁸)

Setting: 37-smooth k in (n/16, n], λ = 2.74, which is just below the threshold 2.758.

- **Deficiency and size.** The deficiency is 344. The violator Z has 58,746 elements, about
  57% of the 37-smooth numbers in (n/10, n]. Nothing in Z lies beyond w = n/k ≈ 10.
- **Membership does not depend on w** for w < 8.
- **Membership is graded by the number of prime factors > 13** (with multiplicity):

| prime factors > 13 | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| share in Z | 97% | 92% | 78% | 46% | 13% | 1% |

- **Sharp families do worse** (`fam.cpp`, exact |N(S)| < |S|). All 37-smooth numbers give
  λ = 2.479. Two-tier families ("13-smooth × at most j primes in (13, y₂]") give 2.19–2.45.
  The true threshold is 2.766. The extremal set is **fuzzy**: a soft cutoff in "how many
  medium primes", not a product-type set. This is where the 11% gap above the counting
  bound comes from.

**Consequences:**
1. The EP constant 2/√e (sharp smooth sets) is probably **not** the true constant.
2. The asymptotic is probably the value of a **continuum linear program**: fractional
   matchings (upper bounds) against weighted Hall violators, i.e. the LP dual (lower
   bounds), on the exponent lattice of very smooth numbers.

## 6. Plan: the continuum LP

Very smooth numbers with y ≍ log n behave like lattice points of a simplex. Model sources
and targets by density functions of (height log k, profile of prime exponents), and
multipliers as translations.

- Primal: flow densities with load ≤ 1, giving an upper bound on f.
- Dual: weight functions, giving a lower bound on f.

If the two continuum values agree, and both can be transferred back to integers (the
lattice-point error terms are controlled because the instances are tiny,
Ψ = n^{o(1)}), then that common value **is** the asymptotic constant. Building it:

- (a) compute the exact LP optimum on smooth instances for n = 10⁸, 10¹⁰, 10¹², and check
  that it reproduces f(n) (it must);
- (b) read off the optimal dual weights and fit their shape;
- (c) guess the continuum dual, prove it is feasible in the limit, giving the lower bound;
- (d) build a matching primal, giving the upper bound.

## 7. The shape of the violator: half-spaces (`half.cpp`)

At n = 10⁸, refining the profile in §5 shows that membership falls off sharply in
(number of primes > 13, Σ log p over them). It looks like a **linear cutoff in exponent
space**: Σ_{p>a} e_p·log(p/a) ≤ θ.

Exact Hall checks of such half-space sets S, with exact |N(S)|:

- best found: a = 20–23, θ = 0.2–0.35, T = 9, giving a violation up to **λ = 2.558**;
- plain smooth sets (the EP family) reach only 2.479;
- the true threshold is 2.766.

So half-spaces close about a third of the gap at 10⁸.

## 8. Does the gain persist as n → ∞? (`saddle.py`, `asym2.py`)

Counting method: write each number as (a-smooth part) × (rough part). The rough parts are
tabulated exactly by (number of rough primes, total penalty); the smooth part comes from a
1-D saddle point. Against the exact value Ψ(10⁸, 37) the error is 0.7%.

Using the **containment** bound N(S) ⊂ {φ ≤ θ + Φ} with Φ = log(T(1+λ)/a), half-spaces
do **not** beat plain smooth sets (log n = 18, 100). The containment bound is too loose. In
the exact N(S), a target t needs a divisor m ≤ T(1+λ) with φ(t/m) ≤ θ. So the true
condition is φ(t) − (largest penalty of a single prime of t below T(1+λ)) ≤ θ, which is
much tighter than φ(t) ≤ θ + Φ.

**Next:**
1. Redo the asymptotic count with that sharper description of N(S): track the
   largest-penalty prime in the rough-part dynamic program.
2. If half-spaces still win in the limit, the EP constant 2/√e is improvable. That would
   be a new lower-bound theorem and a real step toward the constant in the prize formula.
