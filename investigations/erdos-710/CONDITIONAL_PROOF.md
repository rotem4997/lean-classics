# Erdős 710: f(n) ≤ (1.6417 + o(1)) n√log n, conditional on Hardy–Littlewood

Draft, 28 Nov 2026. f(n) here is the window length: the least L such that (n, n+L] contains
distinct a_1, …, a_n with k | a_k. Erdős–Pomerance (1980) proved
f(n) ≤ (√r/(1−r) + o(1)) n√log n = (1.73981… + o(1)) n√log n, where re^r = 1.

## Theorem

Assume the Hardy–Littlewood prime k-tuples conjecture, in the uniform form used by Gallagher
(1976). Then

  **f(n) ≤ (c₁ + o(1)) n√log n,  c₁ = 1.64164…**

The constant is defined as follows. Let σ* = 0.186682… be the root of 2σ(1 − log σ) = 1.
For each a, let C(a) be the root of

  (C/(C−a)) · log(1 + (1 − σ*a²)/(aC)) = 1.   (★)

Then c₁ = min_a C(a), attained at a* ≈ 0.8295. Everything below is unconditional except
Lemma 5. The numerical facts are in `cond_constant.py`.

Compare EP's binding constraint: (C/(C−a))·log(1 + 1/(aC)) = 1. The only difference is the
term −σ*a², which says that a small number blocked everywhere has to pay for it in prime
factors.

## Notation

- s = √log n, window W = (n, n + Csn], A = as with a < C fixed.
- For t ∈ W, its position is u(t) = (t − n)/(ns) ∈ (0, C].
- "Large" means k ∈ (n/A, n]; "small" means i ≤ n/A.

## 1. Large k: the greedy prime chain

Start with m₁ = 2 and block B₁ = (n/2, n]. Given block B_b = (lo_b, hi_b] with prime m_b:

- m_{b+1} = the least prime > y_b := m_b·hi_b/lo_b,
- lo_{b+1} = ⌊m_b·hi_b/m_{b+1}⌋ and hi_{b+1} = lo_b,
- stop when lo_b ≤ n/A, and truncate the last block at n/A.

Every k ∈ B_b gets a_k = m_b·k.

**Lemma 1.**

(i) The a_k are distinct. The target sets m_b·B_b lie in disjoint, increasing intervals,
because m_{b+1}(lo_{b+1}+1) > m_b·hi_b.

(ii) T_b·lo_b = n²(1+o(1)) uniformly, where T_b = m_b·hi_b. Hence every a_k is at most
(1+o(1))·nA, so a ≤ C suffices. Also m_b = (n/k)²(1+o(1)) for k ∈ B_b, and block b sits at
position v_b = √m_b/s·(1+o(1)).

(iii) Write x_b = log(hi_b/lo_b). Block b covers a set of positions of measure at most
v_b·x_b. Moreover x_{b+1} = log(m_{b+1}/y_b) + O(1/lo) ≤ g⁻(m_{b+1})/m_{b+1}·(1+o(1)), where
g⁻(p) is the gap from the prime before p up to p. This holds because y_b is at least the
prime before m_{b+1}. So the block with multiplier p has measure at most
g⁻(p)/(s√p)·(1+o(1)).

(iv) The blocks with multipliers in [p₁, p₂] cover positions in an interval of length
(√p₂ − √p₁)/s·(1+o(1)).

*Proof.*

- (i) Direct from the definitions.
- (ii) Ignoring the floor, T_{b+1}·lo_{b+1} = m_{b+1}·lo_b·lo_{b+1} = m_b·hi_b·lo_b
  = T_b·lo_b. The floors change the product by a factor 1 + O(1/lo) at each step. There
  are O(log n) steps and lo ≥ n/A, so the total change is 1 + o(1).
- (iii) The block covers positions (m_b·lo_b − n, m_b·hi_b − n]/(ns), of measure
  v_b(1 − lo_b/hi_b) ≤ v_b·x_b. The bound on x_{b+1} is the definition of m_{b+1}.
- (iv) Follows from v_b ≈ √m_b/s. ∎

**Blocking.** Let i be small, p a prime, and suppose ip = a_k for some large k. Then the
multiplier m(k) divides ip; it cannot equal p (that would make k = i), so m(k) | i. In
the other direction, if q | i and ip lies in the target range of the block with multiplier
q, then ip is taken, because that range consists exactly of the multiples of q.

So i is blocked exactly on the blocks of the chain primes dividing i. All positions in
(a(1+o(1)), C] stay free for every i.

## 2. Small i: a fractional matching

The neighbours of a small i are the targets ip ∈ W, with p prime and ip not taken. Let D_i
be the number of neighbours, and let i send weight 1/D_i to each one. If every target
receives total weight (load) at most 1, the bipartite matching polytope is integral, so
there is a matching of all small i into free targets. Together with Lemma 1(i), this
proves f(n) ≤ Csn·(1+o(1)).

**Lemma 2 (degrees).** Let X = n/i ≥ A, and let b_i be the measure of positions blocked
for i. Then D_i = Xs(C − b_i)/log(Xs)·(1+o(1)).

*Proof.* The prime p = ip/i ≈ Xsu. Primes have density 1/log(Xsu) per unit of u, and this
equals 1/log(Xs)·(1+o(1)) for u ≥ s^{−o(1)}. The positions u < s^{−o(1)} have measure
o(1). Use the prime number theorem on the intervals involved, which have length at least
s^{1−o(1)}·X. ∎

**Lemma 3 (load).** Fix a target t with position u. Its neighbours are i = t/p for primes
p | t with p ≥ Q := aus². Then

  load(t) ≤ (u/(C − b_max)) · log(1 + (1−β)/(au)) + o(1).

Here b_max is the largest blocked measure among the neighbours, and βs² is the part of
log t spent on primes below Q.

*Proof.* By Lemma 2 with Xs = p/u, the neighbour i = t/p has
1/D_i ≤ u·log(p/u)/(p(C − b_max)). Summing over p:

- Σ_p log(p/u)/p = Σ log p/p + O(log(1/u)·Σ 1/p). The second term is o(1), or harmless
  because of the factor u when u is tiny.
- The primes p ≥ Q dividing t satisfy Σ log p ≤ (1−β)s² + O(log s).
- Since log p/p decreases, Σ log p/p over such a set is largest for the consecutive primes
  from Q up to P with θ(P) − θ(Q) = (1−β)s². That maximum is log(P/Q) + o(1)
  = log(1 + (1−β)/(au)) + o(1), by Mertens and the PNT. ∎

## 3. The cost of blocking

The neighbour t/p is divisible by every chain prime dividing t except p. Split these
primes in two:

- S_low: the chain primes q < Q. Their total log is βs².
- S_high: the chain primes in [Q, P], which are part of the knapsack set.

By the same exchange argument, the worst t uses consecutive primes on [Q, P]. By
Lemma 1(iv), S_high blocks at most b_H := (√min(P/s², a²) − √(au))₊.

Define B(β) as the largest measure that a set of chain primes below Q, with total log at
most βs², can block. Then b_max ≤ B(β) + b_H. Inserting this into Lemma 3 gives the
master inequality:

  Φ(C, a) := sup over u ∈ (0,C], β ∈ [0,1] of
   (u/(C − B(β) − b_H)) · log(1 + (1−β)/(au))  < 1.   (M)

If (M) holds for some a < C, then f(n) ≤ (C + o(1)) n√log n.

**Lemma 4 (unconditional cap).** B(β) ≤ min(a, √(au)). This holds because chain primes
below Q only block positions below √(au)·(1+o(1)), and nothing above a is ever blocked.

**Lemma 5 (cost under Hardy–Littlewood).** Let Ψ(σ) = σ(1 + log(1/σ)) and
Λ(σ) = min(1, 2Ψ(σ)). Assuming HL in Gallagher's form,

  B(β) ≤ sup { ∫₀^V Λ(σ(v)) dv : ∫₀^V 2v·σ(v) dv ≤ β, 0 ≤ σ ≤ 1 } + o(1),
  where V = min(a, √(au)).

In particular, blocking all of (0, V] costs at least σ*·V².

*Proof.*

1. Cut [p₀, a²s²] into ranges D = [p, p(1+ε)]. Positions below √p₀/s have measure o(1).
2. Fix a set S of primes and let σ_D = |S ∩ D|/π(D). Its cost in D is
   σ_D·|D|·(1+O(ε)), which in units of s² is 2v·σ_D·|R_D|. Here R_D is the set of
   positions covered by D's blocks, so |R_D| ≈ |D|/(2s√p) and v ≈ √p/s.
3. By Lemma 1(iii, iv), the measure S blocks inside D is at most
   min(|R_D|, Σ_{S∩D} g⁻(q)/(s√q)) ≤ |R_D|·min(1, 2·G_D(σ_D)/|D|). Here G_D(σ) is the
   total length of the longest σ·π(D) prime gaps ending in D.
4. Gallagher's theorem, assuming HL, says #{x ∈ D : no prime in (x, x + λ log x]} ~ |D|e^{−λ}
   for each fixed λ. The left side equals Σ (g − λ log p)₊, which is convex in λ, so its
   derivative also converges: the gaps longer than λ log p number (|D|/log p)·e^{−λ}·(1+o(1)).
   Hence G_D(σ) ≤ |D|·Ψ(σ)·(1+o(1)), uniformly for σ ≥ σ₀. For σ < σ₀, use monotonicity:
   the error is at most Ψ(σ₀) → 0.
5. Summing over D (Riemann sums, ε → 0) gives the bound. Λ is concave, so the supremum is
   reached via a Lagrange multiplier, σ(v) = min(e^{−μv}, σ*), which is what
   `cond_constant.py` computes.
6. For the full block: blocking all of (0, V] forces Λ(σ(v)) = 1 almost everywhere, so
   σ(v) ≥ σ* and the cost is at least ∫ 2vσ* dv = σ*V². ∎

**Evaluating (M).**

- Using Lemma 5, `cond_constant.py` evaluates Φ on a grid (300 values of u, 400 of μ).
- The supremum sits at u = C with B = a and β = σ*a². This is the full-block configuration.
  The S_high term vanishes there, because Q = aC·s² ≥ a²s².
- So (M) reduces to (★). This gives c₁ = 1.64164 at a = 0.8295. For example,
  Φ(1.645, 0.8295) = 0.9950.
- Remaining check: the grid search only verifies numerically that the full block is the
  worst configuration. A clean analytic proof would replace this, but it does not affect
  the statement.

## 4. Remarks

- **Interpretation.** EP's worst class is "i divisible by the one multiplier". It is
  blocked on all of (0, a] for free. Under the chain, being blocked everywhere means being
  divisible by every chain prime. That costs at least σ*a² of the log-budget, and the
  budget feeds back into the knapsack bound inside the logarithm.
- **The bound in Lemma 1(iii) is crude.** It replaces the block length by the whole gap.
  Under the Poisson model the overshoots are i.i.d. Exp(1) and about half the primes are
  used. Computing with that model gives about 1.50, but this is heuristic. Turning it into
  a theorem would need ergodic averages along the chain, which should also follow from HL.
- **Unconditional route.** Spread each position's multiplier at random over Huxley-length
  windows of primes (Y^{0.6}, with Y ≈ (su)²). The expected blocking is then a fair share
  uniformly, and McDiarmid plus a union bound over targets works with a large margin. That
  model gives c ≈ 1.25.
  The obstacle is contention. Two large k can pick the same target only when k is
  divisible by a nearby window prime. "Free" k (no such divisor) never collide with
  anyone. "Special" k do collide, and every fix tried so far fails at least one test:
  - pinning to larger primes: distorts blocking by a constant factor for clustered classes;
  - exclusive overflow windows: needs too many levels;
  - absorbing into the small matching: worst-case targets carry Θ(1) load;
  - the exact chain for special k: cheap "enablers" bring the gap problem back.
- **Why the chain needs gap statistics.** A tight chain on all consecutive primes is
  infeasible (alternating-sum constraints), and slack compounds multiplicatively. So every
  exact chain skips primes, and each block's measure is tied to a prime gap.
