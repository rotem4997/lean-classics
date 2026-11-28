# Erdős 710: upper-bound constant (session of 28 Nov 2026)

**Update:** see `CONDITIONAL_PROOF.md`. It proves f(n) ≤ (1.6417+o(1)) n√log n assuming Hardy–Littlewood, using the deterministic chain. §4 below turned out harder than expected: the exact chain needs prime-gap statistics, and random spreading runs into contention. Both are explained there.

**Original status: a proof outline, not a proof.** There is a concrete construction whose load analysis
gives f(n) ≤ (≈1.25 + o(1)) n√log n, compared with Erdős–Pomerance's 1.7398. It still has
two real gaps (§4). Greedy itself was **not** analysed: an explicit scheme is much easier to
prove things about, and any scheme with a better constant achieves the actual goal.

Scripts: `ub_model.py` (all the numbers below) and `chain710.cpp` (a finite-n comparison).

## 1. The Erdős–Pomerance argument as a load computation

Notation: s = √log n, window (n, n + Csn], A = as.

- **Large k** (k > n/A): k ↦ km, using one prime multiplier m ≈ A. This needs a ≤ C.
- **Small i** (i ≤ n/A): i is matched to a free target ip, with p prime.

Fractional matching: each small i sends weight 1/D_i to each of its D_i free neighbours, so
D_i ≈ X·s·|F| / log(Xs) with X = n/i. Here |F| is the u-measure, out of (0, C], of the targets
that i's class may use. A target is j = nsu. Its neighbours are i = j/p with p ≥ Q = aus².

By a knapsack argument (take consecutive primes from Q until log n is used up), the load is

  load(j) ≤ (u/|F|) · log(1 + (1−β)/(au)) + o(1).

Here β is the share of log n already spent on primes that define the class of j.

With one multiplier there are two classes:

| class | free measure | β |
|---|---|---|
| m ∤ i | \|F\| = C | ≈ 0 |
| m \| i (call this T) | \|F\| = C − a | ≈ 0 |

Class T has less room because its targets ip with ip/m ∈ (n/A, n] are taken. The two
constraints are log(1+1/(aC)) ≤ 1 and (C/(C−a))·log(1+1/(aC)) ≤ 1. Optimising gives
x·eˣ = 1 with x = r and a = (1−r)C, so

  **C = √r/(1−r) = 1.73981…**,

which is exactly EP's Theorem 3 constant (`ub_model.py` checks this). The reconstruction is
therefore faithful.

**Diagnosis.** The binding constraint comes only from T, the multiples of m, which is a
vanishing (1/m) fraction of the small i. Without T the same method gives
**1/√(e−1) = 0.7629**. Every scheme that uses one multiplier, or a few, has a class divisible
by all its multipliers, and so falls back to the EP constraint. That is why the constant has
not moved.

## 2. New construction: the stacked prime chain

Give large k a multiplier μ(k) ≈ (n/k)², chosen from consecutive primes. The blocks
(lo_b, hi_b] get primes q_b, and are stacked so that the target ranges (q_b·lo_b, q_b·hi_b]
are disjoint and contiguous.

- The invariant (top target) × lo is preserved, so the targets fill (n, ≈nA]. This still
  needs a ≤ C.
- Prime q blocks only its own short u-interval. That interval sits at u ≈ √q/s and has length
  ≈ log q / (2s√q).
- So blocking a u-measure b costs at least ∫₀ᵇ 2v dv = b² of the log n budget. A
  neighbour-class can no longer be blocked for free.
- Class-wise load: blocking measure b′ from multiplier primes in [Q, P] is also charged
  against the same budget. Doing this gives the worst case in `chain_worst`.

Optimum: **C ≈ 1.25 at a ≈ 0.775**. Using only the top target (u = C) gives 1.09; the bound
1.25 accounts for all u. The finite-n check in `chain710.cpp` (chain against EP, same
small-i matcher) gives c = 0.94 versus 1.28 at n = 10⁶ with a = 1. At these n A is about 3,
so this is a sanity check, not evidence about the asymptotics.

## 3. Why this does not contradict the lower bound

The lower bound is (2/√e)·n·√(log n/log log n), which is o(n√log n). Any constant c > 0 in
front of n√log n is compatible with it.

## 4. Gaps that remain before this is a theorem

1. **Prime-gap regularity.** The block of q has length ∝ g_q (the gap after q), not ∝ log q.
   A class made of the primes that precede long gaps blocks more measure for its cost. It is
   not known unconditionally that long gaps cover little of [1, x] at this scale.
   *Planned fix:* spread each position's blocking mass uniformly over the N ≈ Y^{0.6}/log Y
   primes near Y = (su)². Huxley's PNT in short intervals then makes each b_q equal to
   (1+o(1))·log q/(2s√q) uniformly. Realise this deterministically with
   μ(k) = the prime in k's window whose index ≡ g(P⁺(k)) (mod N). For a small i = q·i′, the
   blocked p are then about every N-th prime, with no AP theorem needed (when p > P⁺(i′); if
   p < P⁺(i′), vary g with the window).
2. **Collisions under spreading.** kq = k′q′ forces q′ | k and q | k′. Only k divisible by a
   window prime can collide, a fraction about N/Y = Y^{−0.4}/log Y, which → 0 above a
   threshold q₀(n) → ∞. Below q₀, keep the exact chain: its u-measure √q₀/s → 0, so gap
   irregularity does not matter there. The colliding set E is o(n) large k, and it has to be
   re-routed without concentrating blocking on any single class. This is the least finished
   step; recursion on E with fresh spread prime sets looks workable.
3. Routine: error terms in the Mertens/PNT steps, edge effects at band boundaries, the
   bottom of the chain (multipliers 2, 5, 7, …), and making the fractional-to-integral step
   explicit (bipartite matching polytope).

## 5. Next steps

1. Write gap 1 rigorously (the P⁺-indexed spreading lemma). It is self-contained.
2. Settle gap 2, or find a spreading rule with no collisions.
3. If both close, write it up as "An improved upper bound for an Erdős–Pomerance matching
   problem", with C ≈ 1.25. Further gains would need either a better load bound than the
   worst-case j (the truth is believed to be n√(log n/log log n)) or chains whose blocking
   cost grows faster than b².
