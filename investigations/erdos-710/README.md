# STATUS (28 Nov 2026): PROBLEM 710 HAS BEEN SOLVED BY OTHERS

**f(n) ~ (√2/e)·n·√(log n).**

- Announced by David Turturean on 23 Sep 2026.
- Lean formalization by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer
  (github.com/Ghuffy1/erdos710-lean, proof commit 7844854; mirror
  github.com/Pixelneery/erdos710-lean, branch palomar-modules). Justin Sun Prize
  submission JSP-000579.
- Checked here on 28 Nov 2026:
  - the statement matches the problem exactly (open interval, same definition as
    formal-conjectures);
  - all modules rebuild from source with the pinned toolchain;
  - `#print axioms` on the final theorem shows only propext, Classical.choice, Quot.sound;
  - no `sorry`, `axiom`, `native_decide` or metaprogramming;
  - not done: our own `leanchecker` replay, and a review of their paper.

**What this means for the work in this folder:**

- **Superseded:** the conditional 1.6417 upper bound (`CONDITIONAL_PROOF.md`), the
  reduction (`REDUCTION.md`), and the conjecture of order √(log n/log log n). That
  conjecture was **wrong**: the true order is √log n, so the Erdős–Pomerance lower bound is
  off by a factor of √(log log n).
- **Still valid:**
  - exact values f(10⁵) … f(10⁸), with the Lean-checked decomposition;
  - rigorous lower bounds f(10¹⁰) > 3.015·10¹⁰ and f(10¹²) > 3.235·10¹²
    (`LARGE_N_DATA.md`).

  They agree with the theorem: f/(n√log n) falls 0.668 → 0.615 between 10⁵ and 10¹²,
  heading toward √2/e = 0.520.
- **Do not post** `open_question.json`. The isitsolved reports that describe #710 as open
  need updating.

**Lesson:** before working on a problem with a prize, search for recent claims first:
announcements, arXiv, GitHub, the Justin Sun Prize list and isitsolved. The
erdosproblems.com page still said "open" on 28 Nov 2026.

---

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

### Comparison with Erdős–Pomerance Lemma 1, and a conjecture

The smooth Hall model is a sharpened, finite-`n` form of Erdős–Pomerance's Lemma 1. Their Lemma 1
compares `I = (nk/y, n] ∩ Ψ(y)` with `J = (n, nk] ∩ Ψ(y)`. The model counts `N(S)` exactly instead of
all smooth integers in the window. Their Theorem 2, `f(n) ≥ (2/√e + o(1)) n √(log n/log log n)`, comes
from this mechanism through de Bruijn's asymptotics.

The model, with `t ≤ 16` and `y ≤ 61`, compared with `f(n)`:

| n | model | f(n) | ratio |
|---|---|---|---|
| 10³ | 1696 | 1817 | 0.933 |
| 10⁴ | 19401 | 20626 | 0.941 |
| 10⁵ | 213876 | 226701 | 0.943 |
| 10⁶ | 2315001 | 2450305 | 0.945 |
| 3·10⁶ | 7160151 | 7570501 | 0.946 |

The ratio rises slowly. At every scale tested, the best Hall violator lives inside the smooth numbers
(`y = 23`, `t = 9` for `n ≥ 10⁵`).

**Heuristic conjecture.** The smooth-number obstruction is asymptotically the whole story. That would
mean `f(n) ~ (2/√e) · n · √(log n / log log n)`, the Erdős–Pomerance lower bound, provided their
Lemma-1 analysis is asymptotically optimal. The data cannot confirm this: the normalized values are
1.01 to 1.07 against `2/√e ≈ 1.21`, and convergence in `log log n` is very slow. Proving it needs an
upper bound showing that every Hall violator is essentially smooth. The erdosproblems forum has an
earlier AI-assisted attempt along those lines, with disputed claims.

## The smooth `k` alone determine `f(n)`

`hk710r.c` matches only the `y`-smooth `k` (mode 2) or only the non-smooth `k` (mode 1).

* **Smooth `k` alone need the full window.**
  * `n = 10³`: exact for `y ≥ 13`.
  * `n = 10⁴`: exact for `y ≥ 23`; `y = 13` gives 20001 < 20626.
  * `n = 10⁵`: exact for `y ≥ 31`; `y = 23` gives 226026 < 226701.
  * `n = 10⁶`: exact for `y ≥ 31`; `y = 23` gives 2425995.
  * `n = 3·10⁶`: exact for `y ≥ 37`; `y = 31` gives 7564401.
  * The threshold `y*(n)` is about `2.5 log n`.
* **The non-smooth `k` alone fit into a much shorter window.** At `n = 10⁵` they need `1.85n` to
  `1.95n` (for `y = 97` down to `y = 23`), against `f = 2.267n`.

**Structural conjecture.** For `y ≥ C log n`, `f(n)` equals the window needed for the `y`-smooth
`k ∈ (n/T, n]` alone. In words, the non-smooth `k` never constrain anything. A proof would be the
structural half of an asymptotic formula: it would reduce `f(n)` to a matching problem on
`Ψ(n, C log n)` smooth numbers.

This also answers option 1 (closing the 5% gap of the one-parameter model). The full Hall analysis of
the smooth `k` gives exactly `f(n)`. The gap came only from using a single `(y, t)` cut-off set as the
violator.

## Rigorous lower bounds far beyond the exact range

Restricting the left side to `y`-smooth `k ∈ (n/T, n]` can only shrink the required window, so
`f(n) ≥ f_{y,T}(n)` rigorously. With `T = 32`, `smooth710.cpp` reproduces every exact value we
computed for `n ≤ 3·10⁶`, using `y = 31` for `n ≤ 10⁶` and `y = 37` for `n = 3·10⁶`.

| n | lower bound for f(n) | f/n | f / (n √log n) | f / (n √(log n / log log n)) |
|---|---|---|---|---|
| 10⁶ | 2450305 (exact) | 2.4503 | 0.6592 | 1.0682 |
| 3·10⁶ | 7570501 (exact) | 2.5235 | 0.6534 | 1.0742 |
| 10⁷ | **26110551** | 2.6111 | 0.6504 | 1.0844 |
| 10⁸ | **276630465** | 2.7663 | 0.6445 | 1.1002 |
| 10⁹ | **2916887976** (y = 61) | 2.9169 | 0.6408 | 1.1155 |

For `n = 10⁷` and `n = 10⁸` the bound does not change between `y = 61` and `y = 97`, so it is very
likely exact. The normalized value rises steadily toward the Erdős–Pomerance lower constant
`2/√e ≈ 1.213`, while the ratio to `n √log n` keeps falling. Both trends fit
**`f(n) ~ (2/√e) n √(log n / log log n)`**.

## The structural law, verified for every n ≤ 10⁴, and what blocks a proof

**Exhaustive check** (`ystar.cpp`, output in `ystar*.txt`). For every `2 ≤ n ≤ 10000`, let `y*(n)` be
the least prime `y` such that the `y`-smooth `k ∈ [1, n]` alone cannot be matched into the window of
length `f(n) − 2`. For each `n`, the restricted problem then needs the full `f(n)`. Since restricting
the left side never increases the required window, this proves `f(n) = f_{y*-smooth}(n)` for each such
`n`, given the exact values (our code reproduces the OEIS b-file).

* **`y*(n) ≤ 31` for all `n ≤ 10⁴`**, so `f(n)` is determined by the 31-smooth `k` throughout this
  range.
* The mean of `y*(n)` is about 23–24 for `n ≥ 3000`.
* The maximum of `y*/log n` falls from about 6.0 (`n < 100`) to about 3.5 (`n` near 10⁴).

**Why a proof by separation fails.** Every multiple of a non-smooth `k` is non-smooth, so it is
tempting to match the smooth `k` only to smooth targets. That needs a much longer window
(`hk710r.c`, mode 3):

| n | smooth→smooth, y = 31 | smooth→smooth, y = 47 | f(n) |
|---|---|---|---|
| 10³ | 2025 | 1881 | 1817 |
| 10⁴ | 25491 | 22301 | 20626 |
| 10⁵ | 319051 | 262638 | 226701 |
| 10⁶ | 3946404 | 3096899 | 2450305 |

So the smooth `k` rely heavily on non-smooth targets. A proof must handle the interaction, for example
through Hall's condition with a surplus argument. It cannot treat the two parts separately.

**A heuristic explanation (self-similarity).** Group the non-smooth `k` by their largest prime
`p = P⁺(k) > y`, writing `k = p·r`. Dividing by `p` turns the sub-problem for this group into the
original problem at scale `n/p`, restricted to `P⁺(r) ≤ p`, with the same relative window `L/n`. Since
`f(x)/x` is increasing, every such sub-problem has slack. The smooth `k` cannot be scaled down this
way and form the irreducible core. Turning this into a proof requires controlling targets shared
between different groups (those divisible by two primes `> y`) and with the smooth part. Those overlaps
are not negligible: their density is about `log log n − log log y`.

**Stability at 10⁹.** With y = 97 (2,443,359 smooth k), the bound is again `f(10⁹) ≥ 2916887976`, the
same value as with y = 61. This is the same stability pattern seen at 10⁷ and 10⁸, so this value is very
likely exact. It is still a rigorous lower bound, not a proof of equality.

## Large-prime decomposition: a proof for p > √(n+L), and exact f(10⁷), f(10⁸)

This turns the self-similarity heuristic into a theorem in the range where the groups do not
overlap.

**Lemma (Lean: `LeanClassics/Erdos710Decomp.lean`, `Erdos710.decomposition`; axioms: propext,
Classical.choice, Quot.sound).** Let `n + L ≤ z²`. The full problem on `(n, n+L]` is feasible as
soon as both of the following hold:

1. **Part 0:** the `z`-smooth `k ≤ n` can be matched to distinct `z`-smooth targets.
2. **Part p, for each prime `p > z`:** `r ∈ [1, n/p]` can be matched to distinct `m` with `r | m`
   and `n < pm ≤ n+L`.

A target `t ≤ z²` has at most one prime factor `> z`, so the parts use disjoint targets. Every
non-smooth `k ≤ n` equals `p·r` with `p = P⁺(k) > z` and `r ≤ n/p`. So each Part p is the original
problem at scale `n/p` with the same relative window.

**Necessity, almost.** A `z`-smooth `k ≥ z` never divides a multiple of a prime `p > z` inside the
window. Such a multiple would be at least `k·p > z²`. So restricting Part 0 to smooth targets only
affects the fewer than `z ≈ 2√n` "tiny" `k < z`, and each of those has thousands of choices.

**Certificates (`decomp710.cpp`; every matching is re-verified edge by edge).** At `L = f(n) − 1`:

| n | z | z-smooth k | primes p > z | result |
|---|---|---|---|---|
| 10⁴ | 175 | 4,854 | 1,189 | certified (equals known f) |
| 10⁵ | 572 | 45,070 | 9,487 | certified |
| 10⁶ | 1,858 | 428,222 | 78,215 | certified |
| 10⁷ | 6,010 | 4,130,785 | 663,795 | certified, so **f(10⁷) ≤ 26110551** |
| 10⁸ | 19,407 | 40,124,900 | 5,759,258 | certified, so **f(10⁸) ≤ 276630465** |

Together with the rigorous smooth lower bounds (`smoothchk.cpp`: the 61-smooth `k ∈ (n/32, n]` are
infeasible at `L = f − 2`), this gives two new exact values:

> **f(10⁷) = 26 110 551** and **f(10⁸) = 276 630 465.**

Every Part p had slack: the smallest ratio window/N was 2.0–2.5, reached at tiny N, against
f(N)/N ≤ 2.3 for those N.

**What is still missing for all n (the proof gap).**

1. *Medium primes, y < p ≤ √(n+L).* A target can be divisible by two such primes, so the groups
   overlap. This is where the conjectured `O(log n)`-smooth law lives.
2. *Scale comparison (correction: there is no shift problem).* Since `N = ⌊n/p⌋ ≤ n/p < N+1`, the
   integers `m > n/p` are exactly the integers `m > N`. So Part p is literally the original problem
   at `N` with window `ℓ_p = ⌊(n+L)/p⌋ − N`, and it is feasible iff `f(N) ≤ ℓ_p + 1`. An induction
   therefore only needs `f(N)/N ≲ f(n)/n` for `N < √(n+L)`. The worst-case-shift function
   `F(N) = max_m f(N,m)` is *not* needed, which is fortunate: it is far larger, at least
   `(1/e − o(1)) N log N` (Kominers, arXiv:2607.10431). The known bounds on `f` miss the needed
   comparison by a `√(log log)` factor.
3. *Tiny k.* We need a general argument that the `k < z` can always avoid targets with a prime
   factor `> z`.


## Literature check (28 Nov 2026) and how much this lemma is worth

* **Erdős 710 itself:** no progress since Erdős–Pomerance (1980). The bounds are still
  `(2/√e + o(1)) n√(log n/log log n) ≤ f(n) ≤ (1.7398… + o(1)) n√(log n)`, and erdosproblems.com lists
  no partial results.
* **The neighbouring problem 711 (worst start `m`)** was active in 2026. Van Doorn (Integers 26,
  2026, #A7) proved `max_m f(n,m) − f(n,n) > 0.36 n log n/log log n` using a scaling lemma
  `kn + f(kn,kn) ≤ k²n + f(n,k²n)`, close in spirit to our self-similarity. Kominers
  (arXiv:2607.10431) improved this to `F(n) ≥ (1/e − o(1)) n log n`. Chen–Korsky
  (arXiv:2607.26450) proved `F(n) ≤ n^{4/3+o(1)}`.
* **Honest weight of the decomposition lemma.** It is elementary: a few lines on paper, and
  scaling arguments of this type are standard (van Doorn; Erdős–Pomerance's upper bound already
  works with prime cofactors). It is **not** a new theorem worth announcing on its own, and it
  does not belong in Mathlib. Its value is as a *certified computational tool*: it reduces
  `f(10⁸)` to one matching on 40M smooth indices plus 5.8M tiny instances, which is how we got
  the exact values. The exact values `f(10⁶), f(3·10⁶), f(10⁷), f(10⁸)` are the citable
  contribution.

## Routing targets by largest prime factor removes the overlap problem (28 Nov 2026, evening)

`sep710.cpp` uses a stricter separation. An index `k` with `P⁺(k) = p > w` may only use targets `t`
with `P⁺(t) = p`. The `w`-smooth `k` may only use `w`-smooth targets. Different classes then have
disjoint targets by construction, so feasibility of every class proves `f(n) ≤ L + 1`. This is the
same argument as Lemma 1, with targets routed by `P⁺(t)` instead of by "has a prime factor > z".

The smallest threshold `w` at which this separation still certifies the exact `f(n)`:

| n | w_sep | √(n+L) | w_sep / log n |
|---|---|---|---|
| 10⁴ | 79 | 175 | 8.6 |
| 10⁵ | 101 | 571 | 8.8 |
| 10⁶ | 113 | 1857 | 8.2 |

Spot checks above `w_sep` all certify, so the threshold behaves monotonically. Below it, only the
smooth core (class 0) fails. **Every prime class `p > w` succeeds on its own, including medium
primes far below `√n`.**

**What this changes.** The "medium-prime overlap" gap (item 1) is not a real obstruction in the
data. Routing each target to its largest prime factor avoids it, all the way down to `w ≈ 8.5 log n`.
The problem therefore splits into independent single-class problems:

* **Core:** match the `w`-smooth `k ≤ n` into the `w`-smooth targets, with `w ≍ log n`. This is
  exactly the Erdős–Pomerance obstruction regime.
* **Class p:** match `r ≤ n/p` with `P⁺(r) ≤ p` into `m ∈ (n/p, (n+L)/p]` with `P⁺(m) ≤ p`. This is
  a smooth-restricted copy of the problem at scale `n/p`.

**A sharper conjecture, still unproved.** For some constant `C`, `f(n)` equals the window required
by the `C log n`-smooth core alone. In addition, every class `p > C log n` has slack. Each class is a
single Hall problem among smooth numbers, so it is the kind of statement that Ψ(x, y) counting can
attack. That is a much better place to try a proof than the overlapping formulation.

### Slack of each prime class (`cls710.cpp`)

For each prime `p > w_sep`, `L_p` is the smallest window at which class `p` is feasible on its own:

| n | max over classes of L_p / L | where |
|---|---|---|
| 10⁴ | 0.810 | p = 89 |
| 10⁵ | 0.815 | p = 137 |
| 10⁶ | 0.835 | p = 137 |

Every class has about 17–19% slack, and the tightest class is always one of the smallest primes.
The ratio matches `(f(N)/N) / (f(n)/n)` with `N = n/p`. For example, `f(7874)/7874 ≈ 2.0` against
`f(10⁶)/10⁶ ≈ 2.45` gives 0.83. Class `p` therefore behaves like the full problem at scale `n/p`,
and the smoothness restriction barely matters.

**The reduction, stated honestly.** Assume two things:

* **(M)** `f(x)/x` is eventually nondecreasing.
* **(R)** Restricting both sides of a class to `P⁺ ≤ p` costs at most the observed few percent.

Then `f(n)` equals the window forced by the `C log n`-smooth core. Both (M) and (R) are unproved,
and (M) is about as deep as the original question. The asymptotic formula would then follow from
the asymptotics of the core matching problem alone. Its lower bound is Erdős–Pomerance. Its upper
bound, meaning "no Hall obstruction inside the core other than the counting one", is where the
remaining difficulty sits.

### The actual Hall violator (`hk710v.c V n L`)

At `n = 10⁵`, `L = f − 2 = 226699`, the maximum matching misses one index (deficiency 1). The
alternating-BFS violator `S` has `|S| = 2861` and `|N(S)| = 2860`.

* **Every element of `S` is 31-smooth.**
* `min S = 8832 ≈ n/11.3`.
* `S` contains 65% of the 31-smooth numbers in `[8832, n]` and about 3–5% of each band `(n/(b+1), n/b]`.

This is exactly the Erdős–Pomerance shape.

**Proof attempt and where it stops.** Take an inclusion-minimal violator `S` and a prime class
`B_p = {k ∈ S : P⁺(k) = p}`. Minimality gives `|N(S) \ N(S \ B_p)| ≤ |B_p| − 1`. Consider any class
`p > √(n+L)` such that `S` has no element below `√(n+L)`. Then the targets of `B_p` are exclusive
(Lemma 1), which contradicts feasibility of class `p`. So **a minimal violator without tiny elements
is `√(n+L)`-smooth.** This is rigorous, but it is essentially Lemma 1 in Hall language.

Pushing it down to medium `p` fails. Elements of other classes can divide multiples of `p` unless
targets are routed by `P⁺(t)`, and Hall's theorem gives no such routing for free. The statement
"every minimal violator is `O(log n)`-smooth" is equivalent in strength to the Erdős–Pomerance upper
bound question. We did not find a way through.

## Upper-bound route via explicit fractional matchings (in progress)

Bipartite matching is integral, so an upper bound `f(n) ≤ L + 1` only needs a fractional matching.
Each `k` spreads weight 1 over its multiples in the window, and every target `t` receives at most
1. This avoids Hall violators entirely.

* **Optimal shape** (`mwu710.cpp`, Sinkhorn scaling with caps `W(t) ≤ 1`, at `n = 10⁵`): at
  `L = 1.2 f` it converges to max load 1.000. At `L = f − 1` it reaches 1.017 after 400 iterations
  and is still slowly converging. In the solution, **89% of targets sit at the cap `W = 1`**, and
  only targets rich in small prime factors are down-weighted. Mean `W` is 0.34 for 31-smooth `t`,
  0.75 for `P⁺(t) ≤ 100`, 0.94 for `P⁺ ≤ 1000` and 1.0 for `P⁺(t) > n`.
* **One-shot formulas** (`frac710.cpp`) lose too much:

| weight scheme | L needed / f at n = 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|
| uniform | | 10.4 | |
| `τ_n(t)^{-2}` | 2.34 | 2.69 | 3.16 |
| `min(1, c/H(t))` with `H(t) = Σ_{d∣t} 1/m_d` | | 3.46 | |

  The `τ^{-2}` ratio grows by about 1.17 per decade. That is faster than `√(log log n)`, so this
  scheme does not give the correct order.

**Next step.** Find a weight depending on the smooth part of `t` that tracks the Sinkhorn solution,
with a ratio to `f` that stays bounded as `n` grows. Then prove its loads are at most 1 using
Rankin-type estimates. A bounded ratio would give the correct-order upper bound
`f(n) ≪ n√(log n / log log n)`, which would be new.

### Formula fit: negative so far

At `n = 10⁵`:

| scheme | L needed / f |
|---|---|
| `W = min(1, (A / s_31(t))^β)`, where `s_31(t)` is the 31-smooth part of `t` (grid `A ∈ {30, 300, 3000}`, `β ∈ {0.5, 1}`) | 3.4–5.4 |
| `K` steps of capped scaling from uniform, `K = 1, 2, 4` | 10.4 (no better than uniform) |
| `K = 8` steps | 10.1 |

Convergence near the critical window is slow (see the 400-iteration run above), because the
binding constraints are the large smooth `k`. They have only 2–3 multiples, all of them smooth.
Weights that depend on the target alone cannot protect them, since what fails is a property of `k`
(its multiples are all heavy), not of a single `t`.

So any explicit fractional matching must treat the large smooth `k` specially, and that is the core
problem again. **Status:** no scheme found with a bounded ratio to `f`. The correct-order upper bound
remains open.

### Greedy placement (`greedy710.cpp`)

The rule: go through `k = n, n−1, …, 1` and give each `k` its smallest free multiple in `(n, n+L]`.

| n | L_greedy | L_greedy / f | ÷ n√(log n/log log n) | ÷ n√(log n) |
|---|---|---|---|---|
| 10⁴ | 26,000 | 1.26 | 1.28 | 0.86 |
| 10⁵ | 294,243 | 1.30 | 1.36 | 0.87 |
| 10⁶ | 3,185,392 | 1.30 | 1.39 | 0.86 |
| 3·10⁶ | 9,936,263 | 1.31 | | |
| 10⁷ | 35,461,957 | 1.36 | 1.47 | 0.88 |

Greedy is within about 30% of optimal at every size tested. Normalised by `n√(log n)` it is flat,
while normalised by the true order it creeps up. So greedy most likely runs at the
**Erdős–Pomerance upper-bound order `n√log n`**, with a constant of about 0.87 against their 1.7398.
It does not reach the conjectured order. Analysing greedy would at best reprove a sharper constant
in the known bound. Beating the order needs a non-greedy placement of the large smooth `k`.
