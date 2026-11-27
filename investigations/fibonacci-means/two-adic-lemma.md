# A 2-adic restriction on the prime factors of elements of A

Rotem Ashkenazi, written with Claude. Context: Mandal & Mohan, *Integral Means of Fibonacci
Numbers* (arXiv:2611.32519), Question 1.20 (Luca–Marques): are there `n` with `n, n+1, n+2 ∈ A`,
where `A = {n ≥ 2 : n | F_{n+2} − 1}`?

Notation: `z(p)` is the rank of apparition (least `k ≥ 1` with `p | F_k`), and `ν₂` is the 2-adic
valuation.

## Lemma 1 (standard facts)

For an odd prime `p`:

1. `p | F_k` ⟺ `z(p) | k`.
2. If `p | L_m`, then `ν₂(z(p)) = ν₂(m) + 1`.
   Proof: `F_{2m} = F_m L_m`, so `p | F_{2m}`. Also `gcd(F_m, L_m) | 2`, so `p ∤ F_m`. Hence
   `z(p) | 2m` and `z(p) ∤ m`.

## Lemma 2 (identities; checked for k < 95 in `verify_lemma.py`)

```
F_{4k+1} − 1 = F_{2k}   L_{2k+1}
F_{4k+3} − 1 = F_{2k+2} L_{2k+1}
F_{4k}   − 1 = F_{2k+1} L_{2k−1}
```

## Proposition (2-adic restriction)

Let `n ∈ A`. Suppose `n ≡ 1 (mod 8)`, or `n ≡ 3 (mod 8)`, or `n ≡ 2 (mod 4)`. Then every odd
prime `p | n` has `ν₂(z(p)) ≤ 1`.

**Proof.** In each case, write `F_{n+2} − 1 = F_a L_b` using Lemma 2. One checks that `a ≡ 2 (mod 4)`
or `a` is odd, and that `b` is odd:

| case | `n + 2` | `a` | `b` |
|---|---|---|---|
| `n ≡ 1 (mod 8)` | `4k+3` | `(n+3)/2 ≡ 2 (mod 4)` | `(n+1)/2`, odd |
| `n ≡ 3 (mod 8)` | `4k+1` | `(n+1)/2 ≡ 2 (mod 4)` | `(n+3)/2`, odd |
| `n = 2m`, `m` odd | `4k` | `m + 2`, odd | `m`, odd |

Now let `p` be an odd prime with `p | n`. Since `p | F_{n+2} − 1 = F_a L_b`, there are two cases.

* If `p | F_a`, then `z(p) | a`, so `ν₂(z(p)) ≤ ν₂(a) ≤ 1`.
* If `p | L_b`, then by Lemma 1, `ν₂(z(p)) = ν₂(b) + 1 = 1`. ∎

## Which primes are excluded (Lemma 3)

Let `p ≠ 2, 5` and `α = (1+√5)/2`, `β = (1−√5)/2`. Then `p | F_m` ⟺ `(α/β)^m = 1`, and
`α/β = −α²`. If `(5/p) = −1`, Frobenius gives `α^p = β`, so `α^{p+1} = αβ = −1`. Hence:

```
(−α²)^{(p+1)/2} = (−1)^{(p+1)/2} · (−1)
```

* For `p ≡ 3 (mod 4)` this equals `−1`. So `z(p) ∤ (p+1)/2`, while `z(p) | p+1`. Therefore
  `ν₂(z(p)) = ν₂(p+1) ≥ 2`.
* For `p ≡ 1 (mod 4)` this equals `1`. So `z(p) | (p+1)/2`, which is odd, and `z(p)` is odd.

For `(5/p) = 1` and `p ≡ 3 (mod 4)`, we have `z(p) | p − 1` with `ν₂(p−1) = 1`.

So **every prime `p ≡ 3 or 7 (mod 20)` has `4 | z(p)`.** The same holds for `3` (`z = 4`) and `7`
(`z = 8`), and for some primes `≡ 1, 9 (mod 20)`, such as `41` (`z = 20`). Empirically, the primes
below `2·10⁶` split evenly: `ν₂(z(p)) = 0`, `1`, `≥ 2` each occur with density 0.333.

**Corollary.** An `n ∈ A` in the classes of the Proposition has no prime factor `p ≡ 3, 7 (mod 20)`,
and `3 ∤ n`, `7 ∤ n`. This recovers the part of Theorem 1.23(2) that says an odd element
divisible by 3 is `≡ 5, 7 (mod 8)`. It also matches the data: of the 453 odd elements of A below
`10⁷`, only 9 are `≡ 1 (mod 8)` and 48 are `≡ 3 (mod 8)`, against 243 that are `≡ 5` and 153 that are `≡ 7`.

## Consequence for triples (refines Theorem 1.24)

By Theorem 1.24, a triple forces a pair `e, e+1 ∈ A` with `e` even and `e ≡ 0` or `14 (mod 24)`.

* If `e ≡ 0 (mod 24)`, then `e+1 ≡ 1 (mod 8)`. So every prime factor `p` of `e+1` has
  `ν₂(z(p)) ≤ 1`.
* If `e ≡ 14 (mod 24)`, then `e ≡ 2 (mod 4)`. So every odd prime factor `p` of `e` has
  `ν₂(z(p)) ≤ 1`.

In both cases, one member of the pair avoids a set of primes of density 1/3. This includes every
prime `≡ 3, 7 (mod 20)`.

This is a restriction, not a proof of non-existence. Elements of A of both restricted shapes exist:

* `30049 = 151·199` and `1842049 = 11·151·1109` are `≡ 1 (mod 24)`.
* `10805846 = 2·17·89·3571` is `≡ 14 (mod 24)`.

Both values `ν₂(z(p)) = 0` and `1` occur. For example, `5392306777 = 11·13·29·37·113·311 ∈ A`
is `≡ 1 (mod 24)` and contains `13`, which has `z(13) = 7`. Every one of the 16 odd elements `≡ 1 (mod 24)`
below `5·10¹⁰` satisfies the Proposition.

The Proposition is not in Mandal–Mohan. We have not checked whether it appears in earlier literature.

## Lean proof

`LeanClassics/FibTwoAdic.lean` proves the Proposition (`FibTwoAdic.two_adic`). It also proves the
corollary that `3, 7, 23, 43, 47` never divide such `n` (`FibTwoAdic.small_primes`). Both depend
only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The proof uses Cassini's identity
and `Nat.fib_add`. It is stated without Lucas numbers or `z(p)`: every prime `p ∣ n` divides some
`F_c` with `c > 0` and `4 ∤ c`.

## Computations (this round)

* `eo.c` checks all even `e ≤ 10⁷` for `e, e+1 ∈ A`. Result: none.
* `cls.c` lists the even elements `≡ 14 (mod 24)` up to `10⁹`. There are six. None has a neighbour in A.
* `oddc.c` scans every odd `n < 5·10¹⁰` with `n ≡ 1` or `15 (mod 24)` (that is, `n = e+1` for
  `e ≡ 0, 14`) and tests `n − 1 ∈ A`.
  * It finds 16 odd elements `≡ 1` and 635 odd elements `≡ 15`.
  * **None has `n − 1 ∈ A`.**
  * Since Theorem 1.24 requires such a pair, **there is no triple with `n ≤ 5·10¹⁰`**. This
    extends the earlier `3·10¹⁰`.
* `smooth.c` takes `e = 24·s` with `s` B-smooth, and tests `e−1, e, e+1, e+2`.
  * `B = 100`, `e ≤ 10¹⁶`: 7.3·10⁸ values of `e` tested, 704 consecutive pairs found.
  * `B = 400`, `e ≤ 10¹³`: 485 pairs.
  * Every pair is of the form (odd, even). There are 0 (even, odd) pairs and no triple. The
    dominant family is `(k²−1, k²)` with `k ± 1` twin primes. It cannot extend to
    `k² + 1 ∈ A`, because `k ≡ ±2 (mod 5)` forces `5 | k²+1`, and odd elements of A are not
    divisible by 5 (Theorem 1.23).
* `sq.c` searches along the squares, where most consecutive pairs live. Here `k ≡ 0 (mod 12)`,
  `k < 3·10⁹`, so `e = k² < 9·10¹⁸`. The scan finds 2,830 pairs `(k²−1, k²)` and no `k²+1 ∈ A`, so
  there is no triple of the form `(k²−1, k², k²+1)` or `(k², k²+1, k²+2)` below `9·10¹⁸`.
  * Odd squares in A: none for `k < 10⁶`.
  * `k² + 1 ∈ A` for `k < 3·10⁶`: only `871² + 1 = 758642`, with `k` odd.
* `dens.c` samples `P(e ∈ A | e ≡ 0 mod 24)` near `X`:
  * `4.4·10⁻³` at `10⁸`
  * `6.6·10⁻⁴` at `10¹⁰`
  * `8.3·10⁻⁵` at `10¹²`
  * `1.5·10⁻⁵` at `10¹⁴`
  * `1.0·10⁻⁶` at `10¹⁶`

## The square family, and why it never gives a triple

**Proposition 2.** Let `k` be even, with `p = k−1` and `q = k+1` both prime and `k ≡ 3 (mod 5)`.
Then `k² − 1 ∈ A`.

**Proof.** Since `p ≡ 2 (mod 5)`, `(5/p) = −1`, so the Pisano period `π(p)` divides `2(p+1) = 2k`.
Since `k` is even, `k² ≡ 0 (mod 2k)`. So `F_{k²+1} ≡ F_1 = 1 (mod p)`. Since `q ≡ 4 (mod 5)`,
`(5/q) = 1`, so `π(q) | q−1 = k`. Then `k²+1 ≡ 1 (mod k)`, so `F_{k²+1} ≡ 1 (mod q)`. By CRT,
`k²−1 | F_{k²+1} − 1`. ∎

**No triple.** In this family, `k² + 1 ≡ 0 (mod 5)`. Odd elements of A are never divisible by 5
(Theorem 1.23), so `k² + 1 ∉ A`. The other window `(k²−2, k²−1, k²)` needs `k² − 2 ∈ A`. When
`24 | k²` this is `≡ 22 (mod 24)`, which Theorem 1.23(1) excludes for even elements. So no square
in this family is part of a triple.

**Data.** The scan up to `k = 3·10⁹` finds 3,115 pairs `(k²−1, k²)`:

| `k mod 5` | pairs | structure |
|---|---|---|
| `3` | 2,886 | 2,864 have `k ± 1` twin primes (Proposition 2). All have `5 ∣ k²+1`, so they are blocked. |
| `2` | 2 | `5 ∣ k²+1`, so blocked. |
| `0` | 227 | 223 have `k+1` prime. Then `(5/(k+1)) = 1` and `π(k+1) ∣ k`, so that factor is automatic. |

The 227 pairs with `5 ∣ k` are the only square pairs that could extend to a triple. None does:
33 of them have `k² + 1` prime, and the rest fail the test directly.

### The 227 pairs with `5 | k`

None of the 227 has `k²+1 ∈ A`. They fail for three reasons (`sub5.py`):

* **33:** `k²+1` is prime, and primes are not in A.
* **96:** `k²+1` has a prime factor `p` with `π(p) | k²`. Then `F_{k²+3} ≡ F_3 = 2 (mod p)`, so
  `k²+1 ∉ A`.
* **98:** no pattern. The residues `F_{k²+3} mod p` look random.

So no hidden obstruction blocks this subfamily. Its members simply fail with high probability.

## Why (even, odd) pairs are rare: the period mechanism

**Observation.** If `π(p) | e`, then `F_{e+1} ≡ F_1 = 1` and `F_{e+3} ≡ F_3 = 2 (mod p)`.

So a prime `p` whose Pisano period divides `e` has opposite effects on the two odd neighbours of `e`:

* If `p | e−1`, then `p` satisfies the `A`-condition for `e−1`.
* If `p | e+1` and `p ≥ 3`, then `p` rules out `e+1 ∈ A`.

An even `e ∈ A` is typically "period-closed", meaning `π(e) | e`, which is Theorem 1.22. Such an `e`
is highly divisible, so many small primes have `π(p) | e`. This makes `e−1 ∈ A` easier and
`e+1 ∈ A` harder. It explains why every pair in the smooth and square scans is (odd, even).

**Measured** with `repel.py`, using primes `7 ≤ p < 2000`: for 4,468 elements `e ∈ A`, `e ≡ 0 (mod 24)`,
`e ∈ [10⁹, 1.06·10⁹]`, the number `e+1` has a blocking prime (`p | e+1`, `π(p) | e`) in **36%** of
cases. For random `e ≡ 0 (mod 24)` of the same size the rate is **20%**.

Triples need exactly the disfavoured (even, odd) pair, so this mechanism works against them.

## Trying to construct an (even, odd) pair

A triple needs a pair `e, e+1 ∈ A` with `e` even. No such pair exists below `5·10¹⁰`.

* **Subset products** (`pis.c`, `mitm.cpp`, the Erdős–Chernick idea). Take primes `p ≤ 2·10⁷`
  with `π(p) | L`, where `L ≡ 4 (mod 8)` and `3 ∤ L`. Use meet-in-the-middle to find squarefree
  products `n ≡ −3 (mod L)` with `n ≡ 1 (mod 24)`. Such an `n` lies in A automatically, since
  `F_{n+2} ≡ F_{−1} = 1` modulo each of its primes. Then test `n − 1`.
  * Across 400 moduli `L`, only 4 such `n < 9·10¹⁸` exist.
  * The target class is too thin, so the construction cannot produce odd members `≡ 1 (mod 24)`
    in bulk.
* **Windows around squares** (`sqw.c`). For every `j < 3·10⁹`, the scan checks every allowed triple
  start `n ∈ [j²−4, j²+2]`, first testing its (even, odd) pair. **The scan makes 3.7·10⁹ window tests and finds no (even, odd) pair and no triple near any square below `9·10¹⁸`.** It covers the algebraic families
  `e = j² − 4 = (j−2)(j+2)` and `e + 1 = j² − 1` with `j ≡ 4, 8 (mod 12)`.

## Heuristic count

Two densities set the expected number of (even, odd) pairs.

* **Odd elements `≡ 1 (mod 24)`.** There are 3 up to `10⁹`, 7 up to `10¹⁰` and 16 up to `5·10¹⁰`.
  The count grows like `x^β` with `β ≈ 0.4–0.5`.
* **`P(e ∈ A)` for `e ≡ 0 (mod 24)` near `x`.** This decays like `x^{−γ}` with `γ ≈ 0.4–0.5`.
  The samples are `6.6·10⁻⁴` at `10¹⁰`, `8.3·10⁻⁵` at `10¹²` and `1.5·10⁻⁵` at `10¹⁴`.

Treating the two as independent gives about **0.01 (even, odd) pairs per decade** above `5·10¹⁰`.
The period mechanism above lowers this further. So the expected number up to `10¹⁰⁰` is about 1.

A triple needs one more neighbour in A on top of the pair. That neighbour is either an odd
element `≡ 23 (mod 24)`, with density about `10⁻⁵` at `10⁷` and falling, or an even element
`≡ 2 (mod 24)`, which is rarer still. The expected number of triples is far below `10⁻⁶` over any
conceivable range.

**Heuristic conclusion.** The answer to Question 1.20 is probably **no**: there are no three
consecutive elements of A. This is a heuristic with fitted exponents, not a proof.
