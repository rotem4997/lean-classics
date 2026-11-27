# Integral means of Fibonacci numbers: computations for two open questions

Questions from Mandal & Mohan, *Integral Means of Fibonacci Numbers* (arXiv:2611.32519, 24 Nov 2026).
Rotem Ashkenazi, written with Claude. Here `A = {n ≥ 2 : n | F_1 + ⋯ + F_n} = {n ≥ 2 : n | F_{n+2} - 1}`.

## Question 1.20 (Luca–Marques) and 1.21: three consecutive elements of A

`tri.c` tests every `n ≤ 10^10` with `n ≡ 0, 13, 23 (mod 24)`. By the paper's Theorem 1.24, the
first element of any triple satisfies this. **No triple exists below 3·10^10.** A second search (`oddc.c`, below) raises this to **5·10^10**. Pairs `n, n+1 ∈ A` do
occur.

## New: a 2-adic restriction, and triples up to 5·10^10

See [`two-adic-lemma.md`](two-adic-lemma.md). Let `n ∈ A` with `n ≡ 1, 3 (mod 8)` or `n ≡ 2 (mod 4)`.
Then every odd prime `p | n` has `ν₂(z(p)) ≤ 1`, where `z(p)` is the rank of apparition. In
particular, no prime `≡ 3, 7 (mod 20)` divides `n`.

The proof factors `F_{n+2} − 1` as `F_a L_b`. For a triple, Theorem 1.24's pair `e, e+1 ∈ A` then has
one member avoiding a set of primes of density 1/3. An exhaustive scan of the odd `e+1 < 5·10^10`
finds no such pair, so there is no triple below `5·10^10`. Smooth-number scans up to `10^16` find
704 consecutive pairs, all of the form (odd, even).

## Conjecture 1.28: no odd m ≥ 5 has F_m ∈ A

* Reduction. For odd `m`, Cassini gives `F_{m+1}^2 ≡ -1 (mod F_m)`, so `F_{k+4m} ≡ F_k (mod F_m)`
  for all `k`. Hence for `3 ∤ m`, `F_m ∈ A` holds exactly when `F_m ≡ -3 (mod 4m)`; the paper
  (Theorem 1.27(1)) proves the "only if" direction. For `3 | m`, the paper's necessary condition is
  `F_m ≡ 2m - 4 (mod 4m)`.
* `c128.c` checks these for all odd `5 ≤ m ≤ 10^10`. **No odd m qualifies**, which extends the
  paper's bound of `2·10^6`. Even the weaker conditions `m | F_m + 3` (for `3 ∤ m`) and
  `m | F_m + 4` (for `3 | m`) fail for every such `m`.
* Why odd solutions are rare (a lemma). If `m` is odd and `m | F_m + a`, then
  `L_m^2 = 5F_m^2 - 4 ≡ 5a^2 - 4 (mod m)`. So every prime `p | m` has `5a^2 - 4` as a square mod `p`.
  For `a = ±1, ±2, ±5` this number is a perfect square, and odd solutions are plentiful
  (`stats.c`). For `a = 3` it is `41`, so every prime factor must satisfy `(41/p) ≠ -1`; also
  `3, 5 ∤ m`. For `a = 4` it is `76 = 4·19`. This explains the rarity but does not prove there
  are no solutions: for `a = -3`, which gives the same discriminant 41, there is an odd solution,
  `m = 20017 = 37·541`.

The mirror condition `F_m ≡ +3 (mod m)` has odd solutions (`20017`, `78393197`; `asym.c`).
So the absence of solutions for `+3` up to `10^10` looks like rarity, not a structural obstruction.
A proof of Conjecture 1.28 needs a further idea.
