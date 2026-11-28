# Question 1.15 for k = 3: data

Question 1.15 of Mandal–Mohan (arXiv:2611.32519) asks: for each `k`, are there infinitely many even
and infinitely many odd `n` with `Σ_{i≤n} i^{k−1} | Σ_{i≤n} F_i^k`? The paper answers `k = 1, 2`.
For `k = 3` the condition is `n(n+1)(2n+1)/6 | Σ_{i≤n} F_i³`.

All tests use `10·Σ_{i≤n} F_i³ = F_{3n+2} + (−1)^{n+1}·6F_{n−1} + 5`, checked against direct sums
for `n < 60`.

* **Even `n`.** There are 55 solutions with `n ≤ 10⁶` (`q115.c`). The smallest are 3360, 7680,
  9720, 13440, 21600, …. Typically `n` is highly divisible and `n+1` and `2n+1` are prime.
* **Odd `n`.** Apart from `n = 1`, there is exactly one solution below `5·10⁸`, found by an exhaustive
  scan (`q115odd.c`): **`n = 341510399 = 17·1087·18481`**. It satisfies `n + 1 = 18480² = 2⁸3²5²7²11²`
  and `2n + 1 = 31·89·281·881`. An exact big-integer check confirms that
  `D = 13276712308355671690838400` divides the sum.
* **Square family.** A targeted scan of `n = k² − 1` with `30 | k` and `k < 6.7·10⁸`, so
  `n < 4.5·10¹⁷` (`q115sq.c`), finds only this one odd solution.

So odd solutions exist but are very rare, unlike the cases `k = 1, 2`. Whether there are infinitely
many is open.
