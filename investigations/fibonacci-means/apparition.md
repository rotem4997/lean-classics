# Fibonacci numbers modulo primes in Lean (`LeanClassics/FibApparition.lean`)

Rotem Ashkenazi, written with Claude.

The file proves the following theorems. Each depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

* `fib_prime_mod`: `F_p ≡ (5/p) (mod p)` for odd primes `p`.
* `dvd_fib_pred`, `dvd_fib_succ`, `dvd_fib_pred_or_succ`: the law of apparition. Every prime
  `q ≠ 5` divides `F_{q−1}` or `F_{q+1}`, according to `(5/q)`.
* `prime_dvd_fib_prime`: if `p ≠ 5` is prime and `q` is a prime factor of `F_p`, then
  `q ≡ ±1 (mod p)`. This is the classical structure theorem behind the Fibonacci-prime and
  Wall–Sun–Sun questions.

The proofs use Frobenius in `𝔽_p[√5]` and `gcd(F_a, F_b) = F_{gcd(a,b)}`. They do not need the rank
of apparition `z(q)`.

**Prior art.** Mathlib PR #44020 by Wei-Ting Li, "congruences for Fibonacci numbers modulo a prime",
proved `F_p ≡ (5/p)` and the law of apparition with the same Frobenius idea, in
`(ZMod p)[X]/(X² − X − 1)`. The PR was closed without merging; the reviewer asked for a cleaner
design and an AI declaration. Our independent version uses `X² − 5`. It adds the corollary on the
prime factors of `F_p`, which uses the law of apparition to derive the form of those factors.
Any contribution to Mathlib should credit #44020 and coordinate with its author.

This does not solve the Fibonacci-prime or Wall–Sun–Sun problems. It is the basic toolkit those
problems are stated in.
