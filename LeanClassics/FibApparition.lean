import Mathlib

/-!
# Fibonacci numbers modulo primes: the law of apparition

For an odd prime `p`, write `ε = (5/p)` for the Legendre symbol. This file proves:

* `fib_prime_mod`: `F_p ≡ ε (mod p)`.
* `dvd_fib_pred`: if `ε = 1`, then `p ∣ F_{p-1}`.
* `dvd_fib_succ`: if `ε = -1`, then `p ∣ F_{p+1}`. This is the law of apparition.
* `prime_dvd_fib_prime`: if `q` is a prime factor of `F_p`, where `p` is prime and `p ≠ 5`, then
  `q ≡ ±1 (mod p)`.

The last statement is the classical structure theorem behind the Fibonacci-prime and Wall–Sun–Sun
problems. Every prime factor of `F_p` lies in the progressions `±1 mod p`.

The proofs work in `𝔽_p[√5] = AdjoinRoot (X² - 5)`. There Euler's criterion gives
`√5^p = ε √5`. The golden ratio `φ = (1 + √5)/2` satisfies `φ^(n+1) = F_{n+1} φ + F_n`, and the
Frobenius map sends `φ` to `φ` or to `1 - φ`.
-/

namespace FibApparition

open Polynomial

/-- The polynomial `X² - 5` over `ZMod p`. -/
noncomputable abbrev f5 (p : ℕ) : (ZMod p)[X] := X ^ 2 - C 5

theorem deg_f5 (p : ℕ) [Fact p.Prime] : (f5 p).degree = 2 := by
  rw [f5, degree_X_pow_sub_C (by norm_num)]; rfl

/-- The core computation in `𝔽_p[√5]`. -/
theorem core {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p)) ∧
    (legendreSym p 5 = 1 → (Nat.fib (p - 1) : ZMod p) = 0) ∧
    (legendreSym p 5 = -1 → (Nat.fib (p + 1) : ZMod p) = 0) := by
  set R := AdjoinRoot (f5 p)
  set ι := AdjoinRoot.of (f5 p)
  set s : R := AdjoinRoot.root (f5 p)
  set ε : ℤ := legendreSym p 5 with hε
  have hinj : Function.Injective ι :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by rw [deg_f5]; norm_num)
  have : CharP R p := charP_of_injective_algebraMap (R := ZMod p) (A := R) hinj p
  have s_sq : s ^ 2 = 5 := by
    have h := AdjoinRoot.eval₂_root (f5 p)
    simp [f5, sub_eq_zero] at h
    rw [show (AdjoinRoot.of (X ^ 2 - C 5 : (ZMod p)[X])) 5 = 5 from map_ofNat _ 5] at h
    exact h
  have coeff0 : ∀ c d : ZMod p, ι c * s + ι d = 0 → c = 0 := by
    intro c d h
    have hm : AdjoinRoot.mk (f5 p) (C c * X + C d) = 0 := by
      simpa [AdjoinRoot.mk_C, AdjoinRoot.mk_X, ι, s] using h
    rw [AdjoinRoot.mk_eq_zero] at hm
    have hlt : (C c * X + C d).degree < (f5 p).degree := by
      rw [deg_f5]; exact lt_of_le_of_lt degree_linear_le (by norm_num)
    have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hm hlt
    have := congrArg (fun q => coeff q 1) h0
    simpa using this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  set h : R := ι (2 : ZMod p)⁻¹
  have two_inv : 2 * h = 1 := by
    rw [show (2 : R) = ι 2 from (map_ofNat ι 2).symm, ← map_mul, mul_inv_cancel₀ h2, map_one]
  -- `√5^p = ε √5`
  have s_pow : s ^ p = ι (ε : ZMod p) * s := by
    have hl := legendreSym.eq_pow (p := p) 5
    have : s ^ p = s ^ (2 * (p / 2)) * s := by
      rw [← pow_succ]; congr 1
      have := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).2 hp2; omega
    rw [this, pow_mul, s_sq]
    have h5' : (5 : R) ^ (p / 2) = ι ((5 : ZMod p) ^ (p / 2)) := by rw [map_pow, map_ofNat]
    rw [h5', show ((5 : ZMod p) ^ (p / 2)) = (((5 : ℤ) : ZMod p) ^ (p / 2)) by norm_num, ← hl]
  -- the golden ratio
  set w : R := h * (1 + s)
  have w_sq : w ^ 2 = w + 1 := by
    simp only [w]; linear_combination h ^ 2 * s_sq + (h * (3 + s) + 1) * two_inv
  have w_pow : ∀ n : ℕ, w ^ (n + 1) = (Nat.fib (n + 1) : R) * w + Nat.fib n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.fib_add_two]; push_cast
      linear_combination (Nat.fib (n + 1) : R) * w_sq
  -- extracting the `w`-coefficient
  have wcoeff : ∀ a b : ZMod p, ι a * w + ι b = 0 → a = 0 := by
    intro a b hab
    have key : ι (a * (2 : ZMod p)⁻¹) * s + ι (a * (2 : ZMod p)⁻¹ + b) = 0 := by
      simp only [map_mul, map_add]; simp only [w] at hab; linear_combination hab
    rcases mul_eq_zero.1 (coeff0 _ _ key) with h' | h'
    · exact h'
    · exact absurd h' (inv_ne_zero h2)
  have hh : h ^ p = h := by simp only [h, ← map_pow, ZMod.pow_card]
  have w_frob : w ^ p = h * (1 + ι (ε : ZMod p) * s) := by
    have : w ^ p = h ^ p * (1 + s ^ p) := by
      simp only [w]; rw [mul_pow, add_pow_char, one_pow]
    rw [this, hh, s_pow]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  have e_p := w_pow k
  rw [← hk] at e_p
  refine ⟨?_, ?_, ?_⟩
  · -- `F_p = ε`
    have : ι ((Nat.fib p : ZMod p) - (ε : ZMod p)) * w
        + ι ((Nat.fib k : ZMod p) + ((ε : ZMod p) - 1) * (2 : ZMod p)⁻¹) = 0 := by
      simp only [map_sub, map_natCast, map_add, map_one, map_mul]
      have := e_p.symm.trans w_frob
      simp only [w, h] at this ⊢
      linear_combination this
    exact sub_eq_zero.1 (wcoeff _ _ this)
  · intro h1
    have hw : w ^ p = w := by rw [w_frob, h1]; simp [w]
    -- `w (w - 1) = 1`, so `w^(p-1) = 1`
    have hunit : w * (w - 1) = 1 := by linear_combination w_sq
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hp.out.two_le; omega⟩
    have hk1 : w ^ k = 1 := by
      have : w ^ k * w = w := by rw [← pow_succ, ← hk, hw]
      calc w ^ k = w ^ k * (w * (w - 1)) := by rw [hunit, mul_one]
        _ = (w ^ k * w) * (w - 1) := by ring
        _ = 1 := by rw [this, hunit]
    have e_k := w_pow j
    rw [← hj, hk1] at e_k
    have : ι (Nat.fib k : ZMod p) * w + ι ((Nat.fib j : ZMod p) - 1) = 0 := by
      simp only [map_sub, map_natCast, map_one]; linear_combination -e_k
    have h0 := wcoeff _ _ this
    rwa [show p - 1 = k by omega]
  · intro h1
    have hw : w ^ p = 1 - w := by
      rw [w_frob, h1]; simp only [w, Int.cast_neg, Int.cast_one, map_neg, map_one]
      linear_combination two_inv
    have hp1 : w ^ (p + 1) = -1 := by rw [pow_succ, hw]; linear_combination -w_sq
    have e := w_pow p
    rw [hp1] at e
    have : ι (Nat.fib (p + 1) : ZMod p) * w + ι ((Nat.fib p : ZMod p) + 1) = 0 := by
      simp only [map_add, map_natCast, map_one]; linear_combination -e
    exact wcoeff _ _ this

/-- `F_p ≡ (5/p) (mod p)` for odd primes `p`. -/
theorem fib_prime_mod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p) := (core hp2).1

/-- If `(5/p) = 1`, then `p ∣ F_{p-1}`. -/
theorem dvd_fib_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : legendreSym p 5 = 1) : p ∣ Nat.fib (p - 1) :=
  (ZMod.natCast_eq_zero_iff _ _).1 ((core hp2).2.1 h)

/-- If `(5/p) = -1`, then `p ∣ F_{p+1}`. -/
theorem dvd_fib_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : legendreSym p 5 = -1) : p ∣ Nat.fib (p + 1) :=
  (ZMod.natCast_eq_zero_iff _ _).1 ((core hp2).2.2 h)

/-- **Law of apparition.** Every prime `q ≠ 5` divides `F_{q-1}` or `F_{q+1}`. -/
theorem dvd_fib_pred_or_succ {q : ℕ} (hq : q.Prime) (hq5 : q ≠ 5) :
    q ∣ Nat.fib (q - 1) ∨ q ∣ Nat.fib (q + 1) := by
  have := Fact.mk hq
  by_cases hq2 : q = 2
  · subst hq2; right; decide
  have h0 : ((5 : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have : (q : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd 5 q).1 h
    have : q ∣ 5 := by exact_mod_cast this
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 this)
  rcases legendreSym.eq_one_or_neg_one q h0 with h | h
  · exact Or.inl (dvd_fib_pred hq2 h)
  · exact Or.inr (dvd_fib_succ hq2 h)

/-- **Prime factors of `F_p`.** If `p` is prime, `p ≠ 5`, and `q` is a prime factor of `F_p`, then
`q ≡ ±1 (mod p)`. -/
theorem prime_dvd_fib_prime {p q : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (hq : q.Prime)
    (hqp : q ∣ Nat.fib p) : q % p = 1 ∨ q % p = p - 1 := by
  -- `q ≠ 5`: otherwise `5 ∣ F_{gcd(p,5)} = F_1`
  have hq5 : q ≠ 5 := by
    rintro rfl
    have h := Nat.fib_gcd p 5
    have hg : Nat.gcd p 5 = 1 :=
      (Nat.coprime_primes hp Nat.prime_five).2 hp5
    rw [hg, Nat.fib_one] at h
    have : 5 ∣ Nat.gcd (Nat.fib p) (Nat.fib 5) := Nat.dvd_gcd hqp (by decide)
    rw [← h] at this; omega
  -- `q ∣ F_{q ∓ 1}`; combine with `q ∣ F_p` via `gcd(F_a, F_b) = F_{gcd(a,b)}`
  have key : ∀ m, q ∣ Nat.fib m → p ∣ m := by
    intro m hm
    by_contra hpm
    have hg : Nat.gcd p m = 1 := (Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm))
    have h := Nat.fib_gcd p m
    rw [hg, Nat.fib_one] at h
    have : q ∣ Nat.gcd (Nat.fib p) (Nat.fib m) := Nat.dvd_gcd hqp hm
    rw [← h] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have hq2 := hq.two_le
  rcases dvd_fib_pred_or_succ hq hq5 with h | h
  · left
    have := key _ h
    have hp1 : 1 < p := hp.one_lt
    obtain ⟨c, hc⟩ := this
    have : q = p * c + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hp1
  · right
    obtain ⟨c, hc⟩ := key _ h
    have hp1 : 1 < p := hp.one_lt
    rcases c with _ | c
    · simp at hc
    · have : q = p * c + (p - 1) := by
        have : q + 1 = p * c + p := by rw [hc]; ring
        omega
      rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

end FibApparition
