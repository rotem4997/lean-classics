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

# Erdős 710: handoff for the next session (28 Nov 2026)

**Goal of the next session:** prove that greedy (process `k = n, n−1, …, 1`, giving each `k` its
smallest free multiple in `(n, n+L]`) succeeds for `L = (c + o(1)) n√(log n)` with `c < 1.7398`.
That would improve the Erdős–Pomerance (1980) upper-bound constant. Data says greedy behaves like
`0.87 n√(log n)`. First read the Erdős–Pomerance upper-bound proof (Indag. Math. 42, 1980), since
their argument is probably greedy-like.

## Update (28 Nov 2026, later session)
See `UPPER_BOUND_NOTES.md`.
- EP's 1.7398 is reproduced exactly by a load model (`ub_model.py`). Its binding constraint is
  the class of multiples of the single large-range multiplier; without that class the method
  gives 0.763.
- New "stacked prime chain" (μ(k) ≈ (n/k)², consecutive primes) gives C ≈ 1.25 in the model.
- Two gaps remain: prime-gap regularity (fix: P⁺-indexed spreading plus Huxley), and
  re-routing collisions. Greedy itself was not analysed.

- Later the same day: `CONDITIONAL_PROOF.md` gives c₁ = 1.6417 < 1.7398, conditional on
  Hardy–Littlewood via Gallagher's Poisson theorem. The deterministic chain has no collisions.
  Open: an unconditional version (random spreading would give about 1.25, blocked by
  contention at special k), and an analytic proof that the full block is the worst case
  (currently a grid check).

## Established (all in this folder, all pushed)
- Exact values: f(10⁵)=226701, f(10⁶)=2450305, f(3·10⁶)=7570501, f(10⁷)=26110551, f(10⁸)=276630465.
  - Up to 3·10⁶: `hk710.c`.
  - 10⁷ and 10⁸: lower bounds from `smoothchk.cpp`, upper bounds from `decomp710.cpp`.
- Lean: `LeanClassics/Erdos710Decomp.lean`, `Erdos710.decomposition` (large-prime split). It is
  elementary and not Mathlib-worthy; it is a certified computational tool.
- Structure:
  - `ystar.cpp`: for all n ≤ 10⁴, f(n) is forced by the 31-smooth k.
  - `sep710.cpp`: routing targets by P⁺(t) is lossless down to w ≈ 8.5 log n.
  - `cls710.cpp`: each prime class has about 17% slack.
  - `hk710v.c V`: the Hall violator at 10⁵ is all 31-smooth in (n/11.3, n].
- Negative results:
  - smooth→smooth separation needs 1.1–1.6× the window;
  - explicit fractional weightings (`frac710.cpp`, `mwu710.cpp`) need 2.7× or more, and the ratio grows;
  - greedy (`greedy710.cpp`) tracks n√log n, not the conjectured n√(log n/log log n).

## Literature (checked 28 Nov 2026)
- Problem 710: no progress since 1980.
- Problem 711 (worst shift F(n)): van Doorn (Integers 2026), Kominers (arXiv:2607.10431),
  Chen–Korsky (arXiv:2607.26450).

## Published
- isitsolved: iis:2611.00251, iis:2611.00257 and iis:2611.00262 (iis:2611.00259 was withdrawn).
- Paper draft: Claude doc "Exact values of Erdős 710 at 10^7 and 10^8".
- `open_question.json` is waiting for isitsolved to add a #710 problem slug (feedback FB-28).
- OEIS skipped: their policy bans AI-written comments.

## Constraints
- Rotem wants the long-shot proof pushed but is watching usage.
- Commits carry the Claude co-author trailer, except in formal-conjectures PRs.
