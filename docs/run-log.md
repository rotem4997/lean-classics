# Lean proof factory — run 1 (2026-11-27, started 16:17 Asia/Jerusalem)
- 16:20 target selection from Mathlib docs/1000.yaml missing list. Shortlist: Mycielski, Sophie Germain, Proth, Wolstenholme, Kőnig (graph), Rédei, Bondy.
- 16:22 dedupe: Mathlib master grep (none for Mycielski); web: Mycielski only in Mizar (SCMYCIEL), Sophie Germain in Isabelle AFP. No Lean found.
- 16:23 chose **Mycielski's theorem** (Q504843): triangle-free graphs of every chromatic number.
- 16:22 Mycielski proved (χ(μG) = χ(G)+1, triangle-free preserved, ∀ n ∃ triangle-free G with χ = n), ~130 lines, standard axioms. Wall time ~5 min.
- 16:24 dedupe Rédei (tournament Hamiltonian path), Proth, Bondy: no Lean formalization found. Next: Proth, Rédei.
- 16:24 Proth's theorem proved (both ℕ-divisibility and ZMod forms, sanity example N=13), ~80 lines.
- 16:25 Rédei's theorem proved (tournament Hamiltonian path via insertion), ~60 lines, compiled first try.
- 16:28 Bondy's theorem (induced subsets) proved with a graph-free induction (|F| ≥ |critical elements| + 1), ~110 lines. 4 theorems in 11 minutes.
- 16:31 packaged rotem4997/lean-classics (strict build ok), added 4 entries to Mathlib 1000.yaml PR #46631 (YAML validated).
- 16:32 run complete: 4 new theorems formalized, published (rotem4997/lean-classics) and submitted (Mathlib PR #46631 update). Session total: 10 formalizations.

# Run 2 — target 50 total (started 16:35)
- 16:39 batch 1 done: Van Aubel, Napoleon, Pompeiu, Nicomachus, Euler rotation (total 15)
- 16:42 Thābit ibn Qurra proved (amicable pairs via σ multiplicativity). Total 16. (User asked about #46631: checked, no review yet — only CI passed.)
- 16:43 Monge (collinear external centres of similitude) + Stolz–Cesàro proved. Total 18.
- 16:45 Kőnig's theorem (graph theory) proved via Hall with d dummy vertices. Total 19.
- 16:46 Hinge theorem (Euclid I.24) + angle bisector theorem proved. Total 21.
- 16:48 Wolstenholme's theorem proved (C(2p-1,p-1) ≡ 1 mod p^3, via Σ C(p,k)^2 and power sums in ZMod p). Total 22.
- 16:50 Midy's theorem + Gauss–Markov (covariance/matrix form) proved. Total 24.
- 16:52 Mirsky–Newman proved (power series identity, evaluated at primitive root of unity) — compiled on first full attempt. Total 25.
- 16:53 Hjelmslev (via Mazur–Ulam) + intercept theorem proved. Total 27.
- 16:55 Van Schooten (via Mathlib's Ptolemy) + Lami (Gram determinants) proved. Total 29.
- 17:04 Batch 2 integrated (one file per theorem), lake --wfail build clean, pushed to lean-classics. Starting Ore.
- 17:12 Ore skipped (open Mathlib PR #34481 by Shao Yu), Sophie Germain skipped (open Mathlib PR #38035), de Bruijn–Erdős skipped (already Mathlib HasLines.card_le). RIEMANN SERIES THEOREM proved (~330 lines, greedy rearrangement via Nat.nth). Total 30.
- 17:25 ERDŐS–GALLAI THEOREM proved (551 lines; TVW subrealizations, 7 edge-swap ops + counting). Total 31.
