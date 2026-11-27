# Classic theorems, formalized in Lean 4

Machine-checked Lean 4 + Mathlib proofs of classical theorems that, when written, were listed as
unformalized in Mathlib's `docs/1000.yaml` and had no Lean proof I could find.
Each file states the theorem in Mathlib's language, has a module docstring with the proof idea,
and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement | File |
|---|---|---|
| **Mycielski's theorem** (1955) | For every `n` there is a finite triangle-free graph with chromatic number `n`; `χ(μ(G)) = χ(G) + 1` | `LeanClassics/Mycielski.lean` |
| **Proth's theorem** (1878) | `N = k·2ⁿ + 1`, `k` odd, `k < 2ⁿ`, `a^((N−1)/2) ≡ −1 (mod N)` ⟹ `N` prime | `LeanClassics/Proth.lean` |
| **Rédei's theorem** (1934) | Every finite tournament has a Hamiltonian path | `LeanClassics/Redei.lean` |
| **Bondy's theorem** (1972) | `n` distinct subsets of an `n`-set stay distinct after deleting some element | `LeanClassics/BondySets.lean` |

### Batch 2 (21 theorems)

| Theorem | Main declaration(s) | File |
|---|---|---|
| Van Aubel's theorem | `VanAubel.sub_eq_I_mul`, `VanAubel.norm_eq` | `VanAubel.lean` |
| Napoleon's theorem | `Napoleon.equilateral` | `Napoleon.lean` |
| Pompeiu's theorem | `Pompeiu.triangle_inequalities` | `Pompeiu.lean` |
| Nicomachus's theorem | `Nicomachus.sum_range_pow_three` | `Nicomachus.lean` |
| Euler's rotation theorem | `EulerRotation.exists_fixed_axis` | `EulerRotation.lean` |
| Thābit ibn Qurra's rule | `ThabitIbnQurra.amicable` | `ThabitIbnQurra.lean` |
| Monge's theorem | `Monge.collinear_extCenter` | `Monge.lean` |
| Stolz–Cesàro theorem | `StolzCesaro.tendsto_div` | `StolzCesaro.lean` |
| Kőnig's theorem (bipartite) | `Konig.card_le_of_isMatching_of_isCover`, `Konig.exists_isMatching_isCover_card_eq` | `Konig.lean` |
| Hinge theorem | `Hinge.dist_lt_dist` | `Hinge.lean` |
| Angle bisector theorem | `AngleBisector.dist_mul_eq` | `AngleBisector.lean` |
| Wolstenholme's theorem | `Wolstenholme.choose_modEq` | `Wolstenholme.lean` |
| Midy's theorem | `Midy.halves_add` | `Midy.lean` |
| Gauss–Markov theorem | `GaussMarkov.posSemidef_sub` | `GaussMarkov.lean` |
| Mirsky–Newman theorem | `MirskyNewman.not_injective` | `MirskyNewman.lean` |
| Hjelmslev's theorem | `Hjelmslev.collinear_midpoints` | `Hjelmslev.lean` |
| Intercept theorem | `Intercept.parallel_iff` | `Intercept.lean` |
| Van Schooten's theorem | `VanSchooten.dist_eq_add` | `VanSchooten.lean` |
| Lami's theorem | `Lami.norm_mul_sin` | `Lami.lean` |
| Riemann series theorem | `RiemannSeries.exists_perm_tendsto` | `RiemannSeries.lean` |
| Erdős–Gallai theorem | `ErdosGallai.erdos_gallai'` | `ErdosGallai.lean` |

All files live in `LeanClassics/`.

```bash
lake exe cache get
lake build
```

## Part of a larger set

Together with the projects below this is a set of 31 formalizations, all written with Claude (Anthropic) under my
direction:

| # | Result | Repository | Linked from |
|---|---|---|---|
| 1 | Bondy's lower bound for pancyclic graphs (Erdős #1016) | [erdos-1016-lean](https://github.com/rotem4997/erdos-1016-lean) | formal-conjectures PR #8422 |
| 2 | Burning number of paths, `b(Pₙ) = ⌈√n⌉` | [burning-number-lean](https://github.com/rotem4997/burning-number-lean) | formal-conjectures PR #8429 |
| 3 | Graham–Pollak theorem, `bp(Kₙ) = n − 1` | [graham-pollak-lean](https://github.com/rotem4997/graham-pollak-lean) | formal-conjectures PR #8430 |
| 4 | Rowland's prime-generating recurrence | [rowland-lean](https://github.com/rotem4997/rowland-lean) | formal-conjectures PR #8431 |
| 5 | Gyárfás: `Pₜ`-free graphs are χ-bounded | [gyarfas-path-lean](https://github.com/rotem4997/gyarfas-path-lean) | formal-conjectures PR #8433 |
| 6 | Brooks' theorem, `χ(G) ≤ Δ(G)` | [brooks-lean](https://github.com/rotem4997/brooks-lean) | Mathlib 1000+ theorems PR #46631 |
| 7–10 | Mycielski, Proth, Rédei, Bondy | this repository | Mathlib 1000+ theorems PR #46631 |
| 11–31 | Batch 2 above | this repository | — |

— Rotem Ashkenazi
