# Classic theorems, formalized in Lean 4

Machine-checked Lean 4 + Mathlib proofs of classical theorems that had no Lean formalization.
Each file states the theorem in Mathlib's language, has a module docstring with the proof idea,
and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement | File |
|---|---|---|
| **Mycielski's theorem** (1955) | For every `n` there is a finite triangle-free graph with chromatic number `n`; `χ(μ(G)) = χ(G) + 1` | `LeanClassics/Mycielski.lean` |
| **Proth's theorem** (1878) | `N = k·2ⁿ + 1`, `k` odd, `k < 2ⁿ`, `a^((N−1)/2) ≡ −1 (mod N)` ⟹ `N` prime | `LeanClassics/Proth.lean` |
| **Rédei's theorem** (1934) | Every finite tournament has a Hamiltonian path | `LeanClassics/Redei.lean` |
| **Bondy's theorem** (1972) | `n` distinct subsets of an `n`-set stay distinct after deleting some element | `LeanClassics/BondySets.lean` |

```bash
lake exe cache get
lake build
```

## Part of a larger set

These four complete a set of ten formalizations, all written with Claude (Anthropic) under my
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

— Rotem Ashkenazi
