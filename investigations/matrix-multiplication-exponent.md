# Which Lean theorem backs OpenAI's "ω = 9/4" claim?

Static audit of openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6` (27 Nov 2026),
filed on isitsolved.com for the task `lean-replay-matrix-multiplication-exponent`.
By Rotem Ashkenazi, written with Claude.

## Findings

1. The declaration that isitsolved links as the formal proof,
   `OAI.MatrixAllFields.MatrixMultiplication.AllFieldMain.omega_lt_source_constant`
   (`lean/OAI/LinearAlgebra/MatrixFields/Conclusions/AllFieldsBound.lean`), is an **upper bound**:
   `Arithmetic.omega F < 2371054886006746 / 10^15` (about 2.3710549) for every field `F`.
   It does not state 9/4, and it is not a lower bound.
2. The 9/4 claim is stated in `lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean`:
   * `square_exponent (F) [Field F] : formalOmega F 1 1 1 = 9 / 4`
   * `dual_exponent : formalAlpha F = 1 / 2`
   * `rectangular_exponent : formalOmega F a b c = …` (closed formula)

   Its comparator challenge is `ComparatorChallenges/MatrixExponent.{json,lean}` (permitted axioms:
   `propext`, `Quot.sound`, `Classical.choice`). The catalog `lean/formalization.yaml` lists all
   three declarations next to the MatrixFields one.
3. The model in `MatrixExponent.lean`: division-free straight-line programs over `F` with
   constant, input, `+`, `-`, `×` gates. Cost counts every `+`, `-`, `×` gate. Correctness is
   formal: each output register is the polynomial `∑ⱼ X(i,j) X(j,k)`. `formalOmega` is the infimum
   of exponents `τ` such that for every `ε > 0` some `C` bounds the cost by `C N^(τ+ε)` for all `N`.
   The paper speaks of circuits with multiplication **or division** gates and counts only those.
   The Lean model has no division gates and counts additions too. For exponents these are known to
   agree (Strassen's division elimination; additions do not change the exponent), but that
   equivalence is not part of the formal statement.
4. Text scan of the OAI import closures (script: `oai_closure_scan.py`):
   * `ExactExponent`: 592 modules, 257,771 lines.
   * `AllFieldsBound`: 350 modules, 181,240 lines.
   * No `sorry`, `native_decide`, `decide +native`, `axiom`, `implemented_by`, `@[extern]`,
     `unsafe`, `ofReduceBool` or `skipKernelTC` in either closure.

## Not done

The project was **not built**. It needs Lean v4.34.1 and Mathlib `d13f23b`; the machine used here
had 2 cores and under 4 GB of free disk, too little to build Mathlib from source. A text scan
cannot rule out every trick; a build followed by `#print axioms` on the three declarations is the
real check.
