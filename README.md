# Disproof of the Hollenbeck–Verbitsky (2010) Conjecture — Lean 4 Formalization

Pure Apache-2.0 Lean 4.35.0 formalization snapshot (`palomar/v5.73`) for:

> Dave Goel, *The Hollenbeck–Verbitsky (2010) conjecture is false*,
> DOI: [10.5281/zenodo.23728902](https://doi.org/10.5281/zenodo.23728902)

*(The companion Arb/mpmath interval-arithmetic programs and verification logs live on the paper's `v5.72` release tag under `programs/`.)*

## What Is Formalized and Compared

All Lean proofs in `lean/HVFalse/` and `lean/RegistrySolution.lean` build in Lean `4.35.0` `module` mode from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with **zero custom Lean axioms**, **zero `native_decide`**, and **no proof holes** in `lean/HVFalse/` or `lean/RegistrySolution.lean`. Every cited literature theorem and Proposition 8's Arb-certified quadrature enclosure is passed explicitly as a named `Prop` hypothesis.

The self-contained Mathlib-only Palomar challenge ([lean/RegistryChallenge.lean](lean/RegistryChallenge.lean)) compares nine headline theorems against [lean/RegistrySolution.lean](lean/RegistrySolution.lean) (configured in [lean/comparator.json](lean/comparator.json)):

1. **`HVFalseRegistry.lemma_2_rigidity`** (Lemma 2 — *unconditional*): rigidity of `(p/2)`-subtrigonometric minorants `φ ≤ Γ` (`φ = e` on `[-π/p, π/p]`, `φ ≥ e` on `[-π, π]`, hence `TwoVar p s`).
2. **`HVFalseRegistry.proposition_5_saddle_valley`** (Proposition 5 & Remark 6 — *unconditional*): sign change of `H` at `p = 4/3`, positivity `K > 0`, `H > 0`, `Q₄(p) < 0` on `(4/3, 2)`, quartic parabolic valley expansion `Γ - e = Q₄(p) y⁴ + O(y⁶)`, negativity for small `y ≠ 0`, and `¬ TwoVar p (sec²(π/(2p)))` for every `p ∈ (4/3, 2)`.
3. **`HVFalseRegistry.proposition_7_explicit_point_failure`** (Proposition 7 — *unconditional*): certified pointwise failure `Γ - e < -4.1 × 10⁻⁴` and `10⁻¹⁸`-enclosure at `(p, s, y, t) = (3/2, 3.98, log(9/5), π/2)`.
4. **`HVFalseRegistry.proposition_4_failure_criterion`** (Proposition 4 — given `HKVThm21` only): a single failure point `Γ(y, t) < e(t)` refutes `(HV)` on `L^p(T)` with `C_{s,p}`.
5. **`HVFalseRegistry.theorem_A_conjecture_false`** (Theorem A — given `HKVThm21` only): disproof of the Hollenbeck–Verbitsky (2010) conjecture on `[s₁(p), sec²(π/(2p))]` for every `p ∈ (4/3, 2)`.
6. **`HVFalseRegistry.corollary_9_failure_interval`** (Corollary 9 — given `HKVThm21` only): failure of `(HV)` with `C_{s, 3/2}` for every `s ∈ [3.98, 4]` at `p = 3/2`.
7. **`HVFalseRegistry.proposition_8_explicit_counterexample`** (Proposition 8 — *zero cited-paper hypotheses*): unconditional Hardy-space membership `z, w ∈ H^{3/2}(𝔻)` and `w(0) = 0` for every `δ ∈ (0, 2π)`, and violation of `(HV)` in `L^{3/2}(T)` by `f = z + w̄` at `(p, s) = (3/2, 3.98)` given only `ExplicitIntegralEnclosure`.
8. **`HVFalseRegistry.theorem_B_and_exact_range_dichotomy`** (Theorem B & exact `p ≤ 4/3` dichotomy): unconditional `TwoVar → HVIneq` on trigonometric polynomials; full `L^p(T)` equivalence `HVIneqLp ↔ TwoVar` given `HKVThm21` and `HV2000Riesz`; and threshold `s₀(p)`, `IsLeast` characterization, and exact `p ≤ 4/3` range dichotomy given all five cited-paper hypotheses.
9. **`HVFalseRegistry.proposition_14_best_constant`** (Proposition 14 — given `HKVThm21`, `HV2000Riesz`, `MM2022LowerBound`): variational formula `C* = λ*^{1/p} C_{s,p}` for the best constant on `L^p(T)`.

## Reproduce Locally

```bash
cd lean
lake exe cache get
bash scripts/check.sh
```

See [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), [lean/AUDIT.md](lean/AUDIT.md), and [lean/formalization.yaml](lean/formalization.yaml) for the complete claim-by-claim map, external-hypothesis trust surface, and Mathlib credits.

## License

Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
