# What to Read — Guide to the Lean 4 Formalization

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see ../LICENSE.

This guide maps the nine headline theorems of *The Hollenbeck–Verbitsky (2010) conjecture is false* (Dave Goel) in [RegistryChallenge.lean](RegistryChallenge.lean) and [RegistrySolution.lean](RegistrySolution.lean) to their proofs in `HVFalse/`, documents every explicit external hypothesis, and credits imported Mathlib machinery.

## 1. Entry Points

- **[RegistryChallenge.lean](RegistryChallenge.lean)** (385 lines, Mathlib-only `module`): self-contained definitions and statements of the 9 compared headline theorems (namespace `HVFalseRegistry`).
- **[RegistrySolution.lean](RegistrySolution.lean)** (298 lines, `module`): proves all 9 headline theorems directly from `HVFalse.Paper.Statements` with no proof holes and zero custom axioms.
- **[comparator.json](comparator.json)**: Palomar comparator target list (`RegistryChallenge` vs `RegistrySolution`, permitted axioms `propext`, `Classical.choice`, `Quot.sound`, `enable_nanoda: true`).
- **[HVFalse/Paper/Statements.lean](HVFalse/Paper/Statements.lean)**: complete 150-claim library covering every numbered result and inline claim of the paper (including the companion Proposition 10, 11, and 13 box-certificate reductions outside `RegistryChallenge.lean`).
- **[AUDIT.md](AUDIT.md)** & **[AUDIT_NOTES.md](AUDIT_NOTES.md)**: auto-generated claim-by-claim `#print axioms` table and proof notes.

## 2. The Nine Compared Headline Theorems

| # | Declaration (`HVFalseRegistry.*`) | Paper Result | External `Prop` Hypotheses | Core Proof Modules |
|---|---|---|---|---|
| 1 | `lemma_2_rigidity` | Lemma 2 (rigidity of `q`-subtrigonometric minorants) | **None (unconditional)** | `Proofs/Sector.lean`, `Proofs/Forcing.lean` |
| 2 | `proposition_5_saddle_valley` | Prop. 5 & Remark 6 (quartic valley, `H > 0`, `¬ TwoVar` at cutoff) | **None (unconditional)** | `Proofs/SaddleSigns.lean`, `Proofs/SaddleTaylor.lean`, `Proofs/SaddleValley.lean`, `Proofs/RemarkH.lean`, `Proofs/R2.lean` |
| 3 | `proposition_7_explicit_point_failure` | Prop. 7 (`Γ - e < -4.1×10⁻⁴` & `10⁻¹⁸` enclosure at `(3/2, 3.98, log(9/5), π/2)`) | **None (unconditional)** | `Proofs/Small.lean`, `Proofs/SmallB.lean` |
| 4 | `proposition_4_failure_criterion` | Prop. 4 (one failure point refutes `(HV)` on `L^p(T)`) | `HKVThm21` only | `Proofs/Envelope.lean`, `Proofs/ColeHom.lean`, `Proofs/FailLift.lean`, `Proofs/DensityLp.lean` (`hvIneq_of_lp`) |
| 5 | `theorem_A_conjecture_false` | Theorem A (disproof on `[s₁(p), sec²(π/(2p))]` for all `p ∈ (4/3, 2)`) | `HKVThm21` only | `Proofs/SaddleValley.lean`, `Proofs/Threshold.lean`, `Proofs/TheoremA.lean` |
| 6 | `corollary_9_failure_interval` | Corollary 9 (failure on `[3.98, 4]` at `p = 3/2`) | `HKVThm21` only | `Proofs/Small.lean`, `Proofs/FromFail.lean` |
| 7 | `proposition_8_explicit_counterexample` | Prop. 8 (explicit `z, w ∈ H^{3/2}(𝔻)` and `f = z + w̄ ∈ L^{3/2}(T)` counterexample) | `z, w ∈ H^{3/2}`, `w(0) = 0`: **None**; violation: `ExplicitIntegralEnclosure` only (0 cited papers) | `Proofs/HardyBound.lean`, `Proofs/HandStep.lean`, `Proofs/FinalRows.lean` |
| 8 | `theorem_B_and_exact_range_dichotomy` | Theorem B & exact `p ≤ 4/3` range dichotomy | Trig-poly "if": **None**; `L^p` iff: `HKVThm21`, `HV2000Riesz`; threshold & dichotomy: all 5 cited-paper hypotheses | `Proofs/LocGlob.lean`, `Proofs/UComp.lean`, `Proofs/Threshold.lean`, `Proofs/ThresholdB.lean`, `Proofs/DensityLp.lean`, `Proofs/R572.lean` |
| 9 | `proposition_14_best_constant` | Prop. 14 (`C* = λ*^{1/p} C_{s,p}` variational formula) | `HKVThm21`, `HV2000Riesz`, `MM2022LowerBound` | `Proofs/VComp.lean`, `Proofs/LamIf.lean`, `Proofs/ColeHom.lean`, `Proofs/Truec.lean` |

## 3. Explicit External Hypotheses (Zero Custom Lean Axioms)

Every external input is stated as a plain `Prop` definition (both in `HVFalse/Cited/` and verbatim in `RegistryChallenge.lean`) and verified symbol-by-symbol against its primary source:

1. `HKVThm21` — Hollenbeck, Kalton & Verbitsky, *Studia Math.* 157 (2003), Theorem 2.1 (Cole's theorem, necessary direction).
2. `HV2000Riesz` — Hollenbeck & Verbitsky, *J. Funct. Anal.* 175 (2000), max-norm bound for `P₊, P₋` on trigonometric polynomials for `1 < p ≤ 2`.
3. `MelEq37` — Melentijević, *Math. Ann.* 388 (2024), eq. (37) (`TwoVar` at `s = sec²(π/(2p))` for `1 < p ≤ 4/3`).
4. `JagEq2` — Jaguzović, *Izv. Math.* 90 (2026), eq. (2) (`TwoVar` at `s = p/(p-1)` for `4/3 < p < 2`).
5. `MM2022LowerBound` — Melentijević & Marković, *Potential Anal.* 59 (2023), Section 2 lower bound on valid constants for `(HV)` on `L^p(T)`.
6. `ExplicitIntegralEnclosure` — Arb-certified quadrature enclosure for `1/(2π) ∫₀^{2π} G(z(e^{iθ}), w(e^{iθ})) dθ` in Proposition 8 (reproducible via `programs/` on the paper's `v5.72` release tag).

Note that `Demailly (4.24)` (regularized upper envelope of subharmonic functions, `Proofs/Envelope.lean`), plurisubharmonicity / sub-mean-value composition (`Proofs/LocGlob.lean`, `Proofs/UComp.lean`, `Proofs/VComp.lean`), the Phragmén–Lindelöf `q`-subtrigonometric convexity step (`Proofs/Sector.lean`), and `H(p, u(p)) > 0` on `(4/3, 2)` (`Proofs/SaddleSigns.lean`) are **all proved inside Lean** from Mathlib with zero external hypotheses.

## 4. Imported Mathlib Machinery & `decide` Disclosure

The formalization builds on standard Mathlib `v4.35.0` libraries, notably:
- Complex and real analysis: `Complex.arg`, `Complex.log`, `Complex.exp_bound'`, `Real.exp_bound`, `Real.pi_gt_d20` / `Real.pi_lt_d20`, real/complex `rpow`, trigonometric and hyperbolic calculus (`HasDerivAt`, Taylor remainders, convexity).
- Measure theory, `L^p` spaces, and Fourier analysis on `AddCircle (2 * π)`: `MeasureTheory.Lp`, `eLpNorm`, Fatou's lemma (`Lp.eLpNorm_lim_le_liminf_eLpNorm`), `fourierCoeff`, `span_fourier_closure_eq_top` (density of trigonometric polynomials), `circleAverage`, and `intervalIntegral`.
- Complex potential and polynomial infrastructure: `Polynomial`, `UpperSemicontinuous`, `DifferentiableOn`, Cauchy integral / maximum principle lemmas, and `IsGLB` / `IsLeast`.

**`decide` / `native_decide` audit:**
- Zero `native_decide` anywhere in `lean/`.
- Across all 9 compared targets in `RegistryChallenge.lean` / `RegistrySolution.lean`, there are zero finite-enumeration `decide` proofs (`Proofs/SaddleTaylor.lean` lines 38 and 41 use only `by decide : Even 2` and `by decide : Even 4`).
- Kernel-checked `decide +kernel` over `Fin 115` appears only in two companion cell-table lemmas outside `RegistryChallenge.lean` (`Proofs/BoxReductions.lean:45` `falseWidth_lt_one` and `Paper/Statements.lean:750` `C21b_false_width_range`).
