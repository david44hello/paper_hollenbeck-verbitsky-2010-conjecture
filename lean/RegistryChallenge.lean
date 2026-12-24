-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Palomar Registry Challenge — Disproof of the Hollenbeck–Verbitsky (2010) Conjecture

Self-contained Mathlib-only challenge for the nine headline theorems of
*The Hollenbeck–Verbitsky (2010) conjecture is false* (Dave Goel):

1. `lemma_2_rigidity` (Lemma 2, unconditional): rigidity of `(p/2)`-subtrigonometric minorants
   `φ ≤ Γ` (`φ = e` on `[-π/p, π/p]`, `φ ≥ e` on `[-π, π]`, hence `TwoVar p s`).
2. `proposition_5_saddle_valley` (Proposition 5 & Remark 6, unconditional): sign change of `H` at
   `p = 4/3`, positivity `K > 0`, `H > 0`, `Q₄(p) < 0` on `(4/3, 2)`, fourth-order parabolic
   saddle-valley expansion `Γ - e = Q₄(p) y⁴ + O(y⁶)`, negativity along the valley for small
   `y ≠ 0`, and failure `¬ TwoVar p (sec²(π/2p))` for every `p ∈ (4/3, 2)`.
3. `proposition_7_explicit_point_failure` (Proposition 7, unconditional): explicit certified
   pointwise failure `Γ - e < -4.1 · 10⁻⁴` and `10⁻¹⁸`-enclosure at
   `(p, s, y, t) = (3/2, 3.98, log(9/5), π/2)`.
4. `proposition_4_failure_criterion` (Proposition 4, given `HKVThm21` only): any single failure
   point `Γ(y, t) < e(t)` with `t ∈ [-π, π]` and `0 < s ≤ sec²(π/2p)` implies failure of `(HV)`
   on `L^p(T)` with the conjectured constant `C_{s,p}`.
5. `theorem_A_conjecture_false` (Theorem A, given `HKVThm21` only): for every `p ∈ (4/3, 2)`
   there is `s₁(p) ∈ (0, sec²(π/2p))` such that `(HV)` fails with `C_{s,p}` on all of
   `[s₁(p), sec²(π/2p)]`.
6. `corollary_9_failure_interval` (Corollary 9, given `HKVThm21` only): at `p = 3/2`, `(HV)`
   fails with `C_{s,p}` for every `s ∈ [3.98, 4]`.
7. `proposition_8_explicit_counterexample` (Proposition 8, zero cited-paper hypotheses):
   unconditional Hardy-space membership `z, w ∈ H^{3/2}` and `w(0) = 0` for every
   `δ ∈ (0, 2π)`, and violation of `(HV)` by `f = z + w̄ ∈ L^{3/2}(T)` at `(p, s) = (3/2, 3.98)`
   given only the explicit Arb-certified quadrature enclosure `ExplicitIntegralEnclosure`.
8. `theorem_B_and_exact_range_dichotomy` (Theorem B & exact `p ≤ 4/3` dichotomy):
   unconditional sufficiency `TwoVar p s → HVIneq p s (hvConst p s)` on trigonometric polynomials;
   full `L^p(T)` equivalence `HVIneqLp ↔ TwoVar` given `HKVThm21` and `HV2000Riesz`; and
   threshold `s₀(p)`, `IsLeast` characterization, and exact `p ≤ 4/3` range dichotomy given
   `HKVThm21`, `HV2000Riesz`, `MelEq37`, `JagEq2`, and `MM2022LowerBound`.
9. `proposition_14_best_constant` (Proposition 14, given `HKVThm21`, `HV2000Riesz`,
   `MM2022LowerBound`): variational formula `C* = λ*^{1/p} C_{s,p}` for the best constant on
   `L^p(T)` for all `1 < p < 2` and `0 < s ≤ sec²(π/2p)`.
-/

@[expose] public section

open Real MeasureTheory

namespace HVFalseRegistry

/-! ### Core Analytic & Trigonometric Definitions (Sections 1–2 & 5) -/

/-- `Γ(y, t) = (cosh y + cos t)^{p/2} / (1 + cos(2ϑ))^{p/2} - cosh(sy/2)^{p/s}`, `ϑ = π/(2p)`. -/
noncomputable def Gam (p s y t : ℝ) : ℝ :=
  (cosh y + cos t) ^ (p / 2) / (1 + cos (2 * (π / (2 * p)))) ^ (p / 2) - cosh (s * y / 2) ^ (p / s)

/-- `e(t) = tan(π/(2p)) cos(pt/2)` on `|t| ≤ π`. -/
noncomputable def ee (p t : ℝ) : ℝ := tan (π / (2 * p)) * cos (p / 2 * t)

/-- `H(p, u) = -2(p-1)u² + (3(2-p)² + 2p)u + 3(2-p)² - 2` (Proposition 5). -/
def H (p u : ℝ) : ℝ := -2 * (p - 1) * u ^ 2 + (3 * (2 - p) ^ 2 + 2 * p) * u + 3 * (2 - p) ^ 2 - 2

/-- `K(p, u) = (p - 1)u - 1` (Proposition 5). -/
def K (p u : ℝ) : ℝ := (p - 1) * u - 1

/-- `S(p) = sec²(π/(2p))`. -/
noncomputable def Ssec (p : ℝ) : ℝ := 1 / cos (π / (2 * p)) ^ 2

/-- `u(p) = tan²(π/(2p))`. -/
noncomputable def uu (p : ℝ) : ℝ := tan (π / (2 * p)) ^ 2

/-- `a₀₂(p) = p K(p, u(p)) / 8`. -/
noncomputable def a02 (p : ℝ) : ℝ := p * K p (uu p) / 8

/-- `a₂₁(p) = p(2 - p) tan(π/(2p)) sec²(π/(2p)) / 16`. -/
noncomputable def a21 (p : ℝ) : ℝ := p * (2 - p) * tan (π / (2 * p)) * Ssec p / 16

/-- Parabolic valley coefficient `a₂₁(p) / (2 a₀₂(p))` of Proposition 5. -/
noncomputable def valleyC (p : ℝ) : ℝ := a21 p / (2 * a02 p)

/-- Quartic valley coefficient `Q₄(p) = -p S u H / (384 K)` of Proposition 5. -/
noncomputable def Acoef (p : ℝ) : ℝ := -(p * Ssec p * uu p * H p (uu p)) / (384 * K p (uu p))

/-! ### The Hollenbeck–Verbitsky Inequality on Trigonometric Polynomials and `L^p(T)` -/

/-- Fourier mode `c_n e^{inθ}`. -/
noncomputable def mode (n : ℤ) (a : ℂ) (θ : ℝ) : ℂ :=
  a * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I)

/-- Trigonometric polynomial `f(θ) = Σ_n c_n e^{inθ}`. -/
noncomputable def trig (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ := c.sum fun n a => mode n a θ

/-- Analytic Riesz projection `P₊f = Σ_{n ≥ 0} c_n e^{inθ}` on trigonometric polynomials. -/
noncomputable def Pplus (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  c.sum fun n a => if 0 ≤ n then mode n a θ else 0

/-- Co-analytic projection `P₋f = f - P₊f` on trigonometric polynomials. -/
noncomputable def Pminus (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ := trig c θ - Pplus c θ

/-- Hollenbeck–Verbitsky inequality `(HV)` with constant `C` on trigonometric polynomials. -/
def HVIneq (p s C : ℝ) : Prop :=
  ∀ c : ℤ →₀ ℂ,
    ∫ θ in (0 : ℝ)..(2 * π), ((‖Pplus c θ‖ ^ s + ‖Pminus c θ‖ ^ s) ^ (1 / s)) ^ p
      ≤ C ^ p * ∫ θ in (0 : ℝ)..(2 * π), ‖trig c θ‖ ^ p

/-- Conjectured constant `C_{s,p} = 2^{1/s} / (2 cos(π/(2p)))` for `1 < p < 2`. -/
noncomputable def hvConst (p s : ℝ) : ℝ := 2 ^ (1 / s) / (2 * cos (π / (2 * p)))

/-- `G(z, w) = (2 cos(π/(2p)))^{-p} |z + w̄|^p - ((|z|^s + |w|^s)/2)^{p/s}`. -/
noncomputable def G (p s : ℝ) (z w : ℂ) : ℝ :=
  (1 / (2 * cos (π / (2 * p)))) ^ p * ‖z + (starRingEnd ℂ) w‖ ^ p - ((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s)

/-- Pointwise two-variable inequality `(2)`: `e(t) ≤ Γ(y, t)` for all `y ∈ ℝ`, `t ∈ [-π, π]`. -/
def TwoVar (p s : ℝ) : Prop := ∀ y t : ℝ, t ∈ Set.Icc (-π) π → ee p t ≤ Gam p s y t

/-- Scaled kernel `Γ_λ(y, t)` of Section 7. -/
noncomputable def GamLam (p s lam y t : ℝ) : ℝ :=
  lam * ((cosh y + cos t) ^ (p / 2) / (1 + cos (2 * (π / (2 * p)))) ^ (p / 2)) - cosh (s * y / 2) ^ (p / s)

/-- `0 < 2π` instance for Haar measure and Fourier coefficients on `T = ℝ / 2πℤ`. -/
instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The circle `T = ℝ / 2πℤ`. -/
abbrev Circ : Type := AddCircle (2 * π)

/-- Complex-valued `L^p(T)` with Lebesgue measure. -/
abbrev LpT (p : ℝ) : Type := Lp ℂ (ENNReal.ofReal p) (volume : Measure Circ)

/-- Hollenbeck–Verbitsky inequality `(HV)` on all of `L^p(T)` with constant `C`, with `P₊f` and
`P₋f` characterized by their Fourier coefficients. -/
def HVIneqLp (p s C : ℝ) : Prop :=
  ∀ f g h : LpT p,
    (∀ n : ℤ, fourierCoeff (⇑g) n = if 0 ≤ n then fourierCoeff (⇑f) n else 0) →
    (∀ n : ℤ, fourierCoeff (⇑h) n = if n < 0 then fourierCoeff (⇑f) n else 0) →
    eLpNorm (fun x => (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (1 / s)) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-! ### Subharmonicity, `q`-Subtrigonometric Functions & Feasibility (Sections 3 & 7) -/

/-- Real truncation `max(u, -n)` of an extended real value `u ≠ ⊤`. -/
noncomputable def trunc (n : ℕ) (x : EReal) : ℝ := (max x (-(n : EReal))).toReal

/-- Subharmonicity on `ℂ` with values in `[-∞, ∞)` (Demailly Ch. I (4.12) b)). -/
def IsSubharmonic (u : ℂ → EReal) : Prop :=
  (∀ z, u z ≠ ⊤) ∧ UpperSemicontinuous u ∧
    ∀ (n : ℕ) (c : ℂ) (r : ℝ), 0 < r → trunc n (u c) ≤ circleAverage (fun z => trunc n (u z)) c r

/-- `q`-subtrigonometricity: `2π`-periodic `φ` such that `|ζ|^q φ(arg ζ)` is subharmonic on `ℂ`. -/
def QSubtrig (q : ℝ) (φ : ℝ → ℝ) : Prop :=
  Function.Periodic φ (2 * π) ∧ IsSubharmonic (fun ζ : ℂ => ((‖ζ‖ ^ q * φ (Complex.arg ζ) : ℝ) : EReal))

/-- Nonnegativity of `∫₀^{2π} u(θ) dθ` via finite truncations `max(u, -n)`. -/
def CircleIntNonneg (u : ℝ → EReal) : Prop :=
  ∀ n : ℕ, 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), trunc n (u θ)

/-- Feasibility of `λ` in Proposition 14: existence of a `(p/2)`-subtrigonometric minorant `φ ≤ Γ_λ`. -/
def LamFeasible (p s lam : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, QSubtrig (p / 2) φ ∧ ∀ y t : ℝ, φ t ≤ GamLam p s lam y t

/-! ### Explicit Counterexample Construction of Proposition 8 -/

namespace Explicit

noncomputable def tS : ℝ := 179 / 100
noncomputable def bA : ℝ := 2 * π / 3 + 136 / 10000
noncomputable def y2 : ℝ := 4865 / 10000
noncomputable def aA : ℝ := tS / π + 2 / 3
noncomputable def aB : ℝ := (bA - tS) / π
noncomputable def aC : ℝ := 2 - aA - aB
noncomputable def gam (δ : ℝ) : ℝ := bA - π / 2 * (aA + aB) - δ / 4 * (aB - aA)
noncomputable def ePlus (δ : ℝ) : ℂ := Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))
noncomputable def eMinus (δ : ℝ) : ℂ := Complex.exp (-(Complex.I * ((δ / 2 : ℝ) : ℂ)))

noncomputable def Pi (δ : ℝ) (ζ : ℂ) : ℂ :=
  (1 + ζ) ^ (-((aC : ℝ) : ℂ) / 2) /
    ((1 - ζ * ePlus δ) ^ (((aA : ℝ) : ℂ) / 2) * (1 - ζ * eMinus δ) ^ (((aB : ℝ) : ℂ) / 2))

noncomputable def Yf (δ : ℝ) (ζ : ℂ) : ℂ :=
  ((y2 : ℝ) : ℂ) * (((δ / (2 * π) : ℝ) : ℂ) +
    1 / ((π : ℂ) * Complex.I) * Complex.log ((1 - ζ * eMinus δ) / (1 - ζ * ePlus δ)))

noncomputable def zf (δ : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((gam δ / 2 : ℝ) : ℂ)) * Pi δ ζ * Complex.exp (Yf δ ζ / 2)

noncomputable def wf (δ : ℝ) (ζ : ℂ) : ℂ :=
  ζ * Complex.exp (Complex.I * ((gam δ / 2 : ℝ) : ℂ)) * Pi δ ζ * Complex.exp (-(Yf δ ζ) / 2)

/-- Hardy space `H^p(𝔻)` membership. -/
def InHardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * π), ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤ M

end Explicit

/-- Boundary restriction `θ ↦ F(e^{iθ})` on `T = ℝ / 2πℤ`. -/
noncomputable def onT (F : ℂ → ℂ) : Circ → ℂ := fun x => F (AddCircle.toCircle x)

/-- Arb-certified quadrature enclosure of Proposition 8:
`1/(2π) ∫₀^{2π} G(z(e^{iθ}), w(e^{iθ})) dθ ∈ -1.391990813 ± 2.6 × 10⁻¹⁰` at `(p, s) = (3/2, 3.98)`,
`δ = e^{-2500}`. -/
def ExplicitIntegralEnclosure : Prop :=
  |1 / (2 * π) * (∫ θ in (0 : ℝ)..(2 * π), G (3 / 2) (398 / 100)
      (Explicit.zf (exp (-2500)) (Complex.exp ((θ : ℂ) * Complex.I)))
      (Explicit.wf (exp (-2500)) (Complex.exp ((θ : ℂ) * Complex.I))))
    - (-1391990813 / 10 ^ 9)| ≤ 26 / 10 ^ 11

/-- Proposition 8 violation statement: `f = z + w̄ ∈ L^{3/2}(T)` with `P₊f = z`, `P₋f = w̄` violates
`(HV)` with `C = C_{3.98, 3/2}` at `(p, s) = (3/2, 3.98)`. -/
def ExplicitViolates : Prop :=
  ∃ f g h : LpT (3 / 2),
    (f : Circ → ℂ) =ᵐ[volume]
        onT (fun ζ => Explicit.zf (exp (-2500)) ζ + (starRingEnd ℂ) (Explicit.wf (exp (-2500)) ζ)) ∧
    (g : Circ → ℂ) =ᵐ[volume] onT (Explicit.zf (exp (-2500))) ∧
    (h : Circ → ℂ) =ᵐ[volume] onT (fun ζ => (starRingEnd ℂ) (Explicit.wf (exp (-2500)) ζ)) ∧
    (∀ n : ℤ, fourierCoeff (⇑g) n = if 0 ≤ n then fourierCoeff (⇑f) n else 0) ∧
    (∀ n : ℤ, fourierCoeff (⇑h) n = if n < 0 then fourierCoeff (⇑f) n else 0) ∧
    ¬ (eLpNorm (fun x => (‖g x‖ ^ (398 / 100 : ℝ) + ‖h x‖ ^ (398 / 100 : ℝ)) ^ (1 / (398 / 100 : ℝ)))
          (ENNReal.ofReal (3 / 2)) volume
        ≤ ENNReal.ofReal (hvConst (3 / 2) (398 / 100)) * eLpNorm f (ENNReal.ofReal (3 / 2)) volume)

/-! ### Named External Literature Hypotheses (Zero Custom Lean Axioms) -/

/-- Cole's theorem: Hollenbeck, Kalton & Verbitsky, *Studia Math.* 157 (2003), Theorem 2.1. -/
def HKVThm21 : Prop :=
  ∀ (F : ℂ → EReal), UpperSemicontinuous F → (∀ z, F z ≠ ⊤) →
    ∀ (E : Set ℂ), E.Nonempty →
      (∀ f : Polynomial ℂ, f.eval 0 ∈ E →
        CircleIntNonneg (fun θ => F (f.eval (Complex.exp ((θ : ℂ) * Complex.I))))) →
      ∃ G : ℂ → EReal, IsSubharmonic G ∧ (∀ z, G z ≤ F z) ∧ (∀ z ∈ E, 0 ≤ G z)

/-- Riesz projection max-norm bound: Hollenbeck & Verbitsky, *J. Funct. Anal.* 175 (2000),
restricted to trigonometric polynomials for `1 < p ≤ 2`. -/
def HV2000Riesz : Prop :=
  ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (c : ℤ →₀ ℂ),
    ∫ θ in (0 : ℝ)..(2 * π), (max ‖Pplus c θ‖ ‖Pminus c θ‖) ^ p
      ≤ (1 / sin (π / p)) ^ p * ∫ θ in (0 : ℝ)..(2 * π), ‖trig c θ‖ ^ p

/-- Melentijević, *Math. Ann.* 388 (2024), equation (37): two-variable inequality at
`s = sec²(π/(2p))` for `1 < p ≤ 4/3`. -/
def MelEq37 : Prop :=
  ∀ (p : ℝ), 1 < p → p ≤ 4 / 3 → ∀ (y t : ℝ), 0 ≤ y → 0 ≤ t → t ≤ π →
    0 ≤ -(cosh (Ssec p * y / 2) ^ (p / Ssec p))
      + (cosh y + cos t) ^ (p / 2) / (1 + cos (π / p)) ^ (p / 2)
      - tan (π / (2 * p)) * cos (t * p / 2)

/-- Jaguzović, *Izv. Math.* 90 (2026), equation (2): two-variable inequality at `s = p/(p-1)` for
`4/3 < p < 2`. -/
def JagEq2 : Prop :=
  ∀ (p : ℝ), 4 / 3 < p → p < 2 → ∀ (r t : ℝ), 0 ≤ r → r ≤ 1 → -π ≤ t → t ≤ π →
    0 ≤ -(((1 + r ^ (p / (p - 1))) / 2) ^ (p / (p / (p - 1))))
      + (1 + r ^ 2 + 2 * r * cos t) ^ (p / 2) / (2 ^ p * cos (π / (2 * p)) ^ p)
      - r ^ (p / 2) * tan (π / (2 * p)) * cos (t * p / 2)

/-- Melentijević & Marković, *Potential Anal.* 59 (2023), Section 2: lower bound on valid constants
`C` for `(HV)` on `L^p(T)` for `1 < p < 2`, `s > 0`, `t ∈ [0, 1]`. -/
def MM2022LowerBound : Prop :=
  ∀ (p s : ℝ), 1 < p → p < 2 → 0 < s → ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∀ (C : ℝ), 0 < C → HVIneqLp p s C →
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * cos (π / p)) ≤ C

/-! ### Nine Headline Theorems Compared Against `RegistrySolution` -/

/-- **1. Lemma 2 (Rigidity — unconditional):** any `(p/2)`-subtrigonometric minorant `φ ≤ Γ` equals
`e` on `[-π/p, π/p]` and lies above `e` on `[-π, π]`; in particular `TwoVar p s` holds. -/
theorem lemma_2_rigidity {p s : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : QSubtrig (p / 2) φ) (hle : ∀ y t : ℝ, φ t ≤ Gam p s y t) :
    (∀ t ∈ Set.Icc (-(π / p)) (π / p), φ t = ee p t) ∧
      (∀ t ∈ Set.Icc (-π) π, ee p t ≤ φ t) ∧
      TwoVar p s := by
  sorry

/-- **2. Proposition 5 & Remark 6 (Fourth-order saddle valley — unconditional):** `H(p, u(p))`
vanishes with positive derivative at `p = 4/3` and changes sign there; for every `p ∈ (4/3, 2)`,
`K > 0`, `H > 0`, `Q₄(p) < 0`, along `t = π/p - valleyC(p) y²` one has
`Γ - e = Q₄(p) y⁴ + O(y⁶)` and `Γ < e` for small `y ≠ 0`, hence `¬ TwoVar p (sec²(π/2p))`. -/
theorem proposition_5_saddle_valley :
    (H (4 / 3) (uu (4 / 3)) = 0 ∧ 0 < deriv (fun p => H p (uu p)) (4 / 3) ∧
        ∃ ε > 0, ∀ p ∈ Set.Ioo (4 / 3 - ε) (4 / 3), H p (uu p) < 0) ∧
      ∀ p : ℝ, 4 / 3 < p → p < 2 →
        0 < K p (uu p) ∧ 0 < H p (uu p) ∧ Acoef p < 0 ∧
          (∃ C δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y| < δ →
            |Gam p (Ssec p) y (π / p - valleyC p * y ^ 2)
              - ee p (π / p - valleyC p * y ^ 2) - Acoef p * y ^ 4| ≤ C * y ^ 6) ∧
          (∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, y ≠ 0 → |y| < δ →
            Gam p (Ssec p) y (π / p - valleyC p * y ^ 2) < ee p (π / p - valleyC p * y ^ 2)) ∧
          ¬ TwoVar p (Ssec p) := by
  sorry

/-- **3. Proposition 7 (Certified explicit point failure — unconditional):** at
`(p, s, y, t) = (3/2, 3.98, log(9/5), π/2)`, `Γ - e < -4.1 · 10⁻⁴` and
`Γ - e ∈ -4.17314647396549 · 10⁻⁴ ± 10⁻¹⁸`. -/
theorem proposition_7_explicit_point_failure :
    Gam (3 / 2) (398 / 100) (log (9 / 5)) (π / 2) - ee (3 / 2) (π / 2) < -41 / 100000 ∧
      |Gam (3 / 2) (398 / 100) (log (9 / 5)) (π / 2) - ee (3 / 2) (π / 2)
        - (-417314647396549 / 10 ^ 18)| ≤ 1 / 10 ^ 18 := by
  sorry

/-- **4. Proposition 4 (Pointwise failure criterion — given `HKVThm21` only):** for `1 < p < 2`
and `0 < s ≤ sec²(π/2p)`, a single point `(y, t)` with `t ∈ [-π, π]` and `Γ(y, t) < e(t)` implies
that `(HV)` fails on `L^p(T)` with the conjectured constant `C_{s,p}`. -/
theorem proposition_4_failure_criterion (hCole : HKVThm21) {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s) (hsS : s ≤ Ssec p)
    (hpt : ∃ y t : ℝ, t ∈ Set.Icc (-π) π ∧ Gam p s y t < ee p t) :
    ¬ HVIneqLp p s (hvConst p s) := by
  sorry

/-- **5. Theorem A (Disproof of the Hollenbeck–Verbitsky 2010 conjecture — given `HKVThm21`
only):** for every `p ∈ (4/3, 2)` there exists `s₁(p) ∈ (0, sec²(π/2p))` such that `(HV)` fails
with the conjectured constant `C_{s,p}` on `L^p(T)` for every `s ∈ [s₁(p), sec²(π/2p)]`. -/
theorem theorem_A_conjecture_false (hCole : HKVThm21) {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2) :
    ∃ s1 : ℝ, 0 < s1 ∧ s1 < Ssec p ∧
      ∀ s ∈ Set.Icc s1 (Ssec p), ¬ HVIneqLp p s (hvConst p s) := by
  sorry

/-- **6. Corollary 9 (Explicit failure interval at `p = 3/2` — given `HKVThm21` only):** for
`p = 3/2`, `(HV)` fails on `L^{3/2}(T)` with the conjectured constant `C_{s, 3/2}` for every
`s ∈ [3.98, 4]`. -/
theorem corollary_9_failure_interval (hCole : HKVThm21) :
    ∀ s ∈ Set.Icc (398 / 100 : ℝ) 4, ¬ HVIneqLp (3 / 2) s (hvConst (3 / 2) s) := by
  sorry

/-- **7. Proposition 8 (Explicit Hardy-space counterexample — zero cited-paper hypotheses):**
for every `δ ∈ (0, 2π)`, `w(0) = 0` and `z, w ∈ H^{3/2}(𝔻)` unconditionally; and given only the
Arb-certified quadrature enclosure `ExplicitIntegralEnclosure`, `f = z + w̄ ∈ L^{3/2}(T)` satisfies
`P₊f = z`, `P₋f = w̄` and violates `(HV)` with `C = C_{3.98, 3/2}` at `(p, s) = (3/2, 3.98)`,
hence `¬ HVIneqLp (3/2) 3.98 (hvConst (3/2) 3.98)`. -/
theorem proposition_8_explicit_counterexample :
    (∀ δ : ℝ, 0 < δ → δ < 2 * π →
        Explicit.wf δ 0 = 0 ∧
        Explicit.InHardy (3 / 2) (Explicit.zf δ) ∧
        Explicit.InHardy (3 / 2) (Explicit.wf δ)) ∧
      (ExplicitIntegralEnclosure →
        ExplicitViolates ∧ ¬ HVIneqLp (3 / 2) (398 / 100) (hvConst (3 / 2) (398 / 100))) := by
  sorry

/-- **8. Theorem B & Exact `p ≤ 4/3` Dichotomy:**
(a) unconditionally on trigonometric polynomials, `TwoVar p s → HVIneq p s (hvConst p s)`;
(b) given `HKVThm21` and `HV2000Riesz`, `HVIneqLp p s (hvConst p s) ↔ TwoVar p s` for
`0 < s ≤ sec²(π/2p)`;
(c) given `HKVThm21`, `HV2000Riesz`, `MelEq37`, `JagEq2`, and `MM2022LowerBound`, for every
`p ∈ (1, 2)` there is `s₀(p) ∈ (0, sec²(π/2p)]` with `s₀(p) = sec²(π/2p) ↔ p ≤ 4/3` such that
for all `0 < s ≤ sec²(π/2p)`, `HVIneqLp p s (hvConst p s) ↔ s ≤ s₀(p)` and
`IsLeast {C > 0 | HVIneqLp p s C} (hvConst p s) ↔ TwoVar p s`; moreover `C_{s,p}` is the least
constant on the entire conjectured range `0 < s < sec²(π/2p)` if and only if `p ≤ 4/3`. -/
theorem theorem_B_and_exact_range_dichotomy :
    (∀ p s : ℝ, 1 < p → p < 2 → 0 < s → TwoVar p s → HVIneq p s (hvConst p s)) ∧
      (HKVThm21 → HV2000Riesz → ∀ p s : ℝ, 1 < p → p < 2 → 0 < s → s ≤ Ssec p →
        (HVIneqLp p s (hvConst p s) ↔ TwoVar p s)) ∧
      (HKVThm21 → HV2000Riesz → MelEq37 → JagEq2 → MM2022LowerBound →
        ∀ p : ℝ, 1 < p → p < 2 →
          (∃ s0 : ℝ, 0 < s0 ∧ s0 ≤ Ssec p ∧ (s0 = Ssec p ↔ p ≤ 4 / 3) ∧
            ∀ s : ℝ, 0 < s → s ≤ Ssec p →
              (HVIneqLp p s (hvConst p s) ↔ s ≤ s0) ∧
              (IsLeast {C : ℝ | 0 < C ∧ HVIneqLp p s C} (hvConst p s) ↔ TwoVar p s)) ∧
          ((∀ s : ℝ, 0 < s → s < Ssec p →
              IsLeast {C : ℝ | 0 < C ∧ HVIneqLp p s C} (hvConst p s)) ↔ p ≤ 4 / 3)) := by
  sorry

/-- **9. Proposition 14 (Best-constant variational formula — given `HKVThm21`, `HV2000Riesz`,
`MM2022LowerBound`):** for `1 < p < 2` and `0 < s ≤ sec²(π/2p)`,
(a) for every `λ ≥ 1`, `HVIneqLp p s (λ^{1/p} C_{s,p}) ↔ LamFeasible p s λ`;
(b) there exists `λ* ≥ 1` such that `λ*` is the greatest lower bound of feasible `λ ≥ 1` and
`λ*^{1/p} C_{s,p}` is the greatest lower bound of valid constants `C > 0` for `(HV)` on `L^p(T)`. -/
theorem proposition_14_best_constant (hCole : HKVThm21) (hRiesz : HV2000Riesz)
    (hMM : MM2022LowerBound) {p s : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s) (hsS : s ≤ Ssec p) :
    (∀ lam : ℝ, 1 ≤ lam → (HVIneqLp p s (lam ^ (1 / p) * hvConst p s) ↔ LamFeasible p s lam)) ∧
      ∃ lamStar : ℝ, 1 ≤ lamStar ∧
        IsGLB {lam : ℝ | 1 ≤ lam ∧ LamFeasible p s lam} lamStar ∧
        IsGLB {C : ℝ | 0 < C ∧ HVIneqLp p s C} (lamStar ^ (1 / p) * hvConst p s) := by
  sorry

end HVFalseRegistry
