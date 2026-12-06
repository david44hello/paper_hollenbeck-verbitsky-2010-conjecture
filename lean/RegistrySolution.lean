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

import HVFalse.Paper.Statements

/-!
# Palomar Registry Solution — Disproof of the Hollenbeck–Verbitsky (2010) Conjecture

Proves all nine headline theorems of `RegistryChallenge` from `HVFalse.Paper.Statements` with
no proof holes, no custom Lean axioms, and only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Real MeasureTheory

namespace HVFalseRegistry

/-! ### Core Analytic & Trigonometric Definitions (identical to `RegistryChallenge`) -/

noncomputable def Gam (p s y t : ℝ) : ℝ :=
  (cosh y + cos t) ^ (p / 2) / (1 + cos (2 * (π / (2 * p)))) ^ (p / 2) - cosh (s * y / 2) ^ (p / s)

noncomputable def ee (p t : ℝ) : ℝ := tan (π / (2 * p)) * cos (p / 2 * t)

def H (p u : ℝ) : ℝ := -2 * (p - 1) * u ^ 2 + (3 * (2 - p) ^ 2 + 2 * p) * u + 3 * (2 - p) ^ 2 - 2

def K (p u : ℝ) : ℝ := (p - 1) * u - 1

noncomputable def Ssec (p : ℝ) : ℝ := 1 / cos (π / (2 * p)) ^ 2

noncomputable def uu (p : ℝ) : ℝ := tan (π / (2 * p)) ^ 2

noncomputable def a02 (p : ℝ) : ℝ := p * K p (uu p) / 8

noncomputable def a21 (p : ℝ) : ℝ := p * (2 - p) * tan (π / (2 * p)) * Ssec p / 16

noncomputable def valleyC (p : ℝ) : ℝ := a21 p / (2 * a02 p)

noncomputable def Acoef (p : ℝ) : ℝ := -(p * Ssec p * uu p * H p (uu p)) / (384 * K p (uu p))

/-! ### The Hollenbeck–Verbitsky Inequality on Trigonometric Polynomials and `L^p(T)` -/

noncomputable def mode (n : ℤ) (a : ℂ) (θ : ℝ) : ℂ :=
  a * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I)

noncomputable def trig (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ := c.sum fun n a => mode n a θ

noncomputable def Pplus (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  c.sum fun n a => if 0 ≤ n then mode n a θ else 0

noncomputable def Pminus (c : ℤ →₀ ℂ) (θ : ℝ) : ℂ := trig c θ - Pplus c θ

def HVIneq (p s C : ℝ) : Prop :=
  ∀ c : ℤ →₀ ℂ,
    ∫ θ in (0 : ℝ)..(2 * π), ((‖Pplus c θ‖ ^ s + ‖Pminus c θ‖ ^ s) ^ (1 / s)) ^ p
      ≤ C ^ p * ∫ θ in (0 : ℝ)..(2 * π), ‖trig c θ‖ ^ p

noncomputable def hvConst (p s : ℝ) : ℝ := 2 ^ (1 / s) / (2 * cos (π / (2 * p)))

noncomputable def G (p s : ℝ) (z w : ℂ) : ℝ :=
  (1 / (2 * cos (π / (2 * p)))) ^ p * ‖z + (starRingEnd ℂ) w‖ ^ p - ((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s)

def TwoVar (p s : ℝ) : Prop := ∀ y t : ℝ, t ∈ Set.Icc (-π) π → ee p t ≤ Gam p s y t

noncomputable def GamLam (p s lam y t : ℝ) : ℝ :=
  lam * ((cosh y + cos t) ^ (p / 2) / (1 + cos (2 * (π / (2 * p)))) ^ (p / 2)) - cosh (s * y / 2) ^ (p / s)

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev Circ : Type := AddCircle (2 * π)

abbrev LpT (p : ℝ) : Type := Lp ℂ (ENNReal.ofReal p) (volume : Measure Circ)

def HVIneqLp (p s C : ℝ) : Prop :=
  ∀ f g h : LpT p,
    (∀ n : ℤ, fourierCoeff (⇑g) n = if 0 ≤ n then fourierCoeff (⇑f) n else 0) →
    (∀ n : ℤ, fourierCoeff (⇑h) n = if n < 0 then fourierCoeff (⇑f) n else 0) →
    eLpNorm (fun x => (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (1 / s)) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-! ### Subharmonicity, `q`-Subtrigonometric Functions & Feasibility -/

noncomputable def trunc (n : ℕ) (x : EReal) : ℝ := (max x (-(n : EReal))).toReal

def IsSubharmonic (u : ℂ → EReal) : Prop :=
  (∀ z, u z ≠ ⊤) ∧ UpperSemicontinuous u ∧
    ∀ (n : ℕ) (c : ℂ) (r : ℝ), 0 < r → trunc n (u c) ≤ circleAverage (fun z => trunc n (u z)) c r

def QSubtrig (q : ℝ) (φ : ℝ → ℝ) : Prop :=
  Function.Periodic φ (2 * π) ∧ IsSubharmonic (fun ζ : ℂ => ((‖ζ‖ ^ q * φ (Complex.arg ζ) : ℝ) : EReal))

def CircleIntNonneg (u : ℝ → EReal) : Prop :=
  ∀ n : ℕ, 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), trunc n (u θ)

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

def InHardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * π), ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤ M

end Explicit

noncomputable def onT (F : ℂ → ℂ) : Circ → ℂ := fun x => F (AddCircle.toCircle x)

def ExplicitIntegralEnclosure : Prop :=
  |1 / (2 * π) * (∫ θ in (0 : ℝ)..(2 * π), G (3 / 2) (398 / 100)
      (Explicit.zf (exp (-2500)) (Complex.exp ((θ : ℂ) * Complex.I)))
      (Explicit.wf (exp (-2500)) (Complex.exp ((θ : ℂ) * Complex.I))))
    - (-1391990813 / 10 ^ 9)| ≤ 26 / 10 ^ 11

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

/-! ### Named External Literature Hypotheses (identical to `RegistryChallenge`) -/

def HKVThm21 : Prop :=
  ∀ (F : ℂ → EReal), UpperSemicontinuous F → (∀ z, F z ≠ ⊤) →
    ∀ (E : Set ℂ), E.Nonempty →
      (∀ f : Polynomial ℂ, f.eval 0 ∈ E →
        CircleIntNonneg (fun θ => F (f.eval (Complex.exp ((θ : ℂ) * Complex.I))))) →
      ∃ G : ℂ → EReal, IsSubharmonic G ∧ (∀ z, G z ≤ F z) ∧ (∀ z ∈ E, 0 ≤ G z)

def HV2000Riesz : Prop :=
  ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (c : ℤ →₀ ℂ),
    ∫ θ in (0 : ℝ)..(2 * π), (max ‖Pplus c θ‖ ‖Pminus c θ‖) ^ p
      ≤ (1 / sin (π / p)) ^ p * ∫ θ in (0 : ℝ)..(2 * π), ‖trig c θ‖ ^ p

def MelEq37 : Prop :=
  ∀ (p : ℝ), 1 < p → p ≤ 4 / 3 → ∀ (y t : ℝ), 0 ≤ y → 0 ≤ t → t ≤ π →
    0 ≤ -(cosh (Ssec p * y / 2) ^ (p / Ssec p))
      + (cosh y + cos t) ^ (p / 2) / (1 + cos (π / p)) ^ (p / 2)
      - tan (π / (2 * p)) * cos (t * p / 2)

def JagEq2 : Prop :=
  ∀ (p : ℝ), 4 / 3 < p → p < 2 → ∀ (r t : ℝ), 0 ≤ r → r ≤ 1 → -π ≤ t → t ≤ π →
    0 ≤ -(((1 + r ^ (p / (p - 1))) / 2) ^ (p / (p / (p - 1))))
      + (1 + r ^ 2 + 2 * r * cos t) ^ (p / 2) / (2 ^ p * cos (π / (2 * p)) ^ p)
      - r ^ (p / 2) * tan (π / (2 * p)) * cos (t * p / 2)

def MM2022LowerBound : Prop :=
  ∀ (p s : ℝ), 1 < p → p < 2 → 0 < s → ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∀ (C : ℝ), 0 < C → HVIneqLp p s C →
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * cos (π / p)) ≤ C

/-! ### Nine Headline Theorem Proofs -/

theorem lemma_2_rigidity {p s : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : QSubtrig (p / 2) φ) (hle : ∀ y t : ℝ, φ t ≤ Gam p s y t) :
    (∀ t ∈ Set.Icc (-(π / p)) (π / p), φ t = ee p t) ∧
      (∀ t ∈ Set.Icc (-π) π, ee p t ≤ φ t) ∧
      TwoVar p s := by
  have h1 := P18.Paper.C07a_forcing hp1 hp2 hs hφ hle
  exact ⟨h1.1, h1.2, P18.Paper.C07b_forcing_e_le_m hp1 hp2 hs hφ hle⟩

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
  refine ⟨P18.Paper.C10a9_H_sign_change, fun p hp1 hp2 => ?_⟩
  exact ⟨P18.Paper.C10c1_K_pos hp1 hp2,
    P18.Paper.C10c2_H_pos hp1 hp2,
    (P18.Paper.C10c3_a21_pos_A_neg hp1 hp2).2,
    P18.Paper.C10b2_valley hp1 hp2,
    P18.Paper.C10b3_valley_negative hp1 hp2,
    P18.Paper.C04f_two_fails_at_sec hp1 hp2⟩

theorem proposition_7_explicit_point_failure :
    Gam (3 / 2) (398 / 100) (log (9 / 5)) (π / 2) - ee (3 / 2) (π / 2) < -41 / 100000 ∧
      |Gam (3 / 2) (398 / 100) (log (9 / 5)) (π / 2) - ee (3 / 2) (π / 2)
        - (-417314647396549 / 10 ^ 18)| ≤ 1 / 10 ^ 18 :=
  ⟨P18.Paper.C12b_point_fails, P18.Paper.C12c_point_enclosure⟩

theorem proposition_4_failure_criterion (hCole : HKVThm21) {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s) (hsS : s ≤ Ssec p)
    (hpt : ∃ y t : ℝ, t ∈ Set.Icc (-π) π ∧ Gam p s y t < ee p t) :
    ¬ HVIneqLp p s (hvConst p s) :=
  P18.Paper.C09_prop_fail hCole hp1 hp2 hs hsS hpt

theorem theorem_A_conjecture_false (hCole : HKVThm21) {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2) :
    ∃ s1 : ℝ, 0 < s1 ∧ s1 < Ssec p ∧
      ∀ s ∈ Set.Icc s1 (Ssec p), ¬ HVIneqLp p s (hvConst p s) :=
  P18.Paper.C11_theoremA hCole hp1 hp2

theorem corollary_9_failure_interval (hCole : HKVThm21) :
    ∀ s ∈ Set.Icc (398 / 100 : ℝ) 4, ¬ HVIneqLp (3 / 2) s (hvConst (3 / 2) s) :=
  P18.Paper.C14_cor_false hCole

theorem proposition_8_explicit_counterexample :
    (∀ δ : ℝ, 0 < δ → δ < 2 * π →
        Explicit.wf δ 0 = 0 ∧
        Explicit.InHardy (3 / 2) (Explicit.zf δ) ∧
        Explicit.InHardy (3 / 2) (Explicit.wf δ)) ∧
      (ExplicitIntegralEnclosure →
        ExplicitViolates ∧ ¬ HVIneqLp (3 / 2) (398 / 100) (hvConst (3 / 2) (398 / 100))) := by
  refine ⟨fun δ hδ0 hδ1 => ?_, fun hI => ?_⟩
  · have hH := P18.Paper.C13b_explicit_hardy_proved δ hδ0 hδ1
    exact ⟨P18.Paper.C13a_explicit_w0 δ, hH.1, hH.2⟩
  · have hV : ExplicitViolates := P18.Paper.C13m_given_C13c hI
    exact ⟨hV, P18.Paper.C13n_violates_imp_fails hV⟩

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
  refine ⟨fun p s hp1 hp2 hs h2 => P18.LocGlob.theoremB_if hp1 hp2 hs h2,
    fun hCole hRiesz p s hp1 hp2 hs hsS =>
      ⟨P18.Paper.C17_theoremB_onlyif hCole hp1 hp2 hs hsS,
       P18.Paper.C16_theoremB_if hRiesz hp1 hp2 hs hsS⟩,
    fun hCole hRiesz hMel hJag hMM p hp1 hp2 => ?_⟩
  obtain ⟨s0, hs0pos, hs0iff⟩ := P18.Paper.C04b_twoVar_threshold hMel hJag hp1 hp2
  refine ⟨⟨s0, hs0pos, P18.Paper.C04i_s0_le_sec hp1 hp2 hs0iff,
    P18.Paper.C17d_s0_eq_sec_iff hMel hp1 hp2 hs0iff,
    fun s hs hsS => ⟨P18.Paper.C17e_HV_iff_s0 hCole hRiesz hp1 hp2 hs0iff s hs hsS,
      P18.Paper.C17f_best_iff hCole hRiesz hMM hp1 hp2 hs hsS⟩⟩,
    P18.Paper.C25b_best_range_iff hCole hRiesz hMel hMM hp1 hp2⟩

theorem proposition_14_best_constant (hCole : HKVThm21) (hRiesz : HV2000Riesz)
    (hMM : MM2022LowerBound) {p s : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hs : 0 < s) (hsS : s ≤ Ssec p) :
    (∀ lam : ℝ, 1 ≤ lam → (HVIneqLp p s (lam ^ (1 / p) * hvConst p s) ↔ LamFeasible p s lam)) ∧
      ∃ lamStar : ℝ, 1 ≤ lamStar ∧
        IsGLB {lam : ℝ | 1 ≤ lam ∧ LamFeasible p s lam} lamStar ∧
        IsGLB {C : ℝ | 0 < C ∧ HVIneqLp p s C} (lamStar ^ (1 / p) * hvConst p s) :=
  ⟨fun _ hlam => P18.Paper.C22a_truec_iff hCole hRiesz hp1 hp2 hs hsS hlam,
   P18.Paper.C22c_truec_formula hCole hRiesz hMM hp1 hp2 hs hsS⟩

end HVFalseRegistry
