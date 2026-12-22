/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tilted and Shifted Gaussian Interval Integrals

This module develops half-line tail integrals of the standard Gaussian density
$\phi(x) = (2\pi)^{-1/2} e^{-x^2/2}$ in terms of the upper tail function $Q$ together with exact
closed-form evaluations for zeroth-, first-, and second-order exponentially tilted and shifted
Gaussian interval integrals in Lean with standard Lean axioms.

## Main declarations

- **Antiderivatives and half-line Gaussian tail integrals**:
  `ProbabilityTheory.hasDerivAt_neg_gaussianQ`,
  `ProbabilityTheory.hasDerivAt_neg_gaussianPDFReal`,
  `ProbabilityTheory.hasDerivAt_neg_mul_gaussianPDFReal_add_gaussianQ`,
  `ProbabilityTheory.integral_Iic_gaussianPDFReal_zero_one`,
  `ProbabilityTheory.integral_Ioi_gaussianPDFReal_zero_one_eq_gaussianQ`.
- **Tilted and shifted Gaussian interval integrals**:
  `ProbabilityTheory.gaussTiltedZero`, `ProbabilityTheory.gaussTiltedZero_def`,
  `ProbabilityTheory.gaussTiltedOne`, `ProbabilityTheory.gaussTiltedOne_def`,
  `ProbabilityTheory.gaussTiltedTwo`, `ProbabilityTheory.gaussTiltedTwo_def`,
  `ProbabilityTheory.expTiltedZero`, `ProbabilityTheory.expTiltedZero_def`,
  `ProbabilityTheory.expTiltedOne`, `ProbabilityTheory.expTiltedOne_def`,
  `ProbabilityTheory.expTiltedTwo`, `ProbabilityTheory.expTiltedTwo_def`,
  `ProbabilityTheory.expShiftedZero`, `ProbabilityTheory.expShiftedZero_def`,
  `ProbabilityTheory.expShiftedOne`, `ProbabilityTheory.expShiftedOne_def`,
  `ProbabilityTheory.expShiftedTwo`, `ProbabilityTheory.expShiftedTwo_def`.
- **Closed-form identities and specialization lemmas**:
  `ProbabilityTheory.gaussTiltedZero_eq`, `ProbabilityTheory.gaussTiltedZero_eq_erf`,
  `ProbabilityTheory.gaussTiltedOne_eq`, `ProbabilityTheory.gaussTiltedOne_eq_erfc`,
  `ProbabilityTheory.gaussTiltedTwo_eq`, `ProbabilityTheory.gaussTiltedTwo_eq_erf`,
  `ProbabilityTheory.gaussTiltedZero_zero`, `ProbabilityTheory.gaussTiltedOne_zero`,
  `ProbabilityTheory.gaussTiltedTwo_zero`, `ProbabilityTheory.expTiltedZero_eq_gauss`,
  `ProbabilityTheory.expTiltedOne_eq_gauss`, `ProbabilityTheory.expTiltedTwo_eq_gauss`,
  `ProbabilityTheory.expTiltedZero_eq`, `ProbabilityTheory.expTiltedZero_eq_erf`,
  `ProbabilityTheory.expTiltedOne_eq`, `ProbabilityTheory.expTiltedOne_eq_erfc`,
  `ProbabilityTheory.expTiltedTwo_eq`, `ProbabilityTheory.expTiltedTwo_eq_erf`,
  `ProbabilityTheory.expShiftedZero_eq_expTiltedZero`,
  `ProbabilityTheory.expShiftedOne_eq_expTiltedOne`,
  `ProbabilityTheory.expShiftedTwo_eq_expTiltedTwo`,
  `ProbabilityTheory.expShiftedZero_eq`, `ProbabilityTheory.expShiftedZero_eq_erf`,
  `ProbabilityTheory.expShiftedOne_eq`, `ProbabilityTheory.expShiftedOne_eq_exp`,
  `ProbabilityTheory.expShiftedOne_eq_erfc`, `ProbabilityTheory.expShiftedTwo_eq`,
  `ProbabilityTheory.expShiftedTwo_eq_exp`, `ProbabilityTheory.expShiftedTwo_eq_erf`.

## References

* Shenjie Huang, Yichen Li, Cheng Chen, Mohammad Dehghani Soltani, Robert Henderson, et al.,
  *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*,
  arXiv:2206.02062 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Antiderivatives and Half-Line Gaussian Tail Integrals -/

section HalfLineIntegrals

/-- Derivative of the negated standard Gaussian upper tail function: `(-Q)' = φ`. -/
theorem hasDerivAt_neg_gaussianQ (x : ℝ) :
    HasDerivAt (fun t ↦ -gaussianQ t) (gaussianPDFReal 0 1 x) x := by
  simpa using (hasDerivAt_gaussianQ x).fun_neg

/-- Derivative of the negated standard Gaussian density: `(-φ)'(x) = x * φ(x)`. -/
theorem hasDerivAt_neg_gaussianPDFReal (x : ℝ) :
    HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (x * gaussianPDFReal 0 1 x) x := by
  have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg
  refine h.congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

/-- Derivative of `-(x * φ(x) + Q(x))` equals `x ^ 2 * φ(x)`. -/
theorem hasDerivAt_neg_mul_gaussianPDFReal_add_gaussianQ (x : ℝ) :
    HasDerivAt (fun t ↦ -(t * gaussianPDFReal 0 1 t + gaussianQ t))
      (x ^ 2 * gaussianPDFReal 0 1 x) x := by
  have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  have hQ := hasDerivAt_gaussianQ x
  have hprod := (hasDerivAt_id x).mul hφ
  refine ((hprod.add hQ).neg).congr_deriv ?_
  simp only [id_eq, sub_zero, NNReal.coe_one, div_one]
  ring

/-- Left half-line integral of the standard Gaussian density:
`∫ x in Iic a, φ x = Q (-a)`. -/
theorem integral_Iic_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ x in Set.Iic a, gaussianPDFReal 0 1 x = gaussianQ (-a) := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero a,
    gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def, neg_div, TauCeti.Real.erf_neg]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring

/-- Right half-line integral of the standard Gaussian density in terms of `gaussianQ`:
`∫ x in Ioi b, φ x = Q b`. -/
theorem integral_Ioi_gaussianPDFReal_zero_one_eq_gaussianQ (b : ℝ) :
    ∫ x in Set.Ioi b, gaussianPDFReal 0 1 x = gaussianQ b :=
  (gaussianQ_eq_integral_gaussianPDFReal b).symm

end HalfLineIntegrals

/-! ### 2. Tilted and Shifted Gaussian Interval Integrals -/

section TiltedGaussianIntegrals

/-- Zeroth-order exponentially tilted standard Gaussian interval integral
`∫ x in a..b, exp (-c * x) * φ x`. -/
def gaussTiltedZero (a b c : ℝ) : ℝ :=
  ∫ x in a..b, Real.exp (-c * x) * gaussianPDFReal 0 1 x

/-- Defining formula for `gaussTiltedZero`. -/
theorem gaussTiltedZero_def (a b c : ℝ) :
    gaussTiltedZero a b c = ∫ x in a..b, Real.exp (-c * x) * gaussianPDFReal 0 1 x := by
  unfold gaussTiltedZero; rfl

/-- First-order exponentially tilted standard Gaussian interval integral
`∫ x in a..b, x * exp (-c * x) * φ x`. -/
def gaussTiltedOne (a b c : ℝ) : ℝ :=
  ∫ x in a..b, x * Real.exp (-c * x) * gaussianPDFReal 0 1 x

/-- Defining formula for `gaussTiltedOne`. -/
theorem gaussTiltedOne_def (a b c : ℝ) :
    gaussTiltedOne a b c = ∫ x in a..b, x * Real.exp (-c * x) * gaussianPDFReal 0 1 x := by
  unfold gaussTiltedOne; rfl

/-- Second-order exponentially tilted standard Gaussian interval integral
`∫ x in a..b, x ^ 2 * exp (-c * x) * φ x`. -/
def gaussTiltedTwo (a b c : ℝ) : ℝ :=
  ∫ x in a..b, x ^ 2 * Real.exp (-c * x) * gaussianPDFReal 0 1 x

/-- Defining formula for `gaussTiltedTwo`. -/
theorem gaussTiltedTwo_def (a b c : ℝ) :
    gaussTiltedTwo a b c = ∫ x in a..b, x ^ 2 * Real.exp (-c * x) * gaussianPDFReal 0 1 x := by
  unfold gaussTiltedTwo; rfl

/-- Unnormalized zeroth-order tilted Gaussian interval integral
`∫ x in a..b, exp (-(x ^ 2 / 2) - c * x)`. -/
def expTiltedZero (a b c : ℝ) : ℝ :=
  ∫ x in a..b, Real.exp (-(x ^ 2 / 2) - c * x)

/-- Defining formula for `expTiltedZero`. -/
@[simp]
theorem expTiltedZero_def (a b c : ℝ) :
    expTiltedZero a b c = ∫ x in a..b, Real.exp (-(x ^ 2 / 2) - c * x) := by
  unfold expTiltedZero; rfl

/-- Unnormalized first-order tilted Gaussian interval integral
`∫ x in a..b, x * exp (-(x ^ 2 / 2) - c * x)`. -/
def expTiltedOne (a b c : ℝ) : ℝ :=
  ∫ x in a..b, x * Real.exp (-(x ^ 2 / 2) - c * x)

/-- Defining formula for `expTiltedOne`. -/
@[simp]
theorem expTiltedOne_def (a b c : ℝ) :
    expTiltedOne a b c = ∫ x in a..b, x * Real.exp (-(x ^ 2 / 2) - c * x) := by
  unfold expTiltedOne; rfl

/-- Unnormalized second-order tilted Gaussian interval integral
`∫ x in a..b, x ^ 2 * exp (-(x ^ 2 / 2) - c * x)`. -/
def expTiltedTwo (a b c : ℝ) : ℝ :=
  ∫ x in a..b, x ^ 2 * Real.exp (-(x ^ 2 / 2) - c * x)

/-- Defining formula for `expTiltedTwo`. -/
@[simp]
theorem expTiltedTwo_def (a b c : ℝ) :
    expTiltedTwo a b c = ∫ x in a..b, x ^ 2 * Real.exp (-(x ^ 2 / 2) - c * x) := by
  unfold expTiltedTwo; rfl

/-- Unnormalized zeroth-order shifted Gaussian interval integral
`∫ x in a..b, exp (-(x + d) ^ 2 / 2)`. -/
def expShiftedZero (a b d : ℝ) : ℝ :=
  ∫ x in a..b, Real.exp (-(x + d) ^ 2 / 2)

/-- Defining formula for `expShiftedZero`. -/
@[simp]
theorem expShiftedZero_def (a b d : ℝ) :
    expShiftedZero a b d = ∫ x in a..b, Real.exp (-(x + d) ^ 2 / 2) := by
  unfold expShiftedZero; rfl

/-- Unnormalized first-order shifted Gaussian interval integral
`∫ x in a..b, x * exp (-(x + d) ^ 2 / 2)`. -/
def expShiftedOne (a b d : ℝ) : ℝ :=
  ∫ x in a..b, x * Real.exp (-(x + d) ^ 2 / 2)

/-- Defining formula for `expShiftedOne`. -/
@[simp]
theorem expShiftedOne_def (a b d : ℝ) :
    expShiftedOne a b d = ∫ x in a..b, x * Real.exp (-(x + d) ^ 2 / 2) := by
  unfold expShiftedOne; rfl

/-- Unnormalized second-order shifted Gaussian interval integral
`∫ x in a..b, x ^ 2 * exp (-(x + d) ^ 2 / 2)`. -/
def expShiftedTwo (a b d : ℝ) : ℝ :=
  ∫ x in a..b, x ^ 2 * Real.exp (-(x + d) ^ 2 / 2)

/-- Defining formula for `expShiftedTwo`. -/
@[simp]
theorem expShiftedTwo_def (a b d : ℝ) :
    expShiftedTwo a b d = ∫ x in a..b, x ^ 2 * Real.exp (-(x + d) ^ 2 / 2) := by
  unfold expShiftedTwo; rfl

private lemma exp_neg_mul_gaussianPDFReal (c x : ℝ) :
    Real.exp (-c * x) * gaussianPDFReal 0 1 x =
      Real.exp (c ^ 2 / 2) * gaussianPDFReal 0 1 (x + c) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one x,
    TauCeti.Probability.gaussianPDFReal_zero_one (x + c)]
  have hexp : Real.exp (-c * x) * Real.exp (-(x ^ 2 / 2)) =
      Real.exp (c ^ 2 / 2) * Real.exp (-((x + c) ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * hexp

private lemma sqrt_two_pi_mul_gaussianPDFReal (u : ℝ) :
    Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 u = Real.exp (-(u ^ 2) / 2) := by
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc, mul_inv_cancel₀ hs, one_mul,
    neg_div]

private lemma sqrt_two_pi_div_two :
    Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) = Real.sqrt (Real.pi / 2) := by
  rw [mul_one_div, div_eq_iff two_ne_zero]
  symm
  calc
    Real.sqrt (Real.pi / 2) * 2 = Real.sqrt (Real.pi / 2) * Real.sqrt (2 ^ 2) := by
      rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (Real.pi / 2 * 2 ^ 2) := (Real.sqrt_mul (by positivity) (2 ^ 2)).symm
    _ = Real.sqrt (2 * Real.pi) := by congr 1; ring

private lemma q_sub_q_eq_half_erf_sub (u v : ℝ) :
    gaussianQ u - gaussianQ v =
      (1 / 2) * (TauCeti.Real.erf (v / Real.sqrt 2) - TauCeti.Real.erf (u / Real.sqrt 2)) := by
  rw [gaussianQ_eq_erfc_div_two, gaussianQ_eq_erfc_div_two,
    TauCeti.Real.erfc_def, TauCeti.Real.erfc_def]
  ring

private lemma q_sub_q_eq_half_erfc_sub (u v : ℝ) :
    gaussianQ u - gaussianQ v =
      (1 / 2) * (TauCeti.Real.erfc (u / Real.sqrt 2) - TauCeti.Real.erfc (v / Real.sqrt 2)) := by
  rw [gaussianQ_eq_erfc_div_two, gaussianQ_eq_erfc_div_two]
  ring

private lemma hasDerivAt_shift_add (f : ℝ → ℝ) (f' : ℝ → ℝ)
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u) (c x : ℝ) :
    HasDerivAt (fun t ↦ f (t + c)) (f' (x + c)) x := by
  have hadd : HasDerivAt (fun t : ℝ ↦ t + c) 1 x := (hasDerivAt_id x).add_const c
  simpa only [Function.comp_def, mul_one] using (hf (x + c)).comp x hadd

/-- Exact closed form for `gaussTiltedZero` in terms of `ProbabilityTheory.gaussianQ`. -/
theorem gaussTiltedZero_eq (a b c : ℝ) :
    gaussTiltedZero a b c = Real.exp (c ^ 2 / 2) * (gaussianQ (a + c) - gaussianQ (b + c)) := by
  rw [gaussTiltedZero_def]
  have hfn : (fun x : ℝ ↦ Real.exp (-c * x) * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / 2) * gaussianPDFReal 0 1 (x + c) :=
    funext (exp_neg_mul_gaussianPDFReal c)
  rw [hfn, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal 0 1 (x + c)) := by
    rw [funext (TauCeti.Probability.gaussianPDFReal_zero_one)]
    fun_prop
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ -gaussianQ (t + c)) (gaussianPDFReal 0 1 (x + c)) x :=
    fun x ↦ hasDerivAt_shift_add (fun t ↦ -gaussianQ t) (gaussianPDFReal 0 1)
      hasDerivAt_neg_gaussianQ c x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable a b)]
  ring

/-- Exact closed form for `gaussTiltedZero` in terms of `TauCeti.Real.erf`. -/
theorem gaussTiltedZero_eq_erf (a b c : ℝ) :
    gaussTiltedZero a b c =
      (1 / 2) * Real.exp (c ^ 2 / 2) *
        (TauCeti.Real.erf ((b + c) / Real.sqrt 2) - TauCeti.Real.erf ((a + c) / Real.sqrt 2)) := by
  rw [gaussTiltedZero_eq, q_sub_q_eq_half_erf_sub]
  ring

/-- Exact closed form for `gaussTiltedOne` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem gaussTiltedOne_eq (a b c : ℝ) :
    gaussTiltedOne a b c =
      Real.exp (c ^ 2 / 2) *
        (gaussianPDFReal 0 1 (a + c) - gaussianPDFReal 0 1 (b + c) -
          c * (gaussianQ (a + c) - gaussianQ (b + c))) := by
  rw [gaussTiltedOne_def]
  have hfn : (fun x : ℝ ↦ x * Real.exp (-c * x) * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / 2) *
        ((x + c) * gaussianPDFReal 0 1 (x + c) - c * gaussianPDFReal 0 1 (x + c)) := by
    ext x
    rw [mul_assoc, exp_neg_mul_gaussianPDFReal]
    ring
  rw [hfn, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun x : ℝ ↦
      (x + c) * gaussianPDFReal 0 1 (x + c) - c * gaussianPDFReal 0 1 (x + c)) := by
    rw [funext (TauCeti.Probability.gaussianPDFReal_zero_one)]
    fun_prop
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 (t + c) - c * (-gaussianQ (t + c)))
        ((x + c) * gaussianPDFReal 0 1 (x + c) - c * gaussianPDFReal 0 1 (x + c)) x := by
    intro x
    have h1 := hasDerivAt_shift_add (fun t ↦ -gaussianPDFReal 0 1 t)
      (fun t ↦ t * gaussianPDFReal 0 1 t) hasDerivAt_neg_gaussianPDFReal c x
    have h2 := (hasDerivAt_shift_add (fun t ↦ -gaussianQ t) (gaussianPDFReal 0 1)
      hasDerivAt_neg_gaussianQ c x).const_mul c
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable a b)]
  ring

/-- Exact closed form for `gaussTiltedOne` in terms of `gaussianPDFReal` and `TauCeti.Real.erfc`. -/
theorem gaussTiltedOne_eq_erfc (a b c : ℝ) :
    gaussTiltedOne a b c =
      Real.exp (c ^ 2 / 2) *
        (gaussianPDFReal 0 1 (a + c) - gaussianPDFReal 0 1 (b + c) +
          (c / 2) *
            (TauCeti.Real.erfc ((b + c) / Real.sqrt 2) -
              TauCeti.Real.erfc ((a + c) / Real.sqrt 2))) := by
  rw [gaussTiltedOne_eq, q_sub_q_eq_half_erfc_sub]
  ring

/-- Exact closed form for `gaussTiltedTwo` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem gaussTiltedTwo_eq (a b c : ℝ) :
    gaussTiltedTwo a b c =
      Real.exp (c ^ 2 / 2) *
        ((1 + c ^ 2) * (gaussianQ (a + c) - gaussianQ (b + c)) +
          (a - c) * gaussianPDFReal 0 1 (a + c) -
          (b - c) * gaussianPDFReal 0 1 (b + c)) := by
  rw [gaussTiltedTwo_def]
  have hfn : (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x) * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / 2) *
        ((x + c) ^ 2 * gaussianPDFReal 0 1 (x + c) -
          2 * c * ((x + c) * gaussianPDFReal 0 1 (x + c)) +
          c ^ 2 * gaussianPDFReal 0 1 (x + c)) := by
    ext x
    rw [mul_assoc, exp_neg_mul_gaussianPDFReal]
    ring
  rw [hfn, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun x : ℝ ↦
      (x + c) ^ 2 * gaussianPDFReal 0 1 (x + c) -
        2 * c * ((x + c) * gaussianPDFReal 0 1 (x + c)) +
        c ^ 2 * gaussianPDFReal 0 1 (x + c)) := by
    rw [funext (TauCeti.Probability.gaussianPDFReal_zero_one)]
    fun_prop
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦
        -((t + c) * gaussianPDFReal 0 1 (t + c) + gaussianQ (t + c)) -
          2 * c * (-gaussianPDFReal 0 1 (t + c)) +
          c ^ 2 * (-gaussianQ (t + c)))
        ((x + c) ^ 2 * gaussianPDFReal 0 1 (x + c) -
          2 * c * ((x + c) * gaussianPDFReal 0 1 (x + c)) +
          c ^ 2 * gaussianPDFReal 0 1 (x + c)) x := by
    intro x
    have h2 := hasDerivAt_shift_add (fun t ↦ -(t * gaussianPDFReal 0 1 t + gaussianQ t))
      (fun t ↦ t ^ 2 * gaussianPDFReal 0 1 t) hasDerivAt_neg_mul_gaussianPDFReal_add_gaussianQ c x
    have h1 := (hasDerivAt_shift_add (fun t ↦ -gaussianPDFReal 0 1 t)
      (fun t ↦ t * gaussianPDFReal 0 1 t) hasDerivAt_neg_gaussianPDFReal c x).const_mul (2 * c)
    have h0 := (hasDerivAt_shift_add (fun t ↦ -gaussianQ t) (gaussianPDFReal 0 1)
      hasDerivAt_neg_gaussianQ c x).const_mul (c ^ 2)
    exact (h2.sub h1).add h0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable a b)]
  ring

/-- Exact closed form for `gaussTiltedTwo` in terms of `gaussianPDFReal` and `TauCeti.Real.erf`. -/
theorem gaussTiltedTwo_eq_erf (a b c : ℝ) :
    gaussTiltedTwo a b c =
      Real.exp (c ^ 2 / 2) *
        ((1 / 2) * (1 + c ^ 2) *
            (TauCeti.Real.erf ((b + c) / Real.sqrt 2) -
              TauCeti.Real.erf ((a + c) / Real.sqrt 2)) +
          (a - c) * gaussianPDFReal 0 1 (a + c) -
          (b - c) * gaussianPDFReal 0 1 (b + c)) := by
  rw [gaussTiltedTwo_eq, q_sub_q_eq_half_erf_sub]
  ring

/-- Untilted (`c = 0`) zeroth-order standard Gaussian interval integral. -/
@[simp]
theorem gaussTiltedZero_zero (a b : ℝ) :
    gaussTiltedZero a b 0 = gaussianQ a - gaussianQ b := by
  rw [gaussTiltedZero_eq]; simp

/-- Untilted (`c = 0`) first-order standard Gaussian interval integral. -/
@[simp]
theorem gaussTiltedOne_zero (a b : ℝ) :
    gaussTiltedOne a b 0 = gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  rw [gaussTiltedOne_eq]; simp

/-- Untilted (`c = 0`) second-order standard Gaussian interval integral. -/
@[simp]
theorem gaussTiltedTwo_zero (a b : ℝ) :
    gaussTiltedTwo a b 0 =
      gaussianQ a - gaussianQ b + a * gaussianPDFReal 0 1 a - b * gaussianPDFReal 0 1 b := by
  rw [gaussTiltedTwo_eq]; simp

/-- Relation between `expTiltedZero` and `gaussTiltedZero`. -/
theorem expTiltedZero_eq_gauss (a b c : ℝ) :
    expTiltedZero a b c = Real.sqrt (2 * Real.pi) * gaussTiltedZero a b c := by
  rw [expTiltedZero_def, gaussTiltedZero_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  calc
    Real.exp (-(x ^ 2 / 2) - c * x) = Real.exp (-c * x) * Real.exp (-(x ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ = Real.sqrt (2 * Real.pi) *
        (Real.exp (-c * x) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))) := by
      field_simp

/-- Relation between `expTiltedOne` and `gaussTiltedOne`. -/
theorem expTiltedOne_eq_gauss (a b c : ℝ) :
    expTiltedOne a b c = Real.sqrt (2 * Real.pi) * gaussTiltedOne a b c := by
  rw [expTiltedOne_def, gaussTiltedOne_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  calc
    x * Real.exp (-(x ^ 2 / 2) - c * x) = x * (Real.exp (-c * x) * Real.exp (-(x ^ 2 / 2))) := by
      rw [← Real.exp_add]; congr 2; ring
    _ = Real.sqrt (2 * Real.pi) *
        (x * Real.exp (-c * x) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))) := by
      field_simp

/-- Relation between `expTiltedTwo` and `gaussTiltedTwo`. -/
theorem expTiltedTwo_eq_gauss (a b c : ℝ) :
    expTiltedTwo a b c = Real.sqrt (2 * Real.pi) * gaussTiltedTwo a b c := by
  rw [expTiltedTwo_def, gaussTiltedTwo_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  calc
    x ^ 2 * Real.exp (-(x ^ 2 / 2) - c * x) =
        x ^ 2 * (Real.exp (-c * x) * Real.exp (-(x ^ 2 / 2))) := by
      rw [← Real.exp_add]; congr 2; ring
    _ = Real.sqrt (2 * Real.pi) *
        (x ^ 2 * Real.exp (-c * x) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))) := by
      field_simp

/-- Exact closed form for `expTiltedZero` in terms of `gaussianQ`. -/
theorem expTiltedZero_eq (a b c : ℝ) :
    expTiltedZero a b c =
      Real.sqrt (2 * Real.pi) * Real.exp (c ^ 2 / 2) * (gaussianQ (a + c) - gaussianQ (b + c)) := by
  rw [expTiltedZero_eq_gauss, gaussTiltedZero_eq]
  ring

/-- Exact closed form for `expTiltedZero` in terms of `TauCeti.Real.erf`. -/
theorem expTiltedZero_eq_erf (a b c : ℝ) :
    expTiltedZero a b c =
      Real.sqrt (Real.pi / 2) * Real.exp (c ^ 2 / 2) *
        (TauCeti.Real.erf ((b + c) / Real.sqrt 2) - TauCeti.Real.erf ((a + c) / Real.sqrt 2)) := by
  rw [expTiltedZero_eq_gauss, gaussTiltedZero_eq_erf]
  linear_combination
    Real.exp (c ^ 2 / 2) *
      (TauCeti.Real.erf ((b + c) / Real.sqrt 2) - TauCeti.Real.erf ((a + c) / Real.sqrt 2)) *
      sqrt_two_pi_div_two

/-- Exact closed form for `expTiltedOne` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem expTiltedOne_eq (a b c : ℝ) :
    expTiltedOne a b c =
      Real.sqrt (2 * Real.pi) * Real.exp (c ^ 2 / 2) *
        (gaussianPDFReal 0 1 (a + c) - gaussianPDFReal 0 1 (b + c) -
          c * (gaussianQ (a + c) - gaussianQ (b + c))) := by
  rw [expTiltedOne_eq_gauss, gaussTiltedOne_eq]
  ring

/-- Exact closed form for `expTiltedOne` in terms of `Real.exp` and `TauCeti.Real.erfc`. -/
theorem expTiltedOne_eq_erfc (a b c : ℝ) :
    expTiltedOne a b c =
      Real.exp (c ^ 2 / 2) *
        (Real.exp (-(a + c) ^ 2 / 2) - Real.exp (-(b + c) ^ 2 / 2) +
          Real.sqrt (Real.pi / 2) * c *
            (TauCeti.Real.erfc ((b + c) / Real.sqrt 2) -
              TauCeti.Real.erfc ((a + c) / Real.sqrt 2))) := by
  rw [expTiltedOne_eq_gauss, gaussTiltedOne_eq_erfc,
    show -(a + c) ^ 2 / 2 = -((a + c) ^ 2) / 2 by ring,
    show -(b + c) ^ 2 / 2 = -((b + c) ^ 2) / 2 by ring,
    ← sqrt_two_pi_mul_gaussianPDFReal (a + c), ← sqrt_two_pi_mul_gaussianPDFReal (b + c),
    ← sqrt_two_pi_div_two]
  ring

/-- Exact closed form for `expTiltedTwo` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem expTiltedTwo_eq (a b c : ℝ) :
    expTiltedTwo a b c =
      Real.sqrt (2 * Real.pi) * Real.exp (c ^ 2 / 2) *
        ((1 + c ^ 2) * (gaussianQ (a + c) - gaussianQ (b + c)) +
          (a - c) * gaussianPDFReal 0 1 (a + c) -
          (b - c) * gaussianPDFReal 0 1 (b + c)) := by
  rw [expTiltedTwo_eq_gauss, gaussTiltedTwo_eq]
  ring

/-- Exact closed form for `expTiltedTwo` in terms of `Real.exp` and `TauCeti.Real.erf`. -/
theorem expTiltedTwo_eq_erf (a b c : ℝ) :
    expTiltedTwo a b c =
      Real.exp (c ^ 2 / 2) *
        (Real.sqrt (Real.pi / 2) * (1 + c ^ 2) *
            (TauCeti.Real.erf ((b + c) / Real.sqrt 2) -
              TauCeti.Real.erf ((a + c) / Real.sqrt 2)) +
          (a - c) * Real.exp (-(a + c) ^ 2 / 2) -
          (b - c) * Real.exp (-(b + c) ^ 2 / 2)) := by
  rw [expTiltedTwo_eq_gauss, gaussTiltedTwo_eq_erf,
    show -(a + c) ^ 2 / 2 = -((a + c) ^ 2) / 2 by ring,
    show -(b + c) ^ 2 / 2 = -((b + c) ^ 2) / 2 by ring,
    ← sqrt_two_pi_mul_gaussianPDFReal (a + c), ← sqrt_two_pi_mul_gaussianPDFReal (b + c),
    ← sqrt_two_pi_div_two]
  ring

/-- Relation between `expShiftedZero` and `expTiltedZero`. -/
theorem expShiftedZero_eq_expTiltedZero (a b d : ℝ) :
    expShiftedZero a b d = Real.exp (-(d ^ 2 / 2)) * expTiltedZero a b d := by
  rw [expShiftedZero_def, expTiltedZero_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Relation between `expShiftedOne` and `expTiltedOne`. -/
theorem expShiftedOne_eq_expTiltedOne (a b d : ℝ) :
    expShiftedOne a b d = Real.exp (-(d ^ 2 / 2)) * expTiltedOne a b d := by
  rw [expShiftedOne_def, expTiltedOne_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  calc
    x * Real.exp (-(x + d) ^ 2 / 2) =
        x * (Real.exp (-(d ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2) - d * x)) := by
      rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (-(d ^ 2 / 2)) * (x * Real.exp (-(x ^ 2 / 2) - d * x)) := by ring

/-- Relation between `expShiftedTwo` and `expTiltedTwo`. -/
theorem expShiftedTwo_eq_expTiltedTwo (a b d : ℝ) :
    expShiftedTwo a b d = Real.exp (-(d ^ 2 / 2)) * expTiltedTwo a b d := by
  rw [expShiftedTwo_def, expTiltedTwo_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  calc
    x ^ 2 * Real.exp (-(x + d) ^ 2 / 2) =
        x ^ 2 * (Real.exp (-(d ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2) - d * x)) := by
      rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (-(d ^ 2 / 2)) * (x ^ 2 * Real.exp (-(x ^ 2 / 2) - d * x)) := by ring

private lemma exp_neg_sq_div_two_mul_exp_sq_div_two (d : ℝ) :
    Real.exp (-(d ^ 2 / 2)) * Real.exp (d ^ 2 / 2) = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exact closed form for `expShiftedZero` in terms of `gaussianQ`. -/
theorem expShiftedZero_eq (a b d : ℝ) :
    expShiftedZero a b d = Real.sqrt (2 * Real.pi) * (gaussianQ (a + d) - gaussianQ (b + d)) := by
  rw [expShiftedZero_eq_expTiltedZero, expTiltedZero_eq]
  linear_combination
    Real.sqrt (2 * Real.pi) * (gaussianQ (a + d) - gaussianQ (b + d)) *
      exp_neg_sq_div_two_mul_exp_sq_div_two d

/-- Exact closed form for `expShiftedZero` in terms of `TauCeti.Real.erf`. -/
theorem expShiftedZero_eq_erf (a b d : ℝ) :
    expShiftedZero a b d =
      Real.sqrt (Real.pi / 2) *
        (TauCeti.Real.erf ((b + d) / Real.sqrt 2) - TauCeti.Real.erf ((a + d) / Real.sqrt 2)) := by
  rw [expShiftedZero_eq_expTiltedZero, expTiltedZero_eq_erf]
  linear_combination
    Real.sqrt (Real.pi / 2) *
      (TauCeti.Real.erf ((b + d) / Real.sqrt 2) - TauCeti.Real.erf ((a + d) / Real.sqrt 2)) *
      exp_neg_sq_div_two_mul_exp_sq_div_two d

/-- Exact closed form for `expShiftedOne` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem expShiftedOne_eq (a b d : ℝ) :
    expShiftedOne a b d =
      Real.sqrt (2 * Real.pi) *
        (gaussianPDFReal 0 1 (a + d) - gaussianPDFReal 0 1 (b + d) -
          d * (gaussianQ (a + d) - gaussianQ (b + d))) := by
  rw [expShiftedOne_eq_expTiltedOne, expTiltedOne_eq]
  linear_combination
    Real.sqrt (2 * Real.pi) *
      (gaussianPDFReal 0 1 (a + d) - gaussianPDFReal 0 1 (b + d) -
        d * (gaussianQ (a + d) - gaussianQ (b + d))) *
      exp_neg_sq_div_two_mul_exp_sq_div_two d

/-- Exact closed form for `expShiftedOne` in terms of `Real.exp` and `gaussianQ`. -/
theorem expShiftedOne_eq_exp (a b d : ℝ) :
    expShiftedOne a b d =
      Real.exp (-(a + d) ^ 2 / 2) - Real.exp (-(b + d) ^ 2 / 2) -
        Real.sqrt (2 * Real.pi) * d * (gaussianQ (a + d) - gaussianQ (b + d)) := by
  rw [expShiftedOne_eq,
    show -(a + d) ^ 2 / 2 = -((a + d) ^ 2) / 2 by ring,
    show -(b + d) ^ 2 / 2 = -((b + d) ^ 2) / 2 by ring,
    ← sqrt_two_pi_mul_gaussianPDFReal (a + d), ← sqrt_two_pi_mul_gaussianPDFReal (b + d)]
  ring

/-- Exact closed form for `expShiftedOne` in terms of `Real.exp` and `TauCeti.Real.erfc`. -/
theorem expShiftedOne_eq_erfc (a b d : ℝ) :
    expShiftedOne a b d =
      Real.exp (-(a + d) ^ 2 / 2) - Real.exp (-(b + d) ^ 2 / 2) +
        Real.sqrt (Real.pi / 2) * d *
          (TauCeti.Real.erfc ((b + d) / Real.sqrt 2) -
            TauCeti.Real.erfc ((a + d) / Real.sqrt 2)) := by
  rw [expShiftedOne_eq_exp, q_sub_q_eq_half_erfc_sub, ← sqrt_two_pi_div_two]
  ring

/-- Exact closed form for `expShiftedTwo` in terms of `gaussianPDFReal` and `gaussianQ`. -/
theorem expShiftedTwo_eq (a b d : ℝ) :
    expShiftedTwo a b d =
      Real.sqrt (2 * Real.pi) *
        ((1 + d ^ 2) * (gaussianQ (a + d) - gaussianQ (b + d)) +
          (a - d) * gaussianPDFReal 0 1 (a + d) -
          (b - d) * gaussianPDFReal 0 1 (b + d)) := by
  rw [expShiftedTwo_eq_expTiltedTwo, expTiltedTwo_eq]
  linear_combination
    Real.sqrt (2 * Real.pi) *
      ((1 + d ^ 2) * (gaussianQ (a + d) - gaussianQ (b + d)) +
        (a - d) * gaussianPDFReal 0 1 (a + d) -
        (b - d) * gaussianPDFReal 0 1 (b + d)) *
      exp_neg_sq_div_two_mul_exp_sq_div_two d

/-- Exact closed form for `expShiftedTwo` in terms of `Real.exp` and `gaussianQ`. -/
theorem expShiftedTwo_eq_exp (a b d : ℝ) :
    expShiftedTwo a b d =
      Real.sqrt (2 * Real.pi) * (1 + d ^ 2) * (gaussianQ (a + d) - gaussianQ (b + d)) +
        (a - d) * Real.exp (-(a + d) ^ 2 / 2) - (b - d) * Real.exp (-(b + d) ^ 2 / 2) := by
  rw [expShiftedTwo_eq,
    show -(a + d) ^ 2 / 2 = -((a + d) ^ 2) / 2 by ring,
    show -(b + d) ^ 2 / 2 = -((b + d) ^ 2) / 2 by ring,
    ← sqrt_two_pi_mul_gaussianPDFReal (a + d), ← sqrt_two_pi_mul_gaussianPDFReal (b + d)]
  ring

/-- Exact closed form for `expShiftedTwo` in terms of `Real.exp` and `TauCeti.Real.erf`. -/
theorem expShiftedTwo_eq_erf (a b d : ℝ) :
    expShiftedTwo a b d =
      Real.sqrt (Real.pi / 2) * (1 + d ^ 2) *
          (TauCeti.Real.erf ((b + d) / Real.sqrt 2) -
            TauCeti.Real.erf ((a + d) / Real.sqrt 2)) +
        (a - d) * Real.exp (-(a + d) ^ 2 / 2) - (b - d) * Real.exp (-(b + d) ^ 2 / 2) := by
  rw [expShiftedTwo_eq_exp, q_sub_q_eq_half_erf_sub, ← sqrt_two_pi_div_two]
  ring

end TiltedGaussianIntegrals

end ProbabilityTheory
